"""Turn cached official records into events. Usage: build_official.py CACHE_DIR
Writes data/clean/official_events.csv.gz (one row per act). Classification uses text rules only."""
import sys, csv, gzip, json, glob, re, zipfile, hashlib, pathlib, collections
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
C = pathlib.Path(sys.argv[1]); ROOT = pathlib.Path(__file__).resolve().parents[1]
START, END = "2017-01-20", "2026-12-29"
F = "event_id date_occurred date_announced date_first_reported scheduled_in_advance actor department type subtype description source_url source_type confidence is_control".split()
f = gzip.open(ROOT / "data/clean/official_events.csv.gz", "wt", newline="", encoding="utf-8"); W = csv.writer(f); W.writerow(F)
seen, n = set(), collections.Counter()
def add(d, ann, sched, actor, dept, typ, sub, desc, url, st, conf="high", ctl=0):
    if not d or not (START <= d <= END): return
    h = hashlib.sha1(f"{d}|{actor}|{typ}|{sub}|{desc}|{url}".encode()).hexdigest()[:14]
    if h in seen: return
    seen.add(h); n[(typ, sub if typ != "fr" else "")] += 1
    W.writerow([h, d, ann or "", "", sched, actor, dept, typ, sub, " ".join((desc or "").split())[:300], url, st, conf, ctl])

DAIRY = re.compile(r"\b(dairy|milk|cheese|butter|yogurt)\b", re.I)
POSTAL = re.compile(r"facility of the United States Postal Service", re.I)
RULES = [("became_law", r"^Became Public Law"), ("veto", r"^Vetoed by President|veto message received"), ("veto_override", r"objections of the President.*(passed|not sustained)|two-thirds.*override"),
         ("signed", r"^Signed by President"), ("presented", r"^Presented to President"), ("passed_house", r"^(On passage Passed|Passed/agreed to in House|On motion to suspend the rules and pass.*Agreed)"),
         ("passed_senate", r"^(Passed Senate|Passed/agreed to in Senate)"), ("hearing", r"hearings? held"), ("markup", r"(mark-?up session held|ordered to be reported)"),
         ("reported", r"^(Reported|Committee on .*Reported)"), ("cloture", r"cloture"), ("discharge", r"discharge")]
RULES = [(a, re.compile(b, re.I)) for a, b in RULES]
SLUG = dict(HR="house-bill", S="senate-bill", HJRES="house-joint-resolution", SJRES="senate-joint-resolution", HCONRES="house-concurrent-resolution", SCONRES="senate-concurrent-resolution", HRES="house-resolution", SRES="senate-resolution")
bad = 0
for zf in sorted(glob.glob(str(C / "bills/*.zip"))):
    z = zipfile.ZipFile(zf)
    for name in z.namelist():
        if not name.endswith(".xml"): continue
        try: b = ET.fromstring(z.read(name)).find("bill")
        except ET.ParseError: bad += 1; continue
        t, num, cong, title = b.findtext("type") or b.findtext("billType"), b.findtext("number") or b.findtext("billNumber"), b.findtext("congress"), b.findtext("title") or ""
        if t not in SLUG or not num: bad += 1; continue
        url = f"https://www.congress.gov/bill/{cong}th-congress/{SLUG[t]}/{num}"; ctl = int(bool(DAIRY.search(title) or POSTAL.search(title)))
        kinds = [k for k, r in (("dairy", DAIRY), ("post_office", POSTAL)) if r.search(title)]; ch = "House" if t[0] == "H" else "Senate"
        acts = {(b.findtext("introducedDate"), "introduced")}
        for a in b.iterfind("actions/item"):
            x = a.findtext("text") or ""
            acts |= {(a.findtext("actionDate"), k) for k, r in RULES if r.search(x)} or ({(a.findtext("actionDate"), "other_action")} if kinds else set())
        for d, k in acts:
            if k != "other_action": add(d, "", "", ch, "Congress", "bill", k, f"{t} {num}: {title}", url, "GovInfo BILLSTATUS")
            for c in kinds: add(d, "", "", ch, "Congress", "control_" + c, k, f"{t} {num}: {title}", url, "GovInfo BILLSTATUS", ctl=1)
print("bill parse errors", bad)

for p in glob.glob(str(C / "senate/*.xml")):
    r = ET.parse(p).getroot(); y, cg, s = r.findtext("congress_year"), r.findtext("congress"), r.findtext("session")
    for v in r.iter("vote"):
        d = datetime.strptime(v.findtext("vote_date") + "-" + y, "%d-%b-%Y").date().isoformat(); q = " ".join((v.findtext("question") or "").split()); k = v.findtext("vote_number")
        sub = "nomination" if re.search("nomination", q + (v.findtext("title") or ""), re.I) else "cloture" if "cloture" in q.lower() else "passage" if "passage" in q.lower() else "other"
        add(d, "", "", "Senate", "Congress", "rollcall_senate", sub, f"{q} {v.findtext('issue') or ''} {v.findtext('title') or ''}", f"https://www.senate.gov/legislative/LIS/roll_call_votes/vote{cg}{s}/vote_{cg}_{s}_{k}.htm", "Senate.gov")
for p in glob.glob(str(C / "house/*.xml")):
    m = ET.parse(p).getroot().find("vote-metadata"); d = datetime.strptime(m.findtext("action-date"), "%d-%b-%Y").date().isoformat(); q = m.findtext("vote-question") or ""
    y, k = pathlib.Path(p).stem.split("-")
    add(d, "", "", "House", "Congress", "rollcall_house", "passage" if "passage" in q.lower() or "suspend the rules and pass" in q.lower() else "other", f"{q} {m.findtext('legis-num') or ''} {m.findtext('vote-desc') or ''}", f"https://clerk.house.gov/Votes/{y}{int(k)}", "House Clerk")
SUB = {"Rule": "rule", "Proposed Rule": "proposed_rule", "Notice": "notice"}
for p in glob.glob(str(C / "fr/*.json")):
    for r in json.load(open(p, encoding="utf-8")).get("results", []):
        ag = (r["agencies"] or [{}]); ag = ag[0].get("name") or ag[0].get("raw_name") or ""; pres = r["type"] == "Presidential Document"
        sub = (r["subtype"] or "other").lower().replace(" ", "_") if pres else SUB.get(r["type"], "other")
        if not pres and re.search(r"\barms sales?\b", r["title"], re.I): sub = "arms_sale"
        add(r["signing_date"] if pres and r["signing_date"] else r["publication_date"], r["publication_date"], "", "President" if pres else ag, "EOP" if pres else ag, "presidential_document" if pres else "fr", sub, r["title"], r["html_url"], "Federal Register API")
J = [("indictment", r"\b(indict|charged|charges)"), ("sentence", r"\bsentenc"), ("guilty", r"\b(plead|pleads|pled|guilty|convict)"), ("settlement", r"\b(settle|agrees to pay|to pay)"), ("lawsuit", r"\b(sues|lawsuit|files suit|complaint)")]
for p in glob.glob(str(C / "doj/*.json")):
    for r in json.loads(open(p, encoding="utf-8").read())["results"]:
        if not r["date"]: n[("doj_undated", "skipped")] += 1; continue
        comp = "; ".join(c["name"] for c in (r["component"] or []) if isinstance(c, dict)); d = datetime.fromtimestamp(int(r["date"]), timezone.utc).date().isoformat()
        add(d, d, "", comp[:80] or "DOJ", "Justice", "doj_release", next((k for k, q in J if re.search(q, r["title"], re.I)), "other"), r["title"], r["url"], "Justice Department API")
done = set()
for p in ("fema_p1", "fema_10000", "fema_20000"):
    j = json.load(open(ROOT / f"data/raw/{p}.json"))
    for r in j[[k for k in j if k != "metadata"][0]]:
        if r["disasterNumber"] in done: continue
        done.add(r["disasterNumber"]); add(r["declarationDate"][:10], "", "", "FEMA", "Homeland Security", "disaster_declaration", r["declarationType"], f"{r['state']}: {r['declarationTitle']} ({r['incidentType']})", f"https://www.fema.gov/disaster/{r['disasterNumber']}", "OpenFEMA API")
for d in sorted(set(re.findall(r"recent-actions/(20\d{6})", open(ROOT / "data/raw/ofac_sitemap.xml").read()))):
    add(f"{d[:4]}-{d[4:6]}-{d[6:]}", "", "", "OFAC", "Treasury", "sanctions_action", "", "OFAC recent action (dated page)", f"https://ofac.treasury.gov/recent-actions/{d}", "OFAC sitemap", "medium: date from URL, content not read")
f.close(); print(sum(n.values()), "events")
for k, v in sorted(n.items(), key=lambda x: -x[1]): print(v, *k)
