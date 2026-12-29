"""Supreme Court opinions, economic release dates, arms sales notices and OFAC page classes -> data/clean/extra_events.csv. Usage: build_extras.py CACHE"""
import csv, gzip, html, pathlib, re, sys, collections
from datetime import datetime
R = pathlib.Path(__file__).resolve().parents[1]; S = pathlib.Path(sys.argv[1]); out = []
def add(d, actor, dept, t, s, desc, url, conf): out.append([d, "", "", "", {"economic_release": "yes"}.get(t, ""), actor, dept, t, s, "United States", " ".join(desc.split())[:400], url, "", "official_record", conf])
bad = 0
for term in range(16, 27):
    p = S / f"pages/scotus{term}.html"
    for tr in re.findall(r"<tr>\s*<td[^>]*>.*?</tr>", p.read_text(errors="replace"), flags=re.S):
        m = re.search(r">\s*(\d{1,2}/\d{1,2}/\d\d)\s*<", tr); a = re.search(r"<a href=.([^'\"]+\.pdf).[^>]*?title=([\"'])(.*?)\2[^>]*>(.*?)</a>", tr, flags=re.S)
        if not m: continue
        if not a:
            bad += 1
            if bad < 3: print(term, ' '.join(tr.split())[:400])
            continue
        td = [re.sub(r"<[^>]+>|\s+", " ", x).strip() for x in re.findall(r"<td[^>]*>(.*?)</td>", tr, flags=re.S)]; dk = td[2]; stay = bool(re.match(r"\d\dA", dk)); u = a[1] if a[1].startswith("http") else "https://www.supremecourt.gov" + a[1]
        add(datetime.strptime(m[1], "%m/%d/%y").date().isoformat(), "Supreme Court", "Supreme Court", "supreme_court", "emergency_ruling" if stay else "opinion", f"{html.unescape(re.sub('<[^>]+>', '', a[4]))} (No. {dk}): {html.unescape(a[3])}", u, "high: official page")
for r, nm in ((10, "cpi"), (50, "jobs_report"), (53, "gdp"), (54, "personal_income_pce")):
    for y in (2025, 2026):
        t = re.sub(r"<[^>]+>", " ", (S / f"fred/cal_{r}_{y}.html").read_text())
        for d in re.findall(r"day\s+([A-Z][a-z]+ \d+, \d{4})\s+Updated", t): add(datetime.strptime(d, "%B %d, %Y").date().isoformat(), "BLS" if r < 53 else "BEA", "Labor" if r < 53 else "Commerce", "economic_release", nm, f"{nm.replace('_', ' ')} released", f"https://fred.stlouisfed.org/releases/calendar?rid={r}&y={y}", "high: official release calendar")
for x in csv.DictReader(gzip.open(R / "data/clean/official_events.csv.gz", "rt", encoding="utf-8")):
    if x["type"] == "fr" and x["description"].lower().startswith("arms sales notification"): add(x["date_occurred"], "Defense Department", "Defense", "arms_sale_notice", "", x["description"], x["source_url"], "high for publication date; Congress was told earlier")
    if x["type"] == "sanctions_action" and x["date_occurred"] >= "2025-01-20":
        p = S / "ofac" / (x["source_url"].split("/")[-1] + ".txt")
        if not p.exists(): continue
        t = p.read_text(); m = re.search(r"Contact OFAC\s+(.*?)\s+Release Date", t); t = m[1] if m else t[:300]; parts = [re.sub(r"designations? updates?", "", q, flags=re.I) for q in t.split(";") if not re.search(r"remov|delist", q, re.I)]
        c = "designation" if any(re.search(r"designation|identification", q, re.I) for q in parts) else "removal_only" if re.search(r"remov|delist", t, re.I) else "guidance_license_or_settlement"
        add(x["date_occurred"], "OFAC", "Treasury", "ofac_page", c, t[:200], x["source_url"], "high: page read; class assigned by keyword rule")
with open(R / "data/clean/extra_events.csv", "w", newline="", encoding="utf-8") as f: w = csv.writer(f); w.writerow("date_occurred date_announced date_first_reported date_earliest_planning scheduled_in_advance actor department type subtype country description source_url source_url_2 source_type confidence".split()); w.writerows(sorted(out))
print(collections.Counter((r[7], r[8]) for r in out if r[0] >= "2025-01-20"), "rows", len(out), "scotus rows without a link", bad)
