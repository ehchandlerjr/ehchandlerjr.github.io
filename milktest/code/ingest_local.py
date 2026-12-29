"""Build events from sources already on disk. Usage: ingest_local.py DOWNLOAD_DIR
Every row keeps the source's own URL. Nothing is typed in by hand except the lunar constants."""
import csv, json, glob, sys, pathlib, collections, hashlib
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
csv.field_size_limit(10**9)
DL = pathlib.Path(sys.argv[1]); ROOT = pathlib.Path(__file__).resolve().parents[1]
F = "event_id date_occurred date_announced date_first_reported scheduled_in_advance actor department type subtype description source_url source_type confidence is_control".split()
START, END = "2017-01-20", "2026-12-29"
ET = ZoneInfo("America/New_York"); rows, skipped = [], collections.Counter()

def add(d, actor, dept, typ, sub, desc, url, st, conf, ann="", sched="", ctl=0):
    import re
    if not re.fullmatch(r"\d{4}-\d\d-\d\d", d): d = d[:10] if re.match(r"\d{4}-\d\d-\d\d[ T]", d) else ""
    if not (START <= d <= END): skipped[typ + ": outside window"] += 1; return
    if not url: skipped[typ + ": no source url"] += 1; return
    h = hashlib.sha1(f"{d}|{typ}|{sub}|{desc}|{url}".encode()).hexdigest()[:12]
    rows.append(dict(zip(F, [h, d, ann, "", sched, actor, dept, typ, sub, " ".join(desc.split())[:400], url, st, conf, ctl])))

for x in json.load(open(DL / "us-executive-orders/repo/data/raw/federal_register.json", encoding="utf-8")):
    if x["signing_date"] and x["executive_order_number"]:
        add(x["signing_date"], "President", "EOP", "executive_order", "", x["title"], x["html_url"], "Federal Register API (mirror)", "high", x["publication_date"] or "")
for f in glob.glob(str(DL / "the-epstein-timeline/repo/data/milestones/en-US/*.json")):
    for x in json.load(open(f, encoding="utf-8")):
        s = x.get("sources") or []
        s = [u if isinstance(u, str) else u.get("url", "") for u in s]
        add(x["date"], "various", "", "epstein", "milestone", x["headline"], s[0] if s else "", "curated timeline", "medium: two or more sources" if len(set(s)) > 1 else "low: single source")
for x in csv.DictReader(open(DL / "epstein-files/repo/data/events.csv", encoding="utf-8")):
    if len(x["date"]) != 10: skipped["epstein: no exact day"] += 1; continue
    u = [p.split("|")[1] for p in x["sources"].split("\n") if "|" in p]
    add(x["date"], "various", "", "epstein", x["kind"], x["title"], u[0] if u else "", "curated timeline", "medium: two or more sources" if len(set(u)) > 1 else "low: single source")

daily = collections.Counter(); first = last = None
for line in open(DL / "truth2/repo/docs/data/posts.jsonl", encoding="utf-8"):
    x = json.loads(line); t = x.get("created_at") or x.get("createdAt") or x.get("date")
    dt = datetime.fromisoformat(t.replace("Z", "+00:00"))
    if dt.tzinfo is None: dt = dt.replace(tzinfo=timezone.utc)
    daily[dt.astimezone(ET).date().isoformat()] += 1
with open(ROOT / "data/clean/daily_posts.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["date", "posts"]); w.writerows(sorted(daily.items()))

# Mean synodic month from the 2000-01-06 18:14 UTC new moon; can be off by up to ~14 h from the true full moon.
t = datetime(2000, 1, 6, 18, 14, tzinfo=timezone.utc) + timedelta(days=29.530588853 / 2)
while t.date().isoformat() <= END:
    add(t.astimezone(ET).date().isoformat(), "Moon", "", "full_moon", "", "Full moon (mean-lunation calculation)", "computed:code/ingest_local.py", "computed", "medium: mean lunation, may be 1 day off", sched=1, ctl=1)
    t += timedelta(days=29.530588853)

rows = sorted({r["event_id"]: r for r in rows}.values(), key=lambda r: (r["date_occurred"], r["type"]))
with open(ROOT / "data/clean/events.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, F); w.writeheader(); w.writerows(rows)
c = collections.Counter((r["type"], "core" if r["date_occurred"] >= "2025-01-20" else "earlier") for r in rows)
print(len(rows), dict(c)); print("skipped", dict(skipped)); d = sorted(daily)
print("posts", sum(daily.values()), d[0], d[-1], "core days with none:", sum(1 for i in range(708) if (datetime(2025,1,20)+timedelta(days=i)).date().isoformat() not in daily))
