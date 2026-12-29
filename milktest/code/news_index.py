"""Index archived headlines and count topic volume per day. Usage: news_index.py DOWNLOAD_DIR
A day with no archive folder is MISSING, not zero. Shares are of all headlines that day, so feed outages do not look like quiet news."""
import sys, json, csv, gzip, re, pathlib, collections
from datetime import datetime, timedelta, date
from zoneinfo import ZoneInfo
DL = pathlib.Path(sys.argv[1]); ROOT = pathlib.Path(__file__).resolve().parents[1]; ET = ZoneInfo("America/New_York")
TOP = {"epstein": r"\bepstein\b|ghislaine maxwell", "us_strike": r"\b(u\.?s\.?|american|pentagon|trump)\b.*\b(air ?strikes?|strikes?|bomb(s|ed|ing)?)\b", "iran": r"\biran", "tariff": r"\btariffs?\b", "shutdown": r"\bshutdown\b", "dairy": r"\b(milk|cheese|butter|dairy)\b", "mcdonalds": r"mcdonald.?s"}
TOP = {k: re.compile(v, re.I) for k, v in TOP.items()}
arts, days_have, bad, dropped = {}, set(), 0, 0
for y in ("2025", "2026"):
    for p in (DL / f"rss{y}/repo").rglob("*_entries.json"):
        days_have.add(p.parent.name[:10])
        try: j = json.loads(p.read_text(encoding="utf-8"))
        except ValueError: bad += 1; continue
        for x in j:
            u, t, d = x.get("link"), x.get("title"), x.get("date_published")
            if u and 'cbsnews.com' in u and d and '2025-05-28' <= d[:10] <= '2025-06-14': dropped += 1; continue  # CBS re-published old stories with new dates
            if u and t and d: arts.setdefault(u.split("?")[0], (datetime.fromisoformat(d).astimezone(ET).date().isoformat(), " ".join(t.split()), " ".join((x.get("description") or "").split())[:200], x.get("source_url") or ""))
with gzip.open(ROOT / "data/clean/headlines.csv.gz", "wt", newline="", encoding="utf-8") as f:
    w = csv.writer(f); w.writerow(["date", "title", "link", "feed"]); w.writerows(sorted((d, t, u, s) for u, (d, t, _, s) in arts.items()))
tot, c = collections.Counter(), collections.defaultdict(collections.Counter)
for d, t, s, _ in arts.values():
    tot[d] += 1
    for k, r in TOP.items(): c[d][k] += bool(r.search(t + " " + s))
with open(ROOT / "data/clean/daily_news.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["date", "observed", "headlines"] + list(TOP)); d = date(2025, 1, 20)
    while d <= date(2026, 12, 28):
        i = d.isoformat(); ok = i in days_have and tot[i] > 0; w.writerow([i, int(ok), tot[i] if ok else ""] + [c[i][k] if ok else "" for k in TOP]); d += timedelta(1)
miss = [r for r in csv.DictReader(open(ROOT / "data/clean/daily_news.csv")) if r["observed"] == "0"]
print("CBS items dropped", dropped, ";", len(arts), "headlines; bad files", bad, "; missing days", len(miss), [m["date"] for m in miss][:60])
