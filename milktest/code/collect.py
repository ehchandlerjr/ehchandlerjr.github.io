"""Resumable collectors. Usage: collect.py CACHE_DIR SOURCE. Each response is cached; reruns only fetch what is missing."""
import sys, json, time, pathlib, urllib.request, urllib.parse, urllib.error, calendar
from datetime import date
CACHE, SRC = pathlib.Path(sys.argv[1]), sys.argv[2]
OUT = CACHE / SRC; OUT.mkdir(parents=True, exist_ok=True)
TODAY = date(2026, 12, 29)

def get(url, name, pause=0.3, accept="*/*", fresh=False):
    p = OUT / name
    if p.exists() and not fresh: return p.read_bytes()
    for k in range(5):
        try:
            r = urllib.request.Request(url, headers={"User-Agent": "research-collector/1.0", "Accept": accept})
            b = urllib.request.urlopen(r, timeout=120).read()
            t = p.with_suffix(p.suffix + ".tmp"); t.write_bytes(b); t.rename(p); time.sleep(pause); return b
        except urllib.error.HTTPError as e:
            if e.code in (403, 404): print("FAIL", e.code, url, flush=True); return None
            err = e.code
        except Exception as e: err = repr(e)
        time.sleep(2 ** (k + 1))
    print("FAIL", err, url, flush=True); return None

def months():
    y, m = TODAY.year, TODAY.month
    while (y, m) >= (2017, 1):
        yield y, m
        y, m = (y, m - 1) if m > 1 else (y - 1, 12)

def fr():
    fields = "document_number publication_date signing_date effective_on type subtype title agencies action html_url executive_order_number significant docket_ids".split()
    for y, m in months():
        last = calendar.monthrange(y, m)[1]; got = 0; total = None
        for half, (a, b) in enumerate([(1, 15), (16, last)]):
            q = [("per_page", 1000), ("order", "oldest"), ("conditions[publication_date][gte]", f"{y}-{m:02d}-{a:02d}"), ("conditions[publication_date][lte]", f"{y}-{m:02d}-{b:02d}")] + [("fields[]", f) for f in fields]
            page = 1
            while True:
                d = get("https://www.federalregister.gov/api/v1/documents.json?" + urllib.parse.urlencode(q + [("page", page)]), f"{y}-{m:02d}-{half}-{page}.json")
                if not d: break
                d = json.loads(d); total = d.get("count", 0); got += len(d.get("results", []))
                if page >= d.get("total_pages", 0): break
                page += 1
            if total is not None and total >= 10000: print("CAPPED", y, m, half, total, flush=True)
        print("fr", y, m, got, flush=True)

def senate():
    for c, s in [(119, 2), (119, 1), (118, 2), (118, 1), (117, 2), (117, 1), (116, 2), (116, 1), (115, 2), (115, 1)]:
        d = get(f"https://www.senate.gov/legislative/LIS/roll_call_lists/vote_menu_{c}_{s}.xml", f"{c}_{s}.xml"); print("senate", c, s, len(d or b""), flush=True)

def bills():
    for c in (119, 118, 117, 116, 115):
        for t in "hr s hjres sjres hconres sconres hres sres".split():
            d = get(f"https://www.govinfo.gov/bulkdata/BILLSTATUS/{c}/{t}/BILLSTATUS-{c}-{t}.zip", f"{c}-{t}.zip", 1); print("bills", c, t, len(d or b""), flush=True)

def doj():
    page = 0
    while True:
        q = urllib.parse.urlencode({"pagesize": 50, "page": page, "sort": "date", "direction": "DESC", "fields": "title,date,url,component,topic,uuid"})
        d = get("https://www.justice.gov/api/v1/press_releases.json?" + q, f"{page:05d}.json", 0.4)
        if not d: break
        r = json.loads(d)["results"]
        if not r: break
        dated = [int(x["date"]) for x in r if x["date"]]; blank = len(r) - len(dated)
        if blank: print("BLANK DATES", page, blank, flush=True)
        if not dated: page += 1; continue
        oldest = min(dated)
        if page % 50 == 0: print("doj", page, date.fromtimestamp(oldest), flush=True)
        if oldest < 1484870400: break
        page += 1

def pages():
    for n, u in {"justsecurity": "https://www.justsecurity.org/124002/timeline-vessel-strikes-related-actions/", "cfr": "https://www.cfr.org/articles/guide-trumps-second-term-military-strikes-and-actions",
                 "militarytimes": "https://www.militarytimes.com/news/your-military/2025/11/06/a-list-of-us-military-strikes-against-alleged-drug-carrying-vessels/"}.items():
        print(n, len(get(u, n + ".html") or b""), flush=True)
    for t in range(16, 26): print("scotus", t, len(get(f"https://www.supremecourt.gov/opinions/slipopinion/{t}", f"scotus{t}.html") or b""), flush=True)

def house():
    for y in range(2026, 2016, -1):
        miss = 0
        for n in range(1, 1000):
            d = get(f"https://clerk.house.gov/evs/{y}/roll{n:03d}.xml", f"{y}-{n:03d}.xml", 0.15)
            if not d or b"<rollcall-vote" not in d:
                (OUT / f"{y}-{n:03d}.xml").unlink(missing_ok=True); miss += 1
                if miss >= 3: break
            else: miss = 0
        print("house", y, n - miss, flush=True)

def fred():
    import subprocess
    for sid in "DCOILWTICO DCOILBRENTEU SP500 VIXCLS DGS10 DGS2 DTWEXBGS CPIAUCSL UNRATE PAYEMS ICSA UMCSENT GASREGW".split():
        p = OUT / f"{sid}.csv"
        if not p.exists(): subprocess.run(["curl", "-sf", "--http1.1", "-m", "60", "-o", str(p), f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={sid}&cosd=2016-12-01"])
        print("fred", sid, p.stat().st_size if p.exists() else "FAIL", flush=True)

globals()[SRC](); print("DONE", SRC, flush=True)
