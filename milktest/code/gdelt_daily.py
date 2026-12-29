"""Stream GDELT 1.0 daily event files from GDELT's public bucket and keep daily aggregates only. Usage: gdelt_daily.py CACHE_DIR"""
import sys, io, csv, zipfile, json, pathlib, urllib.request, collections
from datetime import date, timedelta
from concurrent.futures import ThreadPoolExecutor
OUT = pathlib.Path(sys.argv[1]) / "gdelt"; OUT.mkdir(parents=True, exist_ok=True)
def day(d):
    p = OUT / f"{d:%Y%m%d}.json"
    if p.exists(): return
    try: b = urllib.request.urlopen(f"https://storage.googleapis.com/data.gdeltproject.org/events/{d:%Y%m%d}.export.CSV.zip", timeout=120).read()
    except Exception as e: print("FAIL", d, repr(e)[:80], flush=True); return
    c = collections.Counter(); z = zipfile.ZipFile(io.BytesIO(b))
    for r in csv.reader(io.TextIOWrapper(z.open(z.namelist()[0]), "utf-8", "replace"), delimiter="\t", quoting=csv.QUOTE_NONE):
        if len(r) < 57: continue
        c["events"] += 1; a, t, root, art = r[7], r[17], r[28], int(r[33] or 0); c["articles"] += art
        if a == "USA": c["usa_actor"] += 1; c["usa_root_" + root] += 1
        if t == "USA" and root in ("18", "19", "20"): c["force_against_usa"] += 1
    p.write_text(json.dumps(c))
days = [date(2026, 12, 27) - timedelta(i) for i in range((date(2026, 12, 27) - date(2025, 1, 1)).days + 1)]
with ThreadPoolExecutor(2) as ex: list(ex.map(day, days))
print("DONE", len(list(OUT.glob("*.json"))), "of", len(days), flush=True)
