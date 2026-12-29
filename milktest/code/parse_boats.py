"""Parse the Military Times running list into dated events. Usage: parse_boats.py militarytimes.txt"""
import re, sys, csv, pathlib
from datetime import date
URL = "https://www.militarytimes.com/news/your-military/2025/11/06/a-list-of-us-military-strikes-against-alleged-drug-carrying-vessels/"
M = {m: i + 1 for i, m in enumerate("jan feb mar apr may jun jul aug sep oct nov dec".split())}
W = {"two": 2, "three": 3, "four": 4}
out, year = [], None
for ln in open(sys.argv[1], encoding="utf-8"):
    h = re.fullmatch(r"([A-Z][a-z]+) (20\d\d)\s*", ln)
    if h: year = int(h[2]); continue
    m = re.match(r"([A-Z][a-z]{2})[a-z.]* (\d{1,2}): (.+)", ln)
    if not m or not year: continue
    d = date(year, M[m[1].lower()], int(m[2])); t = m[3].strip()
    n = re.search(r"\b(two|three|four)\b (?:\w+ ){0,3}?strikes\b", t)
    theater = "eastern Pacific" if "eastern Pacific" in t else "Caribbean" if "Caribbean" in t else "unspecified"
    basis = "announcement" if re.match(r"(U\.S\. Southern Command|Hegseth|Defense Secretary|Trump).{0,40}(announced|confirmed|said|took)", t) else "occurrence as stated"
    out.append(dict(date=d.isoformat(), theater=theater, strikes_stated=W[n[1]] if n else 1, date_basis=basis, text=t, source_url=URL))
out.sort(key=lambda r: r["date"])
p = pathlib.Path(__file__).resolve().parents[1] / "data/clean/boat_strikes_militarytimes.csv"
with open(p, "w", newline="", encoding="utf-8") as f: w = csv.DictWriter(f, out[0]); w.writeheader(); w.writerows(out)
print(len(out), "entries", len({r["date"] for r in out}), "days", sum(r["strikes_stated"] for r in out), "strikes", out[0]["date"], out[-1]["date"])
