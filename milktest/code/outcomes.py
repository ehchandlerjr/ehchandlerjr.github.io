"""Outcome series from the research files, by rule.
A_primary (prereg): new country, new campaign or major escalation, 30+ quiet days in that theater, and an ongoing war counts once.
A_loose: same, but any strike type qualifies. A_quiet30: any strike after 30+ quiet days, ongoing wars included.
A first observed strike has gap None: quiet before the window is unverified until the 2017-2024 file is merged."""
import csv, json, pathlib, collections
from datetime import date
R = pathlib.Path(__file__).resolve().parents[1]
def load(p): return list(csv.DictReader(open(R / p, encoding="utf-8")))
S = collections.defaultdict(dict)
for f in ("strikes_other", "iran"):
    for x in load(f"data/research/{f}.csv"):
        if x["type"] == "us_strike" and x["date_occurred"]:
            c = "Iran" if f == "iran" else x["country"]; S[c].setdefault(date.fromisoformat(x["date_occurred"]), x)
for x in load("data/clean/boat_strikes_militarytimes.csv"): S["Boats"].setdefault(date.fromisoformat(x["date"]), dict(subtype="continuing", description=x["text"], confidence="high: two sources"))
S["Boats"][min(S["Boats"])]["subtype"] = "campaign_start"
WARS = {"Iran": date(2026, 2, 28), "Boats": date(2025, 9, 2), "Yemen": date(2025, 3, 15), "Somalia": date(2025, 2, 1)}
NEW = {'new_country', 'campaign_start', 'major_escalation'}
primary, strict, quiet = [], [], []
for c, d in S.items():
    prev = None
    for k in sorted(d):
        gap = (k - prev).days if prev else None; new = gap is None or gap > 30
        if new: quiet.append((k.isoformat(), c, gap, d[k]["subtype"], d[k]["confidence"]))
        if new and not (c in WARS and k > WARS[c]): strict.append((k.isoformat(), c, gap, d[k]["subtype"], d[k]["confidence"]))
        if new and d[k]['subtype'] in NEW and not (c in WARS and k > WARS[c]): primary.append((k.isoformat(), c, gap, d[k]['subtype'], d[k]['confidence']))
        prev = k
B = sorted({k for d in S.values() for k in d})
if __name__ == "__main__":
    print("strike days by theater", {c: len(d) for c, d in S.items()}, "| any-strike days", len(B), "of", (date(2026, 12, 29) - date(2025, 1, 20)).days)
    print("without Somalia", len({k for c, d in S.items() if c != "Somalia" for k in d}))
    for n, L in (("A_primary", primary), ("A_loose", strict), ("A_quiet30", quiet)):
        print(n, len(L), "onsets on", len({x[0] for x in L}), "days"); [print("  ", *x, sep=" | ") for x in sorted(L)]
    json.dump(dict(A_primary=sorted(primary), A_loose=sorted(strict), A_quiet30=sorted(quiet), B=[b.isoformat() for b in B]), open(R / "data/clean/outcomes.json", "w"), indent=1)
