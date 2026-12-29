"""Stage 5 and deliverables 6-7: Spurious Timeline Generator. Real dates and sources; each timeline is followed by its misses.
Rule: best MILK series by meme appeal, real events only (no random series), at most 3 per family, duplicates dropped."""
import csv, gzip, json, pathlib, collections, numpy as np, pandas as pd
from datetime import date, timedelta
R = pathlib.Path(__file__).resolve().parents[1]; D0 = date(2025, 1, 20); D = pd.read_csv(R / "results/scorecards.csv"); M = np.load(R / "results/matrix.npz"); ids = {i: k for k, i in enumerate(M["ids"])}; X, C = M["X"], M["C"]
ex = collections.defaultdict(dict)
for r in csv.DictReader(gzip.open(R / "data/clean/series_examples.csv.gz", "rt", encoding="utf-8")): ex[r["series"]][r["date"]] = (r["description"], r["source_url"])
on = collections.defaultdict(list); [on[a].append(b) for a, b, *_ in json.load(open(R / "data/clean/outcomes.json"))["A_primary"]]
def url(d, c):
    for f in ("strikes_other", "iran"):
        for x in csv.DictReader(open(R / f"data/research/{f}.csv", encoding="utf-8")):
            if x["date_occurred"] == d and x["type"] == "us_strike" and (x["country"] == c or (c == "Iran" and f == "iran") or c == "Boats" and "vessel" in x["description"].lower()): return x["source_url"]
    if c == "Boats": return "https://www.militarytimes.com/news/your-military/2025/11/06/a-list-of-us-military-strikes-against-alleged-drug-carrying-vessels/"
    return ""
OU = {d: [(c, url(d, c)) for c in cs] for d, cs in sorted(on.items())}
def card(r):
    x, c = X[ids[r.id]], C[ids[r.id]]; days = np.flatnonzero(x); hits, miss = [], []
    for d, cs in OU.items():
        i = (date.fromisoformat(d) - D0).days; o = " and ".join(k for k, _ in cs)
        if i < 14 or (c[i - 14:i] == 0).any(): miss.append(dict(onset=d, where=o, url=cs[0][1], why="not scored: data missing or too early")); continue
        w = days[(days >= i - 14) & (days <= i - 1)]
        if len(w): e = str(D0 + timedelta(int(w[-1]))); t, u = ex[r["name"]].get(e, ("", "")); hits.append(dict(date=e, event=t, source=u, gap=int(i - w[-1]), onset=d, where=o, url=cs[0][1]))
        else: miss.append(dict(onset=d, where=o, url=cs[0][1], why="nothing in the 14 days before"))
    oi = [(date.fromisoformat(d) - D0).days for d in OU]; lone = [int(d) for d in days if not any(1 <= i - d <= 14 for i in oi) and d < X.shape[1] - 14]; k = lone[:: max(1, len(lone) // 4)][:4]
    return dict(name=r["name"], family=r.family, label=r.label, control=int(r.is_control), days=len(days), preceded=int(r.preceded), scored=int(r.onsets), expected=round(float(r.expected_hits), 1), mean_gap=round(float(r.mean_gap), 1), streak=int(r.streak), base_coverage=round(float(r.base_coverage), 3), p_1_14=float(r.p_1_14), hits=hits, missed_onsets=miss, false_alarms=len(lone), false_alarm_examples=[dict(date=(e := str(D0 + timedelta(d))), event=ex[r["name"]].get(e, ("", ""))[0], source=ex[r["name"]].get(e, ("", ""))[1]) for d in k])
if __name__ == "__main__":
    q = D[(D.label == "MILK") & (D.family != "ctl_random") & (D.preceded > 0)].sort_values("rank_A"); pick, fam, seen = [], collections.Counter(), set()
    for _, r in q.iterrows():
        key = X[ids[r.id]].tobytes()
        if fam[r.family] >= 3 or key in seen or r["name"] not in ex: continue
        fam[r.family] += 1; seen.add(key); pick.append(card(r))
        if len(pick) == 25: break
    E = [card(r) for _, r in D[D["name"].isin(["epstein", "epstein:document_release"])].iterrows()]; best = pick[0]; json.dump(dict(milk=pick, epstein=E), open(R / "results/spurious_timelines.json", "w"), indent=1, ensure_ascii=False)
    with open(R / "results/spurious_timelines.md", "w") as f:
        f.write("# Spurious timelines\n\nReal dates, real sources, no meaning. Each one is followed by what it leaves out. All were labelled MILK by the same rules used for every series.\n")
        for n, t in enumerate(pick, 1):
            f.write(f"\n## {n}. {t['name']}\n\n**THEY DON'T WANT YOU TO NOTICE.** {t['preceded']} of {t['scored']} new U.S. military actions came within 14 days of this. Average gap: {t['mean_gap']} days. Streak: {t['streak']} in a row.\n\n"); [f.write(f"- {h['date']}: [{h['event'] or t['name']}]({h['source']}) → {h['gap']} day{'s' * (h['gap'] != 1)} later, [{h['where']}]({h['url']}) ({h['onset']})\n") for h in t["hits"]]
            f.write(f"\n**What it leaves out.** This happens so often that {t['base_coverage']:.0%} of all days have one in the 14 days before. Chance alone predicts {t['expected']} of {t['scored']} (p = {t['p_1_14']:.2g}). It also happened on {t['false_alarms']} days with no new military action in the next 14 days.\n"); [f.write(f"- {"Not scored" if m["why"].startswith("not scored") else "Missed"}: {m['where']}, {m['onset']} ({m["why"].removeprefix("not scored: ")})\n") for m in t["missed_onsets"]]; [f.write(f"- False alarm: {a['date']}: [{a['event']}]({a['source']})\n") for a in t["false_alarm_examples"]]
    print(len(pick), [p["name"] for p in pick])
