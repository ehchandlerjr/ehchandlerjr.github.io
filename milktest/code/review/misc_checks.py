"""Same-day hits, December cluster, coverage overrides, duplicates, random-control provenance, pairs-vs-outcome agreement, stationarity."""
import sys, pathlib, numpy as np, csv
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1])); import outcome_scan as o, pairs
from indep_eca import *
from datetime import date, timedelta
D = lambda i: (date(2025, 1, 20) + timedelta(int(i))).isoformat(); oi = name.index("OUTCOME_A_primary"); days = np.flatnonzero(X[oi])
print("SAME-DAY share of 0-1 hits"); 
for q in ("epstein:document_release", "epstein", "random_097", "attack_on_us_forces", "us_buildup", "talks_failed", "evacuation"):
    i = name.index(q); s = [D(d) for d in days if X[i, d]]; y = [D(d) for d in days if d and X[i, d - 1]]; print(f"  {q:26} same day {s} | day before {y}")
i = name.index("epstein:document_release"); W = {l: windows(X[[i]], *l)[0] for l in LAGS[:4]}; print("document_release hits by onset", {f"{l}": [D(d) for d in days if W[l][d]] for l in list(W)[:3]})
j = name.index("control_post_office:became_law"); print("post office became_law day", [D(d) for d in np.flatnonzero(X[j])])
# one onset per cluster (onsets within 14 days merged to the first)
yc = X[oi].copy(); keep = [days[0]]; [keep.append(d) for d in days[1:] if d - keep[-1] > 14]; yc[:] = False; yc[keep] = True; print("onsets after merging within 14 days:", len(keep), [D(d) for d in keep])
sel = [name.index(q) for q in ("epstein:document_release", "random_097", "fr:merit_systems_protection_board:rule", "control_post_office:became_law", "epstein", "us_buildup")]; o.NS = 20000
for lab, y in (("all 12", X[oi]), ("clusters merged", yc)):
    r = o.run(y.astype(np.uint8), np.ones(n, np.uint8), X[sel].astype(np.uint8), C[sel].astype(np.uint8), ST, 9)
    for a, s in enumerate(sel): print(f"  {lab:16}{name[s]:40}", " | ".join(f"{LAGS[k][0]}-{LAGS[k][1]}: {int(r[0][a, k])}/{int(r[1][a, k])} p {r[3][a, k]:.3g}" for k in range(4)))
# outcome-resampled p vs precursor-resampled p
rng = np.random.default_rng(1); pool = [i for i in range(len(name)) if fam[i] != "military" and X[i].sum() >= 5]; pick = sorted(set(rng.choice(pool, 60, replace=False)) | {i}); r = o.run(X[oi].astype(np.uint8), np.ones(n, np.uint8), X[pick].astype(np.uint8), C[pick].astype(np.uint8), ST, 9)
big = 0; tot = 0; ex = []; mm = 0
for a, s in enumerate(pick):
    q = pairs.one(s, "session", 5000)
    for k in range(4):
        tot += 1; mm += int(q["hits"][oi, k] != r[0][a, k] or q["elig"][oi, k] != r[1][a, k]); f = q["p_up"][oi, k] / r[3][a, k]
        if f > 2 or f < .5: big += 1; ex.append((name[s], LAGS[k], int(r[0][a, k]), round(float(r[3][a, k]), 4), round(float(q["p_up"][oi, k]), 4)))
print("pairs.py vs outcome_scan.py: hit/eligible mismatches", mm, "| p differs >2x", big, "of", tot); [print("   ", *e) for e in sorted(ex, key=lambda e: min(e[3:]))[:12]]
dup = {}; [dup.setdefault(X[i].tobytes(), []).append(name[i]) for i in range(len(name)) if fam[i] != "military"]; print("identical series groups", sum(len(v) > 1 for v in dup.values()), "redundant rows", sum(len(v) - 1 for v in dup.values()))
Q = lambda i: np.array([X[i, q * 177:(q + 1) * 177].sum() for q in range(4)]); chi = lambda c: ((c - c.mean()) ** 2 / c.mean()).sum()
re = [i for i in range(len(name)) if fam[i] != "military" and not fam[i].startswith(("ctl_", "control_")) and X[i].sum() >= 20]; ra = [i for i in range(len(name)) if fam[i] == "ctl_random" and X[i].sum() >= 20]
print("unevenness over quarters (chi2, 3 df) median / 90th pct: real", np.quantile([chi(Q(i)) for i in re], [.5, .9]).round(1), "random", np.quantile([chi(Q(i)) for i in ra], [.5, .9]).round(1))
print("onsets by quarter", Q(oi), "| onsets excluded by left edge per lag", [int((days < hi).sum()) for lo, hi in LAGS], "| reversed", [int((days > n - 1 - hi).sum()) for lo, hi in LAGS])
