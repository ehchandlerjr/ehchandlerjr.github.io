"""What could this design have detected? Uses the simulated corrections themselves (maxT and minP), not a single raw p cutoff."""
import csv, json, sys, pathlib, numpy as np
from scipy.stats import binom
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; from scan import LAGS
o.NS = 20000; R, M = o.R, o.M; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = {k["name"]: i for i, k in enumerate(K)}; json.dump({k: v for k, v in nm.items() if k.startswith("OUTCOME")}, open(R / "results/outcome_rows.json", "w"))
u = np.array([k["family"] != "military" for k in K]); X, C = M["X"], M["C"]; i = nm["OUTCOME_A_primary"]; h, e, x, p, pm, z, p5, mp = o.run(X[i], C[i], X[u], C[u], M["strata"], 4, minp=20000)
sd, pb, crit, pc = o.run.sd, o.run.pbar, o.run.crit, o.run.pcrit; dense = X[u].sum(1) >= 5; ok = (sd > 1e-6) & (e > 0) & dense[:, None]; zmax = np.where(ok, (e - e * pb) / sd, 0); rt = ok & (zmax >= crit); rp = ok & (pb ** e < pc)
print(f"To pass maxT a series needs z >= {crit:.2f}; to pass minP, raw p < {pc:.2g}"); ks = [k for k, v in zip(K, u) if v]
for j, (lo, hi) in enumerate(LAGS): print(f"  lag {lo}-{hi}: {int((ok[:, j] & ~rt[:, j]).sum())} of {int(ok[:, j].sum())} series could not pass maxT even with a perfect record; minP {int((ok[:, j] & ~rp[:, j]).sum())}")
with open(R / "results/reach.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("id detectable_any_lag detectable_1_14".split()); w.writerows([k["id"], int((rt | rp)[a].any()), int((rt | rp)[a, 3])] for a, k in enumerate(ks))
rows = []
for b in (.05, .1, .2, .3, .5, .7, .95):
    n = 12; ss = np.median((sd / np.sqrt(np.maximum(e * pb * (1 - pb), 1e-9)))[ok & (abs(pb - b) < .1 * max(b, .3))]); hh = np.arange(n + 1); s = np.sqrt(n * b * (1 - b)) * ss; surv = binom.sf(hh - 1, n, b)
    for nmth, passes in (("one test, p<=.05", surv <= .05), ("maxT", (hh - n * b) / s >= crit), ("minP", surv < pc)):
        need = hh[passes].min() if passes.any() else None; pw = lambda L: 0. if need is None else float(binom.sf(need - 1, n, min(1, L * b))); G = np.arange(1, 1 / b + 1e-9, .02); g = [L for L in G if pw(L) >= .8]; rows.append([b, nmth, need if need is not None else "impossible", *[round(pw(L), 3) if L * b <= 1.0001 else "n/a (over 100%)" for L in (1.5, 2, 3, 5)], round(min(g), 2) if g else "none"])
with open(R / "results/power_outcome_A.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("base_rate correction hits_needed_of_12 power_1.5x power_2x power_3x power_5x smallest_lift_at_80pct".split()); w.writerows(rows)
for r in rows: print("  ", *r, sep=" | ")
for k in ("epstein", "epstein:document_release", "control_dairy", "mcdonalds_launch", "control_post_office", "us_buildup", "attack_on_us_forces", "talks_failed"): a = [q["name"] for q in ks].index(k); print(k, "detectable at", [f"{lo}-{hi}" for j, (lo, hi) in enumerate(LAGS) if (rt | rp)[a, j]])
