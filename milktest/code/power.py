"""Smallest detectable lift for outcome A. Plants a true lift in simulated onset days, for precursors with different base coverage.
Thresholds: raw p<=.05, and the raw p that corresponds to maxT .05 (passed as argument, read off the finished scan)."""
import sys, csv, pathlib, numpy as np
from scipy.stats import binom
R = pathlib.Path(__file__).resolve().parents[1]; thr = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
rows = []
for n in (12, 23):
    for base in (.05, .10, .20, .30, .50, .70, .95):
        for name, a in (("raw .05", .05), ("maxT .05", thr)):
            k = np.arange(n + 1); crit = next((i for i in k if binom.sf(i - 1, n, base) <= a), None)
            pw = lambda L: 0 if crit is None else float(binom.sf(crit - 1, n, min(1, base * L)))
            need = next((round(L, 2) for L in np.arange(1, 1 / base + .01, .05) if pw(L) >= .8), None)
            rows.append([n, base, name, crit] + [round(pw(L), 3) if L * base <= 1 else "impossible" for L in (1.5, 2, 3, 5)] + [need or "none: undetectable at any lift"])
with open(R / "results/power_outcome_A.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("onset_days base_coverage threshold hits_needed power_1.5x power_2x power_3x power_5x smallest_lift_80pct".split()); w.writerows(rows)
for r in rows: print(*r, sep=" | ")
