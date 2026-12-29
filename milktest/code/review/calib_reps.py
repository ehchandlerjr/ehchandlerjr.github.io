"""False positives of the PROJECT session null when onsets are truly unrelated to every precursor. New fake onset calendars each time, real precursors.
Generators: uniform-in-stratum, circular shift of the real calendar, the project's own null (snap, should give 5%), and onsets with a rising trend. Usage: calib_reps.py GEN REPS [SEED]"""
import sys, pathlib, numpy as np
from paths import ROOT; sys.path.insert(0, str(ROOT / "code")); import outcome_scan as o; from scan import sim_segments
from indep_eca import X, C, ST, name, fam, n, draw_perm
o.NS = 2000; gen, reps = sys.argv[1], int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 5); days = np.flatnonzero(X[name.index("OUTCOME_A_primary")])
use = np.array([i for i in range(len(name)) if fam[i] != "military"]); F, FC = X[use].astype(np.uint8), C[use].astype(np.uint8); d5 = X[use].sum(1) >= 5
rnd = np.array([fam[i] == "ctl_random" for i in use]) & d5; real = np.array([fam[i] != "ctl_random" for i in use]) & d5; out = []
for r in range(reps):
    if gen == "perm": d = draw_perm(days, 1, rng)[0]
    elif gen == "circ": d = (days + rng.integers(n)) % n
    elif gen == "snap": d = np.flatnonzero(sim_segments(days, ST.astype(np.int64), np.zeros(n, np.int64), 1, 50000 + r, 1)[0])
    else: w = (np.arange(n) + 50.) ** 1.0; d = rng.choice(n, len(days), replace=False, p=w / w.sum())
    y = np.zeros(n, np.uint8); y[d] = 1; h, e, x, p, pm, z, p5 = o.run(y, np.ones(n, np.uint8), F, FC, ST, 100 + r); out.append([np.nanmin(p5) <= .05, pm.min() <= .05, np.mean(p[rnd, 3] <= .05), np.mean(p[real, 3] <= .05), np.mean(p[rnd] <= .05)])
a = np.array(out); print(gen, "reps", reps, "| familywise error n>=5 %.0f%%, all %.0f%%" % (100 * a[:, 0].mean(), 100 * a[:, 1].mean()), "| raw p<=.05 at 1-14d: random %.1f%% real %.1f%%" % (100 * a[:, 2].mean(), 100 * a[:, 3].mean()), "| rate per calendar for the 185 random series: sd %.1f%%, 5-95%% range %.1f-%.1f%% (binomial sd would be %.1f%%)" % (100 * a[:, 2].std(), *100 * np.quantile(a[:, 2], [.05, .95]), 100 * np.sqrt(a[:, 2].mean() * (1 - a[:, 2].mean()) / rnd.sum())))
