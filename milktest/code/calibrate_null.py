"""Choose the null using ONLY random and silly series. Real series are not scored here."""
import csv, sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; o.NS = 2000
R = o.R; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = {k["name"]: i for i, k in enumerate(K)}
use = np.array([k["is_control"] == "1" and int(k["n_days"]) >= 5 for k in K]); rnd = np.array([k["family"] == "ctl_random" for k in K])[use]
n = o.n; seg = np.arange(n) * 4 // n; wk = (o.M["strata"] % 7 >= 5).astype(int); rec = o.M["strata"] // 7
for name in ("OUTCOME_A_primary", "OUTCOME_A_quiet30", "OUTCOME_B", "OUTCOME_B_no_somalia"):
    i = nm[name]
    for nul, st, sg in (("session", o.M["strata"], None), ("trend", wk + 2 * rec + 4 * seg, seg)):
        for b in ((1,) if "_A_" in name else (1, 10, 25, 50)):
            r = []
            for rev in (False, True):
                h, e, x, p, pm, z, p5 = o.run(o.X[i], o.C[i], o.X[use], o.C[use], st, 7, rev, b, sg)
                r.append(f"{'rev' if rev else 'fwd'} random {np.mean(p[rnd, 3] <= .05):.1%} silly {np.mean(p[~rnd, 3] <= .05):.1%} all-lags {np.mean(p[rnd] <= .05):.1%} maxT {int((p5[rnd].min(1) <= .05).sum())}")
            print(f"{name:21}{nul:8} block {b:3} |", " | ".join(r), flush=True)
