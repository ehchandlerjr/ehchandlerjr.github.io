"""Discover on the first 60% of days, freeze, test on the last 40%. Same scoring for every series."""
import csv, sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; from scan import LAGS; o.NS = 20000
R = o.R; M = o.M; X, C = M["X"], M["C"]; n = o.n; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = {k["name"]: i for i, k in enumerate(K)}; cut = int(.6 * n)
use = np.array([k["family"] != "military" for k in K]); ks = [k for k, u in zip(K, use) if u]; rows = []
for out in ("OUTCOME_A_primary", "OUTCOME_A_quiet30"):
    y = X[nm[out]]; a, b = y.copy(), y.copy(); a[cut:] = 0; b[:cut] = 0; ca, cb = C[nm[out]].copy(), C[nm[out]].copy(); ca[cut:] = 0; cb[:cut] = 0
    D = o.run(a, ca, X[use], C[use], M["strata"], 5); T = o.run(b, cb, X[use], C[use], M["strata"], 6)
    for i, k in enumerate(ks):
        for j, (lo, hi) in enumerate(LAGS):
            f = lambda Q: [int(Q[0][i, j]), int(Q[1][i, j]), round(float(Q[2][i, j] / Q[1][i, j]), 4) if Q[1][i, j] else "", round(float(Q[3][i, j]), 5)]
            rows.append([out, k["id"], k["name"], k["is_control"], k["n_days"], f"{lo}-{hi}", *f(D), *f(T)])
with open(R / "results/holdout.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("outcome id name is_control n_days lag d_hits d_elig d_exp d_p t_hits t_elig t_exp t_p".split()); w.writerows(rows)
for out in ("OUTCOME_A_primary", "OUTCOME_A_quiet30"):
    S = [r for r in rows if r[0] == out and int(r[4]) >= 5]; P = [r for r in S if r[9] <= .05]; ok = [r for r in P if r[13] <= .05 and r[11]]
    best = min((np.prod([1]) and r[13] for r in S if r[11]), default=1)
    print(f"{out}: test onsets {int(X[nm[out]][cut:].sum())}; discovery p<=.05: {len(P)} of {len(S)} series-lags ({sum(r[3]=='1' for r in P)} controls); replicate at p<=.05: {len(ok)} = {len(ok)/max(1,len(P)):.1%} ({sum(r[3]=='1' for r in ok)} controls)")
    for r in sorted(ok, key=lambda r: r[9])[:14]: print("   ", r[2], r[5], f"discovery {r[6]}/{r[7]} exp {r[8]:.0%} p {r[9]} | test {r[10]}/{r[11]} exp {r[12]:.0%} p {r[13]}")
    for r in S:
        if r[2] in ("epstein:document_release", "epstein", "us_buildup") and r[5] in ("0-1", "1-3", "1-7", "1-14"): print("  >", r[2], r[5], f"discovery {r[6]}/{r[7]} exp {r[8]:.0%} p {r[9]} | test {r[10]}/{r[11]} exp {r[12]:.0%} p {r[13]}")
