"""Own Westfall-Young maxT and minP for OUTCOME_A_primary, all non-military series x 7 lags. No project code."""
import numpy as np
from scipy.stats import rankdata
from indep_eca import *
oi = name.index("OUTCOME_A_primary"); days = np.flatnonzero(X[oi]); use = np.array([i for i in range(len(K)) if fam[i] != "military"]); dense = np.tile(X[use].sum(1) >= 5, 7)
W = np.vstack([windows(X[use], *l) for l in LAGS]); E = np.vstack([eligible(C[use], *l) for l in LAGS]); h, e = (W & E)[:, days].sum(1), E[:, days].sum(1)
lab = lambda j: f"{name[use[j % len(use)]]} {LAGS[j // len(use)][0]}-{LAGS[j // len(use)][1]} {h[j]}/{e[j]}"
rng = np.random.default_rng(4242); NS = 10000
for q, S in (("perm", draw_perm(days, NS, rng)), ("snap", draw_snap(days, NS, rng)), ("circ", draw_circ(days))):
    H, G = stats(W, E, S); pb, p, T, t = pvals(h, e, H, G); sd = np.sqrt((T.astype(np.float32) ** 2).mean(0)); ok = (sd > 1e-6) & (e > 0); sd[~ok] = 1; Z = (T / sd).astype(np.float32); z = t / sd; del T, H, G
    for nm_, keep in (("all", ok), ("n>=5", ok & dense)):
        mx = Z[:, keep].max(1); pm = np.where(keep, [(1 + (mx >= v - 1e-5).sum()) / (len(mx) + 1) for v in z], 9); o = np.argsort(pm, kind="stable")[:4]
        print(f"{q:5} maxT {nm_:5} smallest corrected p {pm.min():.3f} |", "; ".join(f"{lab(j)} z {z[j]:.2f} pT {pm[j]:.3f}" for j in o), flush=True)
    keep = np.flatnonzero(ok & dense); mn = np.ones(len(Z))
    for j in keep: mn = np.minimum(mn, rankdata(-np.round(Z[:, j], 5), "max") / len(Z))
    pp = np.array([(1 + (mn <= p[j] + 1e-9).sum()) / (len(mn) + 1) for j in keep]); o = np.argsort(pp, kind="stable")[:4]
    print(f"{q:5} minP n>=5  smallest corrected p {pp.min():.3f} |", "; ".join(f"{lab(keep[j])} raw {p[keep[j]]:.2g} pT {pp[j]:.3f}" for j in o), "| raw p that maps to .05:", np.quantile(mn, .05), flush=True)
    del Z
