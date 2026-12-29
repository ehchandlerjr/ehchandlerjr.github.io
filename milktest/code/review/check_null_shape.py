"""Uses project sim_segments: does the 'session' null draw days uniformly inside each weekday x recess stratum?"""
import sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1])); import outcome_scan as o; from scan import sim_segments
from indep_eca import X, C, ST, name, fam, n, windows, eligible, LAGS
from datetime import date, timedelta
y = X[name.index("OUTCOME_A_primary")]; days = np.flatnonzero(y); S = sim_segments(days, ST.astype(np.int64), np.zeros(n, np.int64), 100000, 1, 1).mean(0)
u = np.zeros(n); [u.__setitem__(ST == s, (ST[days] == s).sum() / (ST == s).sum()) for s in np.unique(ST)]
r = np.where(u > 0, S / np.where(u > 0, u, 1), np.nan); print("draw prob / uniform within stratum: min %.2f  5%% %.2f median %.2f 95%% %.2f max %.2f" % tuple(np.nanquantile(r, [0, .05, .5, .95, 1])))
for i in np.argsort(-np.nan_to_num(r))[:6]: print("  most over-drawn", date(2025, 1, 20) + timedelta(int(i)), "stratum", ST[i], "ratio", round(r[i], 2))
use = np.array([i for i in range(len(name)) if fam[i] != "military" and X[i].sum() >= 5]); 
for l in LAGS[:4]:
    W, E = windows(X[use], *l), eligible(C[use], *l); a = (W & E) @ S / (E @ S); b = (W & E) @ u / (E @ u); d = a / np.maximum(b, 1e-9)
    print(l, "expected rate, project null / uniform: 1%% %.2f 5%% %.2f median %.2f 95%% %.2f 99%% %.2f" % tuple(np.quantile(d, [.01, .05, .5, .95, .99])), "| document_release", round(float(d[list(use).index(name.index("epstein:document_release"))]), 2))
