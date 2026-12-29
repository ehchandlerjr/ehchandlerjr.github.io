"""Westfall-Young maxT for each military outcome. Outcome calendars are resimulated; all precursors stay fixed, so their mutual overlap is kept.
Sees opaque ids only. Null 'session' keeps weekday x recess; null 'trend' keeps weekday-class x recess x quarter of the window."""
import csv, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import sim_segments, covered, LAGS
R = pathlib.Path(__file__).resolve().parents[1]; M = np.load(R / "results/matrix.npz"); X, C = M["X"], M["C"]; n = X.shape[1]; NS = int(sys.argv[1]) if __name__ == "__main__" and len(sys.argv) > 1 else 100_000
def run(y, cy, F, FC, strata, seed, reverse=False, block=1, seg=None):
    """F: series x days used as precursors. Returns hits, eligible, expected, raw p, maxT p, z."""
    seg = np.zeros(len(y), np.int64) if seg is None else seg
    if reverse: seg = seg.max() - seg[::-1]
    if reverse: y, cy, F, FC, strata = y[::-1], cy[::-1], F[:, ::-1], FC[:, ::-1], strata[::-1]
    y, cy, F, FC, strata = (np.ascontiguousarray(v) for v in (y, cy, F, FC, strata)); L = len(LAGS); A = len(F)
    W = np.stack([covered(F, lo, hi) for lo, hi in LAGS]); BAD = np.stack([covered(1 - FC, lo, hi) for lo, hi in LAGS])
    for k, (lo, hi) in enumerate(LAGS): BAD[k][:, :hi] = 1
    E = (1 - BAD); W = (W * E).reshape(A * L, n).T; E = E.reshape(A * L, n).T
    st = np.where(cy > 0, strata, -1); days = np.flatnonzero(y); sim = sim_segments(days, st.astype(np.int64), seg.astype(np.int64), NS, seed, block).astype(np.float32)
    h, e = y.astype(np.float32) @ W, y.astype(np.float32) @ E
    H, G = np.empty((NS, A * L), np.float32), np.empty((NS, A * L), np.float32)
    for s in range(0, NS, 10_000): H[s:s + 10_000] = sim[s:s + 10_000] @ W; G[s:s + 10_000] = sim[s:s + 10_000] @ E
    pbar = H.sum(0) / np.maximum(G.sum(0), 1); H -= G * pbar; obs = h - e * pbar; sd = np.sqrt((H ** 2).mean(0)); ok = (sd > 1e-6) & (e > 0); sd[~ok] = 1
    H /= sd; z = np.where(ok, obs / sd, 0); p = (1 + (H >= z - 1e-5).sum(0)) / (NS + 1); mx = np.sort(np.where(ok, H, -9).max(1)); pm = (1 + NS - np.searchsorted(mx, z - 1e-5)) / (NS + 1)
    dense = np.tile(F.sum(1) >= 5, L); mx5 = np.sort(np.where(ok & dense, H, -9).max(1)); pm5 = (1 + NS - np.searchsorted(mx5, z - 1e-5)) / (NS + 1)
    return [v.reshape(L, A).T for v in (h, e, e * pbar, np.where(ok, p, 1), np.where(ok, pm, 1), z, np.where(ok & dense, pm5, np.nan))]
if __name__ == "__main__":
    key = {r["name"]: (i, r) for i, r in enumerate(csv.DictReader(open(R / "results/series_key.csv")))}
    fam = [r["family"] for _, r in sorted(key.values(), key=lambda t: t[0])] if len(key) == len(X) else [r["family"] for r in csv.DictReader(open(R / "results/series_key.csv"))]
    use = np.array([f != "military" for f in fam]); ids = M["ids"][use]
    seg = np.arange(n) * 4 // n; wk = (M["strata"] % 7 >= 5).astype(np.int64); rec = M["strata"] // 7
    with open(R / "results/outcome_scan.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow("outcome null direction id lag hits eligible expected precursor_rate expected_rate lift p_raw p_maxT p_maxT_n5plus z".split())
        for o in [k for k in key if k.startswith("OUTCOME_A")] + ["OUTCOME_B", "OUTCOME_B_no_somalia"]:
            i = key[o][0]
            for nul, st, sg in (("session", M["strata"], None), ("trend", wk + 2 * rec + 4 * seg, seg)):
                for dr in ("forward", "reversed"):
                    h, e, x, p, pm, z, p5 = run(X[i], C[i], X[use], C[use], st, 20250120, dr == "reversed", 50 if o.startswith("OUTCOME_B") else 1, sg)
                    for a in range(len(ids)):
                        for k, (lo, hi) in enumerate(LAGS):
                            if e[a, k]: w.writerow([o, nul, dr, ids[a], f"{lo}-{hi}", int(h[a, k]), int(e[a, k]), round(float(x[a, k]), 3), round(float(h[a, k] / e[a, k]), 4), round(float(x[a, k] / e[a, k]), 4), round(float(h[a, k] / x[a, k]), 3) if x[a, k] else "", f"{p[a, k]:.3g}", f"{pm[a, k]:.3g}", f"{p5[a, k]:.3g}", round(float(z[a, k]), 2)])
            print(o, "done", flush=True)
