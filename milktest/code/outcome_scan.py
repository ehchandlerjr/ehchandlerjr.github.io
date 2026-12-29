"""Westfall-Young maxT for each military outcome. Outcome calendars are resimulated; all precursors stay fixed, so their mutual overlap is kept.
Writes opaque ids; names are read only to pick the outcome and drop military series. Null 'session' keeps weekday x recess; null 'trend' keeps weekday-class x recess x quarter of the window."""
import csv, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import sim_segments, covered, LAGS
R = pathlib.Path(__file__).resolve().parents[1]; M = np.load(R / "results/matrix.npz"); X, C = M["X"], M["C"]; n = X.shape[1]; NS = int(sys.argv[1]) if __name__ == "__main__" and len(sys.argv) > 1 else 100_000
def run(y, cy, F, FC, strata, seed, reverse=False, block=1, seg=None, LAGS=LAGS, minp=0):
    """F: series x days used as precursors. Returns hits, eligible, expected, raw p, maxT p, z."""
    seg = np.zeros(len(y), np.int64) if seg is None else seg
    if reverse: seg = seg.max() - seg[::-1]
    if reverse: y, cy, F, FC, strata = y[::-1], cy[::-1], F[:, ::-1], FC[:, ::-1], strata[::-1]
    y, cy, F, FC, strata = (np.ascontiguousarray(v) for v in (y, cy, F, FC, strata)); L = len(LAGS); A = len(F)
    W = np.stack([covered(F, lo, hi) for lo, hi in LAGS]); BAD = np.stack([covered(1 - FC, lo, hi) for lo, hi in LAGS])
    for k, (lo, hi) in enumerate(LAGS): BAD[k][:, :hi] = 1
    E = (1 - BAD); W = (W * E).reshape(A * L, n).T; E = E.reshape(A * L, n).T
    st = np.where(cy > 0, strata, -1); days = np.flatnonzero(y); sim = sim_segments(days, st.astype(np.int64), seg.astype(np.int64), NS, seed, block).astype(np.float32)
    h, e = y.astype(np.float32) @ W, y.astype(np.float32) @ E; T = A * L; dense = np.tile(F.sum(1) >= 5, L); m = min(minp, NS)
    pbar, sd, ok, z, p = np.zeros(T), np.ones(T), np.zeros(T, bool), np.zeros(T), np.ones(T); mx, mx5, best = np.full(NS, -9., np.float32), np.full(NS, -9., np.float32), np.full(m, 2.0)
    for k in range(L):  # one lag at a time, to bound memory
        c = slice(k * A, (k + 1) * A); H, G = sim @ W[:, c], sim @ E[:, c]; pb = H.sum(0) / np.maximum(G.sum(0), 1); G *= pb.astype(np.float32); H -= G; del G
        s = np.sqrt((H.astype(np.float32) ** 2).mean(0, dtype=np.float64)); o = (s > 1e-6) & (e[c] > 0); s[~o] = 1; H /= s.astype(np.float32); zz = np.where(o, (h[c] - e[c] * pb) / s, 0)
        p[c] = np.where(o, (1 + (H >= (zz - 1e-4).astype(np.float32)).sum(0)) / (NS + 1), 1); pbar[c], sd[c], ok[c], z[c] = pb, s, o, zz
        H[:, ~o] = -9; np.maximum(mx, H.max(1), out=mx); d = o & dense[c]
        if d.any(): np.maximum(mx5, H[:, d].max(1), out=mx5)
        if m:  # Westfall-Young minP on the first m calendars: gives frequent series a fair chance, which maxT on z does not
            for i in np.flatnonzero(d): _, inv, ct = np.unique(np.round(H[:m, i], 3), return_inverse=True, return_counts=True); best = np.minimum(best, (np.cumsum(ct[::-1])[::-1] / m)[inv])
    mx.sort(); mx5.sort(); pm = (1 + NS - np.searchsorted(mx, z - 1e-4)) / (NS + 1); pm5 = (1 + NS - np.searchsorted(mx5, z - 1e-4)) / (NS + 1); extra = []
    if m: best.sort(); q = np.where(ok & dense, (1 + np.searchsorted(best, np.maximum(p, 1 / m) + 1e-9, side="right")) / (m + 1), np.nan); extra = [q]
    run.crit = float(np.quantile(mx5, .95)); run.sd = sd.reshape(L, A).T; run.pbar = pbar.reshape(L, A).T
    if m: run.pcrit = float(np.quantile(best, .05))
    return [v.reshape(L, A).T for v in (h, e, e * pbar, p, np.where(ok, pm, 1), z, np.where(ok & dense, pm5, np.nan), *extra)]
if __name__ == "__main__":
    key = {r["name"]: (i, r) for i, r in enumerate(csv.DictReader(open(R / "results/series_key.csv")))}
    fam = [r["family"] for _, r in sorted(key.values(), key=lambda t: t[0])] if len(key) == len(X) else [r["family"] for r in csv.DictReader(open(R / "results/series_key.csv"))]
    use = np.array([f != "military" for f in fam]); ids = M["ids"][use]
    seg = np.arange(n) * 4 // n; wk = (M["strata"] % 7 >= 5).astype(np.int64); rec = M["strata"] // 7
    with open(R / ("results/outcome_scan.csv" if len(sys.argv) < 3 else f"results/os_{sys.argv[2]}.csv"), "w", newline="") as f:
        w = csv.writer(f); w.writerow("outcome null direction id lag hits eligible expected precursor_rate expected_rate lift p_raw p_maxT p_maxT_n5plus z p_minP".split())
        for o in (sys.argv[2:] or [k for k in key if k.startswith("OUTCOME_A")] + ["OUTCOME_B", "OUTCOME_B_no_somalia"]):
            i = key[o][0]
            for nul, st, sg in (("session", M["strata"], None), ("trend", wk + 2 * rec + 4 * seg, seg)):
                for dr in ("forward", "reversed"):
                    h, e, x, p, pm, z, p5, mp = run(X[i], C[i], X[use], C[use], st, 20250120, dr == "reversed", 50 if o.startswith("OUTCOME_B") else 1, sg, minp=10_000)
                    for a in range(len(ids)):
                        for k, (lo, hi) in enumerate(LAGS):
                            if e[a, k]: w.writerow([o, nul, dr, ids[a], f"{lo}-{hi}", int(h[a, k]), int(e[a, k]), round(float(x[a, k]), 3), round(float(h[a, k] / e[a, k]), 4), round(float(x[a, k] / e[a, k]), 4), round(float(h[a, k] / x[a, k]), 3) if x[a, k] else "", f"{p[a, k]:.3g}", f"{pm[a, k]:.3g}", f"{p5[a, k]:.3g}", round(float(z[a, k]), 2), f"{mp[a, k]:.3g}"])
            print(o, "done", flush=True)
