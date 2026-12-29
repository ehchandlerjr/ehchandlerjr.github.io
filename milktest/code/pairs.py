"""All ordered pairs of series, all lags, two nulls. Precursor is resimulated, outcome fixed, missing days masked per precursor.
Usage: pairs.py NSIM [first last]. Writes results/pairs_{null}.npz with one [precursor, outcome, lag] array per quantity."""
import sys, pathlib, numpy as np, time
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import sim_segments, covered, LAGS
R = pathlib.Path(__file__).resolve().parents[1]; M = np.load(R / "results/matrix.npz"); X, C = M["X"], M["C"]; A, n = X.shape; L = len(LAGS); BATCH = 5000
seg4 = np.arange(n, dtype=np.int64) * 4 // n; wk = (M["strata"] % 7 >= 5).astype(np.int64); rec = M["strata"] // 7
NULLS = {"session": (M["strata"].astype(np.int64), np.zeros(n, np.int64)), "trend": (wk + 2 * rec + 4 * seg4, seg4)}
block = lambda m: 1 if m < 60 else 50 if m > 200 else 10
def one(a, null, NS, seed=20250120):
    st, sg = NULLS[null]; s = np.where(C[a] > 0, st, -1).astype(np.int64); days = np.flatnonzero(X[a]); Y = []; out = {k: np.zeros((A, L)) for k in ("hits", "elig", "s1", "s2", "up", "low")}
    for k, (lo, hi) in enumerate(LAGS):
        ok = 1 - covered((1 - C[a:a + 1]).astype(np.uint8), lo, hi)[0]; ok[:hi] = 0; y = (X * ok).astype(np.float32); Y.append(y); out["hits"][:, k] = y @ covered(X[a:a + 1], lo, hi)[0]; out["elig"][:, k] = y.sum(1)
    for b in range(0, NS, BATCH):
        S = sim_segments(days, s, sg, min(BATCH, NS - b), seed + 7919 * a + b, block(len(days)))
        for k, (lo, hi) in enumerate(LAGS):
            H = covered(S, lo, hi) @ Y[k].T; h = out["hits"][:, k]; out["s1"][:, k] += H.sum(0); out["s2"][:, k] += (H.astype(np.float64) ** 2).sum(0); out["up"][:, k] += (H >= h - .5).sum(0); out["low"][:, k] += (H <= h + .5).sum(0)
    m = out["s1"] / NS; return dict(hits=out["hits"], elig=out["elig"], exp=m, sd=np.sqrt(np.maximum(out["s2"] / NS - m ** 2, 0)), p_up=(1 + out["up"]) / (NS + 1), p_low=(1 + out["low"]) / (NS + 1))
if __name__ == "__main__":
    NS = int(sys.argv[1]); r = range(*map(int, sys.argv[2:4])) if len(sys.argv) > 3 else range(A); t = time.time()
    for null in NULLS:
        G = {k: np.zeros((len(r), A, L), np.float32) for k in ("hits", "elig", "exp", "sd", "p_up", "p_low")}
        for i, a in enumerate(r):
            for k, v in one(a, null, NS).items(): G[k][i] = v
            if i % 50 == 0: print(null, i, round(time.time() - t), "s", flush=True)
        if len(sys.argv) <= 3: np.savez_compressed(R / f"results/pairs_{null}.npz", **G)
    if len(sys.argv) > 3: print("sec per precursor per null", (time.time() - t) / len(r) / 2)
    print("DONE", flush=True)
