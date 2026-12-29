"""All ordered pairs, all lags, against simulated calendars. The precursor series is resimulated; the outcome series stays fixed."""
import numpy as np
from numba import njit, prange
LAGS = [(0, 1), (1, 3), (1, 7), (1, 14), (1, 30), (1, 60), (1, 90)]

@njit(parallel=True, cache=True)
def sim_calendars(days, strata, nsim, seed):
    """Shuffle gaps, wrap at a random offset, then snap each event to the nearest free day in its drawn stratum.
    Keeps count, spacing (approximately) and the weekday x session margins (exactly)."""
    n, m = len(strata), len(days)
    out = np.zeros((nsim, n), np.uint8)
    gaps = np.empty(m, np.int64)
    for i in range(m - 1): gaps[i] = days[i + 1] - days[i]
    if m: gaps[m - 1] = n - (days[m - 1] - days[0])
    for s in prange(nsim):
        np.random.seed((seed * 1000003 + s) % 2147483647)
        g = np.random.permutation(gaps); w = np.random.permutation(strata[days]); t = np.random.randint(0, n)
        for i in range(m):
            for r in range(n):
                a, b = t - r, t + r
                if np.random.random() < 0.5: a, b = b, a
                if 0 <= a < n and strata[a] == w[i] and not out[s, a]: out[s, a] = 1; break
                if 0 <= b < n and strata[b] == w[i] and not out[s, b]: out[s, b] = 1; break
            t = (t + g[i]) % n
    return out

@njit(parallel=True, cache=True)
def covered(cal, lo, hi):
    """cov[s, d] = 1 if any event falls in [d-hi, d-lo]."""
    S, n = cal.shape; out = np.zeros((S, n), np.float32)
    for s in prange(S):
        last = -10**9
        for d in range(n):
            if d - lo >= 0 and cal[s, d - lo]: last = d - lo
            if last >= d - hi: out[s, d] = 1.0
    return out

def scan(X, strata, nsim=100_000, seed=20250120, batch=10_000, precursors=None):
    """X: types x days (0/1). Returns arrays [precursor, outcome, lag] of hits, eligible events, expected hits, upper and lower p."""
    X = np.asarray(X, np.uint8); A, n = X.shape; L = len(LAGS); pre = range(A) if precursors is None else precursors
    hits, elig, exp, up, lowp = (np.zeros((len(pre), A, L)) for _ in range(5))
    Y = []
    for lo, hi in LAGS:
        y = X.astype(np.float32).copy(); y[:, :hi] = 0; Y.append(y)
    for i, a in enumerate(pre):
        days = np.flatnonzero(X[a])
        for k, (lo, hi) in enumerate(LAGS): hits[i, :, k] = Y[k] @ covered(X[a:a + 1], lo, hi)[0]; elig[i, :, k] = Y[k].sum(1)
        done = 0
        while done < nsim:
            b = min(batch, nsim - done); C = sim_calendars(days, strata, b, seed + 7919 * a + done)
            for k, (lo, hi) in enumerate(LAGS):
                H = covered(C, lo, hi) @ Y[k].T
                exp[i, :, k] += H.sum(0); up[i, :, k] += (H >= hits[i, :, k] - .5).sum(0); lowp[i, :, k] += (H <= hits[i, :, k] + .5).sum(0)
            done += b
    return dict(hits=hits, eligible=elig, expected=exp / nsim, p_upper=(1 + up) / (1 + nsim), p_lower=(1 + lowp) / (1 + nsim))

@njit(parallel=True, cache=True)
def _segs(days, strata, seg, nsim, seed, block, acc):
    """Like sim_calendars, but (a) each time segment is simulated on its own and wraps inside itself, so long-term trend is kept without
    piling events on segment edges, and (b) runs of `block` consecutive gaps move together, so campaigns stay campaigns.
    `strata` must be nested in `seg`; days with strata -1 are never used."""
    n = len(strata); out = np.zeros((nsim, n), np.uint8); nseg = seg.max() + 1
    lo, hi = np.zeros(nseg, np.int64) + n, np.zeros(nseg, np.int64)
    for i in range(n): lo[seg[i]] = min(lo[seg[i]], i); hi[seg[i]] = max(hi[seg[i]], i + 1)
    for s in prange(nsim):
        np.random.seed((seed * 1000003 + s) % 2147483647)
        for q in range(nseg):
            d = days[(days >= lo[q]) & (days < hi[q])]; m = len(d); T = hi[q] - lo[q]
            if m == 0: continue
            g = np.empty(m, np.int64)
            for i in range(m - 1): g[i] = d[i + 1] - d[i]
            g[m - 1] = T - (d[m - 1] - d[0])
            r0 = np.random.randint(0, m); nb = (m + block - 1) // block; order = np.random.permutation(nb); h = np.empty(m, np.int64); w = np.empty(m, np.int64); c = 0
            for b in order:
                for j in range(b * block, min(m, (b + 1) * block)): h[c] = g[(j + r0) % m]; w[c] = strata[d[(j + r0) % m]]; c += 1
            if block == 1: w = np.random.permutation(w)
            t = np.random.randint(0, T)
            for i in range(m):
                done = False
                for turn in range(50):
                    for r in range(T):
                        a, b2 = t - r, t + r
                        if np.random.random() < .5: a, b2 = b2, a
                        a, b2 = lo[q] + a % T, lo[q] + b2 % T
                        if strata[a] == w[i] and not out[s, a] and (turn == 49 or np.random.random() < acc[a]): out[s, a] = 1; done = True; break
                        if strata[b2] == w[i] and not out[s, b2] and (turn == 49 or np.random.random() < acc[b2]): out[s, b2] = 1; done = True; break
                    if done: break
                t = (t + h[i]) % T
    return out

@njit(parallel=True, cache=True)
def _rate(strata, seg, acc, reps, seed):
    """Chance of each day being drawn by one event whose stratum is fixed and whose target is uniform in the segment."""
    n = len(strata); c = np.zeros(n); ns = strata.max() + 1; nq = seg.max() + 1
    for q in range(nq):
        ix = np.flatnonzero(seg == q); lo, T = ix[0], len(ix)
        for w in prange(ns):
            if not (strata[ix] == w).any(): continue
            np.random.seed(seed + 1000 * q + w)
            for _ in range(reps):
                t = np.random.randint(0, T); done = False
                while not done:
                    for r in range(T):
                        a, b = t - r, t + r
                        if np.random.random() < .5: a, b = b, a
                        a, b = lo + a % T, lo + b % T
                        if strata[a] == w and np.random.random() < acc[a]: c[a] += 1; done = True; break
                        if strata[b] == w and np.random.random() < acc[b]: c[b] += 1; done = True; break
    return c
_ACC = {}
def even_weights(strata, seg):
    """Acceptance weights that make every day of a stratum (within a segment) equally likely. Without them, moving to the nearest
    free day over-draws days at the edge of a recess (0.2x to 3.9x the even rate, found by the independent review)."""
    k = (strata.tobytes(), seg.tobytes())
    if k not in _ACC:
        acc = np.ones(len(strata)); g = np.where(strata >= 0, strata + (strata.max() + 1) * seg, -1)
        for it in range(40):
            c = _rate(strata, seg, acc, 20000, 11 + it) + 20
            for u in np.unique(g[g >= 0]): i = g == u; acc[i] *= (c[i].mean() / c[i]) ** .6; acc[i] = np.maximum(acc[i] / acc[i].max(), .01)
        _ACC[k] = acc
    return _ACC[k]
def sim_segments(days, strata, seg, nsim, seed, block, even=True):
    """See _segs. Even day weights are used only with block=1: for dense campaigns they scattered strike days and failed the control check. even=False gives the original nearest-day version (kept for comparison)."""
    strata, seg = np.asarray(strata, np.int64), np.asarray(seg, np.int64); return _segs(np.asarray(days, np.int64), strata, seg, nsim, seed, block, even_weights(strata, seg) if even and block == 1 else np.ones(len(strata)))
