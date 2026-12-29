"""Runs the PROJECT code (outcome_scan.run) on a copy of the matrix with a planted effect, then with it removed. Planted series are new rows, real rows untouched."""
import sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1])); import outcome_scan as o
from indep_eca import X, C, ST, name, fam, n, draw_perm
o.NS = 10000; rng = np.random.default_rng(77); y0 = X[name.index("OUTCOME_A_primary")]; days = np.flatnonzero(y0); use = np.array([i for i in range(len(name)) if fam[i] != "military"]); F, FC = X[use], C[use]
elig = days[days >= 14]
def series(k, lagmax, total=26):
    """k of the 11 eligible onsets get an event 1..lagmax days before; the rest of `total` days are random."""
    s = np.zeros(n, bool)
    for d in rng.choice(elig, k, replace=False): s[d - rng.integers(1, lagmax + 1)] = 1
    free = np.flatnonzero(~s); s[rng.choice(free, total - s.sum(), replace=False)] = 1; return s
def go(P, y=y0, rev=False):
    return o.run(y.astype(np.uint8), np.ones(n, np.uint8), np.vstack([P, F]).astype(np.uint8), np.vstack([np.ones_like(P), FC]).astype(np.uint8), ST, 3, rev)
if __name__ == "__main__":
    for lm, col in ((3, 1), (7, 2), (14, 3)):
        for k in (0, 3, 5, 7, 9, 11):
            P = np.stack([series(k, lm) for _ in range(40)]); h, e, x, p, pm, z, p5 = go(P); rp = go(P, rev=True)[3] if lm == 14 else None
            print(f"planted within 1-{lm:2}d, {k:2} of 11 onsets, 40 copies | mean hits {h[:40, col].mean():.1f} lift {(h[:40, col] / x[:40, col]).mean():.1f} | raw p<=.05 {np.mean(p[:40, col] <= .05):.0%} | maxT(n5+)<=.05 at own lag {np.mean(p5[:40, col] <= .05):.0%}, any lag {np.mean(np.nanmin(p5[:40], 1) <= .05):.0%}" + (f" | reversed raw p<=.05 {np.mean(rp[:40, 3] <= .05):.0%}" if rp is not None else ""), flush=True)
    # effect carried by a REAL frequent series: move onsets to follow it, then restore
    j = next(i for i in range(len(name)) if name[i].startswith("random_") and 20 <= X[i].sum() <= 30); ev = np.flatnonzero(X[j]); y = np.zeros(n, bool); y[np.minimum(rng.choice(ev[ev > 14], min(10, len(ev)), replace=False) + rng.integers(1, 4, min(10, len(ev))), n - 1)] = 1; a = list(use).index(j)
    r1 = o.run(y.astype(np.uint8), np.ones(n, np.uint8), F.astype(np.uint8), FC.astype(np.uint8), ST, 3); r0 = o.run(y0.astype(np.uint8), np.ones(n, np.uint8), F.astype(np.uint8), FC.astype(np.uint8), ST, 3)
    print("onsets moved 1-3 days after ", name[j], ": p", r1[3][a, 1], "maxT", r1[6][a, 1], "| removed: p", r0[3][a, 1], "maxT", r0[6][a, 1])
