"""Ordered sequences before new military actions: does 'a, then b (then c), all within the prior 14 days' precede onsets more than chance?
Pairs: every ordered pair of series with 5+ days. Triples: every ordered triple of families. Onsets within 14 days of each other share the same look-back window, so the default uses one onset per 14-day cluster. Outcome calendar simulated (session null), maxT over all sequences."""
import csv, sys, pathlib, itertools, numpy as np
from numba import njit
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import sim_segments
R = pathlib.Path(__file__).resolve().parents[1]; W = 14; NS = 5000
@njit(cache=True)
def feats(Xs, bad, seqs):
    n = Xs.shape[1]; m, k = seqs.shape; L = np.full((Xs.shape[0], n + 1), -9999, np.int32)  # L[s, d] = last event strictly before day d
    for s in range(Xs.shape[0]):
        for d in range(n): L[s, d + 1] = d if Xs[s, d] else L[s, d]
    F = np.zeros((n, m), np.float32); G = np.zeros((n, m), np.float32)
    for q in range(m):
        for d in range(W, n):
            t = d; b = False
            for j in range(k - 1, -1, -1):
                b |= bad[seqs[q, j], d]; t = L[seqs[q, j], t] if t >= 0 else -9999
            if not b: G[d, q] = 1; F[d, q] = t >= d - W
    return F, G
def test(y, Xs, bad, seqs, strata, sims):
    N = len(seqs); mx = np.full(NS, -9.); res = []
    for s in range(0, N, 8000):
        F, G = feats(Xs, bad, seqs[s:s + 8000]); h, e = y @ F, y @ G; H, g = sims @ F, sims @ G; pb = H.sum(0) / np.maximum(g.sum(0), 1); H -= g * pb; sd = np.sqrt((H**2).mean(0)); ok = (sd > 1e-6) & (e > 0) & (F.sum(0) >= 10); sd[~ok] = 1; H /= sd; z = np.where(ok, (h - e * pb) / sd, 0); H[:, ~ok] = -9
        mx = np.maximum(mx, H.max(1)); res.append(np.column_stack([h, e, pb, z, np.where(ok, (1 + (H >= z - 1e-5).sum(0)) / (NS + 1), 1), ok]))
    r = np.vstack(res); pm = (1 + (mx[None] >= r[:, 3:4] - 1e-5).sum(1)) / (NS + 1) if N < 2e4 else (1 + NS - np.searchsorted(np.sort(mx), r[:, 3] - 1e-5)) / (NS + 1); return r, np.where(r[:, 5] > 0, pm, 1)
if __name__ == "__main__":
    M = np.load(R / "results/matrix.npz"); X, C = M["X"], M["C"]; K = list(csv.DictReader(open(R / "results/series_key.csv"))); n = X.shape[1]; nm = {k["name"]: i for i, k in enumerate(K)}
    isc = np.array([k["is_control"] == "1" for k in K]); OUT = sys.argv[1] if len(sys.argv) > 1 else "OUTCOME_A_clustered"; print("outcome", OUT); y = X[nm[OUT]].astype(np.float32); sims = sim_segments(np.flatnonzero(y), M["strata"].astype(np.int64), np.zeros(n, np.int64), NS, 99, 1).astype(np.float32)
    B = np.zeros_like(C, bool); miss = np.cumsum(np.pad(1 - C.astype(int), ((0, 0), (1, 0))), 1)
    for d in range(n): B[:, d] = miss[:, d] - miss[:, max(0, d - W)] > 0
    rate = X.mean(1); use = np.array([i for i, k in enumerate(K) if k["family"] != "military" and X[i].sum() >= 5 and rate[i] < .3 and k["family"] != "ctl_random"] + [i for i, k in enumerate(K) if k["family"] == "ctl_random" and X[i].sum() >= 5 and rate[i] < .3][:100])
    fam = [f for f in dict.fromkeys(k["family"] for k in K) if f not in ("military", "ctl_random")]; FX = np.stack([X[[i for i, k in enumerate(K) if k["family"] == f]].max(0) for f in fam]); FB = np.stack([B[[i for i, k in enumerate(K) if k["family"] == f]].any(0) for f in fam]); keep = np.flatnonzero((FX.mean(1) < .5) & (FX.sum(1) >= 5))
    out = open(R / ("results/patterns.csv" if OUT.endswith("clustered") else "results/patterns_unclustered.csv"), "w", newline=""); w = csv.writer(out); w.writerow("kind sequence n_control_parts hits eligible expected_rate z p_raw p_maxT".split())
    for kind, seqs, XX, BB, names, ctl in (("pair", np.array(list(itertools.permutations(use, 2))), X, B, [k["name"] for k in K], isc), ("triple", np.array(list(itertools.permutations(keep, 3))), FX, FB, fam, np.array([f.startswith(("ctl_", "control_")) for f in fam]))):
        r, pm = test(y, XX, BB, seqs, None, sims); o = np.argsort(r[:, 4] - r[:, 3] * 1e-6); nc = ctl[seqs].sum(1)
        ok = r[:, 5] > 0; print(kind, "sequences", len(seqs), "tested", int(ok.sum()), "| raw p<=.05:", round((r[ok, 4] <= .05).mean(), 4), "| all-control sequences:", round((r[ok & (nc == seqs.shape[1]), 4] <= .05).mean(), 4), "| maxT<=.05:", int((pm <= .05).sum()), "min maxT", pm.min())
        for i in o[:12]: print("  ", " > ".join(names[j] for j in seqs[i]), f"{int(r[i,0])}/{int(r[i,1])} vs {r[i,2]:.0%} p {r[i,4]:.4f} maxT {pm[i]:.3f}")
        for i in o:
            if r[i, 5] and (r[i, 4] <= .05 or kind == "triple" and r[i, 0] >= 6): w.writerow([kind, " > ".join(names[j] for j in seqs[i]), nc[i], int(r[i, 0]), int(r[i, 1]), round(r[i, 2], 4), round(r[i, 3], 2), f"{r[i,4]:.4g}", f"{pm[i]:.4g}"])
