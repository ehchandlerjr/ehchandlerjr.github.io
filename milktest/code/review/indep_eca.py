"""Independent recomputation of event coincidence for OUTCOME_A_primary. Written from prereg.md; imports NO project code.
Nulls (outcome calendar redrawn, precursors fixed):
  perm  each onset moves to a uniformly random free day with the same weekday x recess stratum (exact margins, no spacing)
  circ  the whole onset calendar is shifted circularly by 0..n-1 days (exact spacing, weekday/recess not kept); every shift used once
  snap  my own re-implementation of the project's described null (shuffle gaps, random offset, nearest free day in a shuffled stratum list)
Usage: indep_eca.py  -> writes code/review/indep_series.csv and indep_maxT.txt"""
import csv, pathlib, sys
import numpy as np
R = pathlib.Path(__file__).resolve().parents[2]; M = np.load(R / "results/matrix.npz")
X, C, ST = M["X"].astype(bool), M["C"].astype(bool), M["strata"]; n = X.shape[1]
K = list(csv.DictReader(open(R / "results/series_key.csv"))); name = [k["name"] for k in K]; fam = [k["family"] for k in K]
LAGS = [(0, 1), (1, 3), (1, 7), (1, 14), (1, 30), (1, 60), (1, 90)]

def windows(B, lo, hi):
    """W[a,d]: any event of a on days d-hi..d-lo. Prefix sums, deliberately unlike the project's running-last-event loop."""
    P = np.concatenate([np.zeros((len(B), 1), int), B.cumsum(1)], 1); d = np.arange(n)
    return P[:, np.clip(d - lo + 1, 0, n)] - P[:, np.clip(d - hi, 0, n)] > 0

def eligible(Cv, lo, hi):
    E = ~windows(~Cv, lo, hi); E[:, :hi] = False; return E

def draw_perm(days, ns, rng):
    out = np.empty((ns, len(days)), int); c = 0
    for s in np.unique(ST[days]):
        k = int((ST[days] == s).sum()); pool = np.flatnonzero(ST == s)
        out[:, c:c + k] = pool[np.argsort(rng.random((ns, len(pool))), 1)[:, :k]] if k > 1 else pool[rng.integers(0, len(pool), (ns, 1))]
        c += k
    return out

def draw_circ(days): return (days[None] + np.arange(n)[:, None]) % n

def draw_snap(days, ns, rng):
    m = len(days); g = np.diff(np.append(days, days[0] + n)); out = np.empty((ns, m), int); D = np.arange(n)
    for s in range(ns):
        h, w = rng.permutation(g), rng.permutation(ST[days]); t = (rng.integers(n) + np.concatenate([[0], h[:-1].cumsum()])) % n; free = np.ones(n, bool)
        for i in range(m):
            dist = np.abs(D - t[i]); dist = np.minimum(dist, n - dist) + rng.random(n) * .5; dist[~free | (ST != w[i])] = 1e9
            j = dist.argmin(); out[s, i] = j; free[j] = False
    return out

def stats(W, E, sims):
    """Hits and eligible for each sim (sims x series)."""
    WE = (W & E).astype(np.int16).T; Et = E.astype(np.int16).T; H = np.zeros((len(sims), W.shape[0]), np.int16); G = H.copy()
    for j in range(sims.shape[1]): H += WE[sims[:, j]]; G += Et[sims[:, j]]
    return H, G

def pvals(h, e, H, G):
    """Compare excess hits over eligible x pooled rate (needed when eligibility varies)."""
    pb = H.sum(0) / np.maximum(G.sum(0), 1); T = H - G * pb; t = h - e * pb
    return pb, (1 + (T >= t - 1e-6).sum(0)) / (len(H) + 1), T, t

if __name__ == "__main__":
    oi = name.index("OUTCOME_A_primary"); days = np.flatnonzero(X[oi])
    ctl = [i for i in range(len(K)) if fam[i] == "epstein" or (fam[i].startswith(("ctl_", "control_")) and fam[i] != "ctl_random") or name[i] in ("us_buildup", "talks_failed", "attack_on_us_forces")]
    rnd = [name.index(f"random_{j:03d}") for j in range(20)]; sel = np.array(ctl + rnd); print("series checked", len(sel))
    rng = np.random.default_rng(987); PERM = draw_perm(days, 40000, rng); CIRC = draw_circ(days); SNAP = draw_snap(days, 20000, rng)
    proj = {(r["id"], r["lag"]): r for r in csv.DictReader(open(R / "results/outcome_scan.csv")) if r["outcome"] == "OUTCOME_A_primary" and r["null"] == "session" and r["direction"] == "forward"}
    rows = []; miss = []; dif = {q: [] for q in ("perm", "circ", "snap")}
    for lo, hi in LAGS[:4]:
        W, E = windows(X[sel], lo, hi), eligible(C[sel], lo, hi); h, e = (W & E)[:, days].sum(1), E[:, days].sum(1); res = {}
        for q, S in (("perm", PERM), ("circ", CIRC), ("snap", SNAP)): H, G = stats(W, E, S); res[q] = pvals(h, e, H, G)[:2]
        for a, i in enumerate(sel):
            p = proj.get((f"S{i:04d}", f"{lo}-{hi}"))
            if p is None:
                if e[a]: miss.append((name[i], lo, hi, "absent from project file"))
                continue
            if int(p["hits"]) != h[a] or int(p["eligible"]) != e[a]: miss.append((name[i], lo, hi, p["hits"], h[a], p["eligible"], e[a]))
            pp = float(p["p_raw"]); rows.append([name[i], f"{lo}-{hi}", h[a], e[a], p["expected_rate"], *[round(res[q][0][a], 4) for q in res], pp, *[f"{res[q][1][a]:.4g}" for q in res]])
            for q in res:
                r = pp / res[q][1][a]
                if r > 2 or r < .5: dif[q].append((name[i], f"{lo}-{hi}", int(h[a]), int(e[a]), pp, float(res[q][1][a])))
    with open(R / "code/review/indep_series.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("series lag hits eligible exp_project exp_perm exp_circ exp_snap p_project p_perm p_circ p_snap".split()); w.writerows(rows)
    print("series x lag compared", len(rows), "| count mismatches", len(miss), miss[:10])
    for q in dif:
        print(f"{q}: p differs by more than 2x in {len(dif[q])}; of those with either p<.1: {sum(min(d[4], d[5]) < .1 for d in dif[q])}")
        for d in sorted(dif[q], key=lambda d: min(d[4], d[5]))[:25]: print("   ", d)
