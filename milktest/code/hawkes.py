"""Discrete-time multivariate Hawkes (daily counts capped at 1 per family) with an L1 penalty, against Poisson with a time-varying baseline.
rate_j(t) = mu_j * baseline_j(t) + sum_k a_kj * decayed_history_k(t-1), a>=0, half-lives 1, 3 and 10 days. Baseline = weekday x recess rate, steady plus moving with the trailing 56-day level (no look-ahead).
Penalty chosen on the last quarter of the training days; everything scored on the final 40% of days."""
import csv, pathlib, numpy as np
R = pathlib.Path(__file__).resolve().parents[1]
def hist(Y, hl):
    g = .5 ** (1 / hl); H = np.zeros_like(Y); s = np.zeros(Y.shape[0])
    for t in range(Y.shape[1]): H[:, t] = s; s = g * (s + Y[:, t] * (1 - g) / g)
    return H
def base(y, c, st, tr):
    n = len(y); q = np.zeros(14); p = max(y[tr].mean(), .5 / max(tr.sum(), 1))
    for s in range(14): m = tr & (st == s) & (c > 0); q[s] = (y[m].sum() + 5 * p) / (m.sum() + 5)
    lvl = np.array([(y[max(0, t - 56):t].sum() + 7 * p) / (q[st[max(0, t - 56):t]].sum() + 7 * p) if t else 1 for t in range(n)]); return np.maximum(np.column_stack([q[st], q[st] * lvl]), 1e-4)  # steady part and moving part, both unpenalized
def fit(y, Z, lam, it=400):  # EM for nonnegative additive Poisson rate; the L1 term sits in the denominator; columns 0-1 (baseline) are unpenalized
    a = np.full(Z.shape[1], .02); a[:2] = .4; den = Z.sum(0) + lam; den[:2] -= lam
    for _ in range(it): a = a * (Z.T @ (y / np.maximum(Z @ a, 1e-9))) / np.maximum(den, 1e-9)
    a[2:][a[2:] < 1e-4] = 0; return a
ll = lambda y, m: y * np.log(np.maximum(m, 1e-9)) - m
def one(y, c, st, H, cut):
    n = len(y); t = np.arange(n); ok = (c > 0) & (t >= 28); tr, te = ok & (t < cut), ok & (t >= cut); v = tr & (t >= .75 * cut); t0 = tr & ~v; best = (-1e9, None)
    b0 = base(y, c, st, t0); Z0 = np.column_stack([b0, H])
    for lam in (1, 3, 10, 30, 100, 300, 1e6):
        s = ll(y[v], Z0[v] @ fit(y[t0], Z0[t0], lam)).sum()
        if s > best[0]: best = (s, lam)
    Z = np.column_stack([base(y, c, st, tr), H]); a = fit(y[tr], Z[tr], best[1]); m0 = Z[:, :2] @ fit(y[tr], Z[tr][:, :2], 0); return a, best[1], ll(y[te], Z[te] @ a) - ll(y[te], m0[te]), int(y[tr].sum()), int(y[te].sum())
def main():
    M = np.load(R / "results/matrix.npz"); X, C = M["X"].astype(float), M["C"]; K = list(csv.DictReader(open(R / "results/series_key.csv"))); n = X.shape[1]; nm = {k["name"]: i for i, k in enumerate(K)}; st = M["strata"]; cut = int(.6 * n)
    fam = sorted({k["family"] for k in K} - {"military", "ctl_random"}); names, Y, CC = [], [], []
    for f in fam: i = [j for j, k in enumerate(K) if k["family"] == f]; names.append(f); Y.append(X[i].max(0)); CC.append(C[i].min(0))
    for s in ("epstein:document_release", "OUTCOME_A_primary", "OUTCOME_A_quiet30", "OUTCOME_B", "OUTCOME_B_no_somalia"): names.append(s); Y.append(X[nm[s]]); CC.append(C[nm[s]])
    Y, CC = np.array(Y), np.array(CC); src = [i for i, s in enumerate(names) if not s.startswith("OUTCOME_A") and s != "OUTCOME_B_no_somalia"]; HL = (1, 3, 10); H = np.concatenate([hist(Y[src], h) for h in HL]).T; rows, rng = [], np.random.default_rng(1); gains = []
    for j, s in enumerate(names):
        if Y[j].sum() < 5 or Y[j][:int(.45 * n)].sum() < 1: continue
        a, lam, d, ntr, nte = one(Y[j], CC[j], st, H, cut); wk = np.add.reduceat(d, np.arange(0, len(d), 14)); bs = rng.choice(wk, (4000, len(wk))).sum(1); lo, hi = np.quantile(bs, [.025, .975]); gains.append((s, lam, ntr, nte, d.sum(), lo, hi))
        w = a[2:].reshape(len(HL), len(src)).sum(0)
        for k in np.argsort(-w):
            if w[k] > .01: rows.append([names[src[k]], s, round(w[k], 4), lam])
    with open(R / "results/hawkes_links.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("source target weight penalty".split()); w.writerows(rows)
    with open(R / "results/hawkes_fit.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("target penalty train_events test_events test_loglik_gain lo95 hi95".split()); w.writerows([[g[0], g[1], g[2], g[3], *(round(float(x), 2) for x in g[4:])] for g in gains])
    better, worse = [g for g in gains if g[5] > 0], [g for g in gains if g[6] < 0]; print(f"{len(gains)} targets: Hawkes clearly better on held-out days {len(better)}, clearly worse {len(worse)}")
    for g in sorted(better, key=lambda g: -g[4]): print("  better", g[0], round(g[4], 1), [round(g[5], 1), round(g[6], 1)], "| top sources", [(r[0], r[2]) for r in rows if r[1] == g[0]][:4])
    for g in gains:
        if g[0].startswith("OUTCOME") or g[0].startswith("epstein"): print("  ", g[0], "gain", round(g[4], 2), [round(g[5], 2), round(g[6], 2)], [(r[0], r[2]) for r in rows if r[1] == g[0]][:6])
if __name__ == "__main__": main()
