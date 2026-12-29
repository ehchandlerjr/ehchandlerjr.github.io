"""For every series and lag: does it add anything beyond buildup, failed talks, attacks on U.S. forces, recess, weekend, trend and days since the last strike?
Firth penalized likelihood-ratio p for outcome A_primary. Opaque ids only."""
import csv, sys, io, contextlib, numpy as np
from multiprocessing import get_context
with contextlib.redirect_stdout(io.StringIO()): import hazard as h
from scan import LAGS, covered
from scipy.stats import chi2
y = h.X[h.nm["OUTCOME_A_primary"]]; Z0 = np.column_stack(list(h.base.values())); ids = h.M["ids"]; use = [i for i, k in enumerate(h.K) if k["family"] != "military" and h.X[i].sum() >= 2]
def job(i):
    out = []; f = h.X[i][None].astype(np.uint8); b = (1 - h.C[i])[None].astype(np.uint8)
    for lo, hi in LAGS:
        ok = (np.arange(h.n) >= 14) & (np.arange(h.n) >= hi) & (covered(b, lo, hi)[0] == 0); v = covered(f, lo, hi)[0]
        if y[ok].sum() < 5 or v[ok].min() == v[ok].max(): continue
        l0 = h.firth(Z0[ok], y[ok])[1]; c, l1, se = h.firth(np.column_stack([Z0, v])[ok], y[ok]); Z = np.column_stack([Z0, v])[ok]
        # penalized likelihood ratio with the added coefficient fixed at zero inside the full penalty
        p, e = prof(Z, y[ok]); out.append([ids[i], f"{lo}-{hi}", int(y[ok].sum()), round(float(np.exp(c[-1])), 3), round(float(np.exp(c[-1] - 1.96 * se[-1])), 3), round(float(np.exp(c[-1] + 1.96 * se[-1])), 3), f"{chi2.sf(max(0, 2 * (l1 - p)), 1):.4g}"])
    return out
def prof(Z, y):
    k = Z.shape[1]; b = np.zeros(k); b[0] = np.log((y.sum() + .5) / (len(y) - y.sum() + .5)); cur = -np.inf
    def PL(b): e = np.clip(Z @ b, -30, 30); p = 1 / (1 + np.exp(-e)); I = (Z * (p * (1 - p))[:, None]).T @ Z; return (y * e - np.log1p(np.exp(e))).sum() + .5 * np.linalg.slogdet(I)[1], p, I
    cur, p, I = PL(b)
    for _ in range(200):
        w = p * (1 - p); H = w * np.einsum("ij,jk,ik->i", Z, np.linalg.pinv(I), Z); g = (Z.T @ (y - p + H * (.5 - p)))[:-1]; st = np.append(np.linalg.pinv(I[:-1, :-1]) @ g, 0); s = 1.
        while s > 1e-4:
            new, p2, I2 = PL(b + s * st)
            if new >= cur - 1e-10: break
            s /= 2
        b, d = b + s * st, new - cur; cur, p, I = new, p2, I2
        if abs(d) < 1e-9: break
    return cur, b
if __name__ == "__main__":
    with get_context("spawn").Pool(2) as P: rows = [r for q in P.imap(job, use, 8) for r in q]
    with open(h.R / "results/added_value.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("id lag onsets OR OR_lo OR_hi p_added".split()); w.writerows(rows)
    q = [float(r[-1]) for r in rows]; print(len(rows), "fits; share p<=.05", round(np.mean(np.array(q) <= .05), 3)); C = {k["id"]: k for k in h.K}; r = [float(r[-1]) <= .05 for r in rows if C[r[0]]["family"] == "ctl_random"]; print("random controls", round(np.mean(r), 3))
