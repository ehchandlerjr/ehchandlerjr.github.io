"""Turn the all-pairs arrays into tables: adjusted p-values (Benjamini-Yekutieli over the full search), intervals, trigger rates.
p used for BY: simulated p where it is above 20/NSIM; below that, a beta-binomial tail matched to the simulated mean and variance (the larger of the two is kept).
Every link must also pass a second test with the precursor fixed and the outcome redrawn (p2)."""
import pathlib, numpy as np, pandas as pd, csv
from scipy.stats import betabinom, binom, beta
R = pathlib.Path(__file__).resolve().parents[1]; LG = ["0-1", "1-3", "1-7", "1-14", "1-30", "1-60", "1-90"]; HI = [1, 3, 7, 14, 30, 60, 90]; LO = [0, 1, 1, 1, 1, 1, 1]
def tail(h, n, m, sd):
    """P(H >= h) for a count out of n with mean m and standard deviation sd. Beta-binomial if overdispersed, else binomial."""
    p = np.clip(m / np.maximum(n, 1), 1e-9, 1 - 1e-9); v0 = n * p * (1 - p); rho = np.clip((sd ** 2 / np.maximum(v0, 1e-12) - 1) / np.maximum(n - 1, 1), 0, .999); s = np.where(rho > 1e-6, 1 / np.maximum(rho, 1e-6) - 1, 1e6); return np.where(rho > 1e-6, betabinom.sf(h - 1, n, p * s, (1 - p) * s), binom.sf(h - 1, n, p))
def outcome_side(X, C, st):
    """Second null: precursor fixed, outcome days redrawn within calendar strata. Exact mean and variance (stratified hypergeometric).
    Needed because evenly spaced precursors (full moon, monthly CPI) cover more days than any shuffled calendar does."""
    from scan import covered
    A, n = X.shape; mean, var = np.zeros((A, A, 7)), np.zeros((A, A, 7)); U = {}; [U.setdefault(c.tobytes(), []).append(i) for i, c in enumerate(C)]
    for j, (lo, hi) in enumerate(zip(LO, HI)):
        W = covered(X, lo, hi).astype(float)
        for g in U.values():
            ok = 1 - covered((1 - C[g[:1]]).astype(np.uint8), lo, hi)[0].astype(float); ok[:hi] = 0
            for s in np.unique(st):
                d = (st == s) & (ok > 0); Ns = d.sum()
                if Ns < 2: 
                    if Ns: mean[np.ix_(g, range(A), [j])] += (W[g][:, d] @ X[:, d].T.astype(float))[:, :, None]
                    continue
                c = W[g][:, d].mean(1)[:, None]; y = X[:, d].sum(1)[None].astype(float); mean[g, :, j] += c * y; var[g, :, j] += y * c * (1 - c) * (Ns - y) / (Ns - 1)
    return mean, np.sqrt(var)
def by(p):
    m = len(p); o = np.argsort(p); q = p[o] * m * (np.log(m) + .5772) / np.arange(1, m + 1); r = np.empty(m); r[o] = np.minimum(np.minimum.accumulate(q[::-1])[::-1], 1); return r
def main(NS=20000):
    K = pd.read_csv(R / "results/series_key.csv"); Z = np.load(R / "results/matrix.npz"); X, C = Z["X"], Z["C"]; A, n = X.shape; strata = {"session": Z["strata"].astype(int), "trend": Z["trend"].astype(int)}; S = {k: dict(np.load(R / f"results/pairs_{k}.npz")) for k in ("session", "trend")}; T = {}
    ident = {}; dup = np.array([ident.setdefault(x.tobytes(), i) for i, x in enumerate(X)])
    for k, G in S.items():
        ok = (G["elig"] > 0) & (G["sd"] > 1e-9); ok[np.arange(A), np.arange(A)] &= False; pt = np.ones(ok.shape); h, e, m, sd = (G[q][ok].astype(float) for q in ("hits", "elig", "exp", "sd")); pt[ok] = tail(h, e, m, sd); sim = G["p_up"].astype(float); T[k] = np.where(ok, np.where(sim > 20 / NS, sim, np.maximum(np.minimum(pt, 20 / NS), 1e-300)), 1); z = np.zeros(ok.shape); z[ok] = (h - m) / sd; S[k]["z"] = z; S[k]["ok"] = ok
        c = ok & (sim > 2e-3) & (sim < 2e-2); r = np.log10(pt[c] / sim[c]); print(k, "check of the approximate tail against simulation, p between .002 and .02: median ratio", round(10 ** np.median(r), 2), "5-95%", [round(10 ** x, 2) for x in np.quantile(r, [.05, .95])])
        m2, sd2 = outcome_side(X, C, strata[k]); p2 = np.ones(ok.shape); p2[ok] = tail(h, e, m2[ok], np.maximum(sd2[ok], 0)); S[k]["p2"] = p2; S[k]["exp2"] = m2; T[k] = np.maximum(T[k], p2)
    ok = S["session"]["ok"]; idx = np.argwhere(ok); B = {k: np.ones(ok.shape) for k in S}
    for k in S: B[k][ok] = by(T[k][ok])
    fam = K.family.values; ctl = K.is_control.values; nd = X.sum(1); a, b, j = idx.T; same = (fam[a] == fam[b]) | (dup[a] == dup[b]); two = np.maximum(T["session"], T["trend"])
    print(f"TOTAL ordered pair-by-lag tests: {ok.sum():,} per null, {2 * ok.sum():,} in all"); g = ctl[a] + ctl[b]; rnd = (fam[a] == "ctl_random") | (fam[b] == "ctl_random")
    sg = (B["session"] <= .05) & (B["trend"] <= .05); s = sg[ok]; print("survive BY 5% under both nulls:", int(s.sum()), "| within family or duplicate:", int((s & same).sum()), "| across families:", int((s & ~same).sum()), "| involving a random series:", int((s & rnd).sum()), "of", int(rnd.sum()), "| involving any control, across families:", int((s & ~same & (g > 0)).sum()))
    for nm, w in (("random vs anything", rnd), ("real vs real, across families", (g == 0) & ~same)): print(f"  outcome-side p<=.05, {nm}: session {np.mean(S['session']['p2'][ok][w] <= .05):.1%}, trend {np.mean(S['trend']['p2'][ok][w] <= .05):.1%}; precursor-side: session {np.mean(S['session']['p_up'][ok][w] <= .05):.1%}, trend {np.mean(S['trend']['p_up'][ok][w] <= .05):.1%}")
    def frame(sel):
        a, b, j = idx[sel].T; G, H = S["session"], S["trend"]; h, e, m = (G[q][a, b, j] for q in ("hits", "elig", "exp")); lo, hi = beta.ppf(.025, np.maximum(h, 1e-9), e - h + 1), beta.ppf(.975, h + 1, np.maximum(e - h, 1e-9)); L = np.maximum(m, 1e-9)
        return pd.DataFrame(dict(precursor=K.name.values[a], outcome=K.name.values[b], lag=np.array(LG)[j], hits=h.astype(int), outcome_events=e.astype(int), expected=m.round(2), precursor_rate=(h / e).round(4), lift=(h / L).round(3), rate_lo95=lo.round(4), rate_hi95=hi.round(4), p_session=G["p_up"][a, b, j], p_trend=H["p_up"][a, b, j], p_fewer=G["p_low"][a, b, j], expected_fixed_precursor=G["exp2"][a, b, j].round(2), p2_session=G["p2"][a, b, j], p2_trend=H["p2"][a, b, j], p_BY_session=B["session"][a, b, j], p_BY_trend=B["trend"][a, b, j], z=G["z"][a, b, j].round(2), null_both=two[a, b, j], sparse=((nd[a] < 5) | (nd[b] < 5)).astype(int), same_family=((fam[a] == fam[b]) | (dup[a] == dup[b])).astype(int), controls=ctl[a] + ctl[b]))
    flat = two[ok]; full = R / "results/all_pairs"; full.mkdir(exist_ok=True); [f.unlink() for f in full.glob("*.parquet")]
    for i, s0 in enumerate(range(0, A, 90)): w = (idx[:, 0] >= s0) & (idx[:, 0] < s0 + 90); frame(np.flatnonzero(w)).astype({c: "float32" for c in "expected precursor_rate lift rate_lo95 rate_hi95 p_session p_trend p_fewer expected_fixed_precursor p2_session p2_trend p_BY_session p_BY_trend z null_both".split()}).to_parquet(full / f"part_{i:02d}.parquet", compression="zstd", index=False)
    top = frame(np.flatnonzero(flat <= .01)).sort_values("null_both"); trig = []
    from scan import covered
    cov = {k: covered(X[:, ::-1].copy(), l, h)[:, ::-1] for k, l, h in zip(LG, LO, HI)}; ix = dict(zip(K.name, range(A))); top["trigger_rate"] = [float((cov[l][ix[o]] * X[ix[p]]).sum() / nd[ix[p]]) for p, o, l in zip(top.precursor, top.outcome, top.lag)]; top.to_csv(R / "results/pairs_top.csv.gz", index=False, float_format="%.4g"); print("rows in top table (p<=.01 under both nulls):", len(top))
    q = top[(top.same_family == 0) & (top["sparse"] == 0)]; print(q[["precursor", "outcome", "lag", "hits", "outcome_events", "expected", "lift", "p_BY_session", "p_BY_trend"]].head(40).to_string())
if __name__ == "__main__": import sys; sys.path.insert(0, str(R / "code")); main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
