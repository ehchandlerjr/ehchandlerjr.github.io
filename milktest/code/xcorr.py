"""Lagged cross-correlations of continuous series, daily (+-30 days) and weekly (+-13 weeks).
Each series: rank-normal scores -> remove weekday, recess, cubic trend and two annual harmonics -> prewhiten with its own AR (7 daily / 2 weekly lags) -> correlate.
Positive lag = the first series leads. p uses r*sqrt(n) ~ N(0,1), which prewhitening justifies; checked on 200 pairs of independent simulated AR series with the same gaps."""
import pathlib, numpy as np, pandas as pd
from itertools import combinations
from scipy import stats
R = pathlib.Path(__file__).resolve().parents[1]
def clean(s, rec, weekly):
    n = len(s); t = np.linspace(-1, 1, n); f = np.arange(n) * 2 * np.pi / (52.18 if weekly else 365.25); cols = [np.ones(n), t, t**2, t**3, np.sin(f), np.cos(f), np.sin(2 * f), np.cos(2 * f), rec]
    if not weekly: cols += [(s.index.dayofweek == d).astype(float) for d in range(1, 7)]
    Z = np.column_stack(cols); ok = s.notna().values; y = np.full(n, np.nan); y[ok] = stats.norm.ppf((stats.rankdata(s[ok]) - .5) / ok.sum()); r = np.full(n, np.nan); r[ok] = y[ok] - Z[ok] @ np.linalg.lstsq(Z[ok], y[ok], rcond=None)[0]
    p = 2 if weekly else 7; r0 = np.nan_to_num(r); L = np.column_stack([np.r_[np.zeros(k), r0[:-k]] for k in range(1, p + 1)]); e = np.full(n, np.nan); e[ok] = r[ok] - L[ok] @ np.linalg.lstsq(L[ok], r[ok], rcond=None)[0]; e[:p] = np.nan; return e
def cc(a, b, k):
    x, y = (a[:len(a) - k], b[k:]) if k >= 0 else (a[-k:], b[:len(b) + k]); m = ~np.isnan(x) & ~np.isnan(y); n = m.sum()
    if n < 60 or x[m].std() < 1e-9 or y[m].std() < 1e-9: return np.nan, n, 1.
    r = np.corrcoef(x[m], y[m])[0, 1]; return r, n, 2 * stats.norm.sf(abs(r) * np.sqrt(n))
def by(p):
    p = np.asarray(p); m = len(p); o = np.argsort(p); q = p[o] * m * (1 / np.arange(1, m + 1)).sum() / np.arange(1, m + 1); out = np.empty(m); out[o] = np.minimum(np.minimum.accumulate(q[::-1])[::-1], 1); return out
if __name__ == "__main__":
    D = pd.read_csv(R / "data/clean/daily_continuous.csv", index_col=0, parse_dates=True); D = D.loc[:, D.nunique() > 5]; rec = np.load(R / "results/matrix.npz")["strata"] // 7
    W = D.resample("W-SUN").mean().where(D.notna().resample("W-SUN").sum() >= 4); rw = pd.Series(rec, D.index).resample("W-SUN").mean().values; rows = []
    for nm, T, rc, H, wk in (("daily", D, rec, 30, False), ("weekly", W, rw, 13, True)):
        E = {c: clean(T[c], rc, wk) for c in T}
        for a, b in combinations(E, 2):
            for k in range(-H, H + 1): r, n, p = cc(E[a], E[b], k); rows.append((nm, a, b, k, round(r, 4), n, p))
    d = pd.DataFrame(rows, columns="scale first second lag r n p_raw".split()).dropna(); d["p_BY"] = by(d.p_raw); d.to_csv(R / "results/xcorr.csv.gz", index=False, float_format="%.4g")
    rng = np.random.default_rng(20250120); bad = tot = 0
    for _ in range(200):
        v = []
        for c in rng.choice(D.columns, 2, replace=False):
            x = np.zeros(len(D)); u = rng.standard_normal(len(D))
            for i in range(1, len(x)): x[i] = .6 * x[i - 1] + u[i]
            v.append(clean(pd.Series(x, D.index).where(D[c].notna()), rec, False))
        P = [cc(*v, k)[2] for k in range(-30, 31)]; bad += sum(q <= .05 for q in P); tot += 61
    print(f"tests {len(d):,}; false-positive rate on independent AR series {bad/tot:.3f}; raw p<=.05 {np.mean(d.p_raw<=.05):.3f}; survive BY: {(d.p_BY<=.05).sum()}, of which at nonzero lag {((d.p_BY<=.05)&(d.lag!=0)).sum()}")
    s = d[(d.p_BY <= .05)].sort_values("p_raw"); print(s[s.lag == 0].head(20).to_string()); print(s[s.lag != 0].head(30).to_string())
    q = d[d["first"].isin(["news_epstein", "n_epstein"]) | d.second.isin(["news_epstein", "n_epstein"])].sort_values("p_raw"); print("\nEpstein, strongest"); print(q.head(12).to_string())
    ctl = d["first"].str.contains("dairy|mcdonald|post_office") | d.second.str.contains("dairy|mcdonald|post_office"); print("controls: raw rate", round((d[ctl].p_raw <= .05).mean(), 3), "survive BY", int((d[ctl].p_BY <= .05).sum()))
