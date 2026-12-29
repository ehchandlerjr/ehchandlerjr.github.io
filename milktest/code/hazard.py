"""Daily discrete-time hazard with Firth penalty; does Epstein news improve out-of-sample prediction? Plus 60/40 holdout for every series.
All covariates use days strictly before the day being predicted."""
import csv, pathlib, sys, numpy as np
from datetime import date, timedelta
from scipy.stats import chi2, binom
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import covered
R = pathlib.Path(__file__).resolve().parents[1]; M = np.load(R / "results/matrix.npz"); X, C = M["X"].astype(float), M["C"]; n = X.shape[1]; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = {k["name"]: i for i, k in enumerate(K)}
def firth(Z, y, off=None, it=200):
    b = np.zeros(Z.shape[1]); b[0] = np.log((y.sum() + .5) / (len(y) - y.sum() + .5)); pl = -np.inf
    def PL(b): e = np.clip(Z @ b, -30, 30); I = (Z * (p := 1 / (1 + np.exp(-e)))[:, None] * (1 - p)[:, None]).T @ Z; return (y * e - np.log1p(np.exp(e))).sum() + .5 * np.linalg.slogdet(I)[1], p, I
    cur, p, I = PL(b)
    for _ in range(it):
        w = p * (1 - p); V = np.linalg.pinv(I); h = w * np.einsum("ij,jk,ik->i", Z, V, Z); step = V @ (Z.T @ (y - p + h * (.5 - p))); s = 1.0
        while s > 1e-4:
            new, p2, I2 = PL(b + s * step)
            if new >= cur - 1e-10: break
            s /= 2
        b = b + s * step; d = new - cur; cur, p, I = new, p2, I2
        if abs(d) < 1e-9: break
    return b, cur, np.sqrt(np.diag(np.linalg.pinv(I)))
def last(s, k):  # any event in the previous k days
    return covered(X[nm[s]][None].astype(np.uint8), 1, k)[0]
def cnt(s, k): c = np.concatenate([[0], np.cumsum(X[nm[s]])]); return np.array([c[i] - c[max(0, i - k)] for i in range(n)])
def since(s):
    out, l = np.zeros(n), -30
    for i in range(n): out[i] = np.log1p(i - l); l = i if X[nm[s]][i] else l
    return out
wd = np.array([(date(2025, 1, 20) + timedelta(i)).weekday() for i in range(n)]); rec = (M["strata"] // 7).astype(float)
base = {"const": np.ones(n), "weekend": (wd >= 5) * 1., "recess": rec, "trend": np.linspace(-1, 1, n), "buildup_7d": last("us_buildup", 7), "failed_talks_14d": last("talks_failed", 14), "attack_on_US_7d": last("attack_on_us_forces", 7), "log_days_since_strike": since("OUTCOME_B")}
extra = {"epstein_count_7d": np.log1p(cnt("epstein", 7)), "epstein_docs_3d": last("epstein:document_release", 3), "epstein_docs_7d": last("epstein:document_release", 7), "dairy_7d": last("control_dairy", 7), "mcdonalds_7d": last("mcdonalds_launch", 7), "post_office_7d": last("control_post_office", 7), "full_moon_3d": last("full_moon", 3)}
ll = lambda y, p: -(y * np.log(p) + (1 - y) * np.log(1 - p))
def cv(Z, y, ok, folds):
    s = np.full(n, np.nan)
    for tr, te in folds:
        tr, te = tr & ok, te & ok; b = firth(Z[tr], y[tr])[0]; s[te] = ll(y[te], np.clip(1 / (1 + np.exp(-Z[te] @ b)), 1e-6, 1 - 1e-6))
    return s
out = []
for o in ("OUTCOME_A_primary", "OUTCOME_A_quiet30", "OUTCOME_B_no_somalia", "OUTCOME_B"):
    y = X[nm[o]]; ok = (C[nm[o]] > 0) & (np.arange(n) >= 14); idx = np.arange(n); blocks = [(np.abs(idx - (a + 29)) > 29 + 14, (idx >= a) & (idx < a + 59)) for a in range(0, n, 59)]  # 59-day blocks, 14-day gap
    ZB = np.column_stack(list(base.values())); b, l0, se = firth(ZB[ok], y[ok]); s0 = cv(ZB, y, ok, blocks); null = cv(ZB[:, :1], y, ok, blocks)
    print(f"\n{o}: {int(y[ok].sum())} event days of {int(ok.sum())}. Out-of-sample log loss: intercept only {np.nanmean(null):.4f}, base model {np.nanmean(s0):.4f}")
    print("  base odds ratios:", ", ".join(f"{k} {np.exp(v):.2f} [{np.exp(v-1.96*s):.2f}-{np.exp(v+1.96*s):.2f}]" for k, v, s in list(zip(base, b, se))[1:]))
    for k, v in extra.items():
        Z = np.column_stack([ZB, v]); b, l1, se = firth(Z[ok], y[ok]); d = cv(Z, y, ok, blocks) - s0; bl = np.array([np.nansum(d[te]) for _, te in blocks]); lr = max(0, 2 * (l1 - l0))
        ci = np.quantile(np.random.default_rng(1).choice(bl, (5000, len(bl))).sum(1), [.025, .975]); out.append([o, k, np.exp(b[-1]), np.exp(b[-1] - 1.96 * se[-1]), np.exp(b[-1] + 1.96 * se[-1]), bl.sum(), *ci])
        print(f"  + {k:18} OR {np.exp(b[-1]):5.2f} [{np.exp(b[-1]-1.96*se[-1]):.2f}-{np.exp(b[-1]+1.96*se[-1]):.2f}] | change in out-of-sample loss {bl.sum():+.2f} [{ci[0]:+.2f}, {ci[1]:+.2f}] {'better' if ci[1] < 0 else 'worse' if ci[0] > 0 else 'no clear gain'}")
with open(R / "results/hazard.csv", "w", newline="") as f: w = csv.writer(f); w.writerow("outcome added OR OR_lo OR_hi oos_loss_change lo hi".split()); w.writerows([[*r[:2], *(round(float(v), 4) for v in r[2:])] for r in out])
cut = int(.6 * n); print("\nHOLDOUT: discovery to", date(2025, 1, 20) + timedelta(cut - 1)); y = X[nm["OUTCOME_A_primary"]]; print("onset days: discovery", int(y[:cut].sum()), "test", int(y[cut:].sum()))
