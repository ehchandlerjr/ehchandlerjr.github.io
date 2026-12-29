"""What can maxT detect at all? z needed for corrected p<=.05, coverage above which even 100% hits cannot reach it, and a minP alternative (100,000 calendars)."""
import sys, pathlib, numpy as np
from paths import ROOT; sys.path.insert(0, str(ROOT / "code")); from scan import sim_segments
from indep_eca import *
oi = name.index("OUTCOME_A_primary"); days = np.flatnonzero(X[oi]); use = np.array([i for i in range(len(K)) if fam[i] != "military" and X[i].sum() >= 5]); A = len(use)
W = np.vstack([windows(X[use], *l) & eligible(C[use], *l) for l in LAGS]).astype(np.float32); E = np.vstack([eligible(C[use], *l) for l in LAGS]).astype(np.float32); h, e = W[:, days].sum(1), E[:, days].sum(1)
NS, B = 100000, 5000; S = lambda b: sim_segments(days, ST.astype(np.int64), np.zeros(n, np.int64), B, 900 + b, 1).astype(np.float32); T = len(W); s1 = np.zeros(T); g1 = np.zeros(T); v = np.zeros(T); Hs = []
for b in range(NS // B): s = S(b); H = s @ W.T; Hs.append((H.astype(int) * 14 + (s @ E.T).astype(int)).astype(np.uint8)); s1 += H.sum(0); g1 += (s @ E.T).sum(0)
pb = s1 / np.maximum(g1, 1); CODE = np.concatenate(Hs); hh, gg = np.divmod(np.arange(196), 14); val = hh - gg * pb[:, None]
cnt = np.stack([np.bincount(CODE[:, j], minlength=196) for j in range(T)]); o_ = np.argsort(-val, 1, kind="stable"); sf = np.empty((T, 196))  # p for each (hits, eligible) pair, by excess hits
for j in range(T): cs = cnt[j, o_[j]].cumsum() / NS; vs = -val[j, o_[j]]; sf[j, o_[j]] = cs[np.searchsorted(vs, vs + 1e-6, "right") - 1]
mz, mp = [], []
for b in range(NS // B): s = S(b); v += ((s @ W.T - (s @ E.T) * pb) ** 2).sum(0)
sd = np.sqrt(v / NS); ok = (sd > 1e-6) & (e > 0); sd[~ok] = 1; z = np.where(ok, (h - e * pb) / sd, 0); top = np.where(ok, (e - e * pb) / sd, 0)
for b in range(NS // B): s = S(b); mz.append((((s @ W.T) - (s @ E.T) * pb) / sd)[:, ok].max(1)); mp.append(sf[np.arange(T)[None], Hs[b].astype(int)][:, ok].min(1))
mz, mp = np.concatenate(mz), np.concatenate(mp); c = np.quantile(mz, .95); cp = np.quantile(mp, .05); print("tests", T, "| z needed for maxT .05: %.2f | minP: raw p needed %.2g" % (c, cp))
for k, l in enumerate(LAGS):
    q = slice(k * A, (k + 1) * A); full = sf[np.arange(T), (e * 15).astype(int)][q]; bad = (top[q] < c) & ok[q]; print(l, "cannot reach .05 even if every eligible onset is preceded: maxT %d, minP %d, of %d testable | lowest such coverage under maxT %.2f" % (bad.sum(), ((full > cp) & ok[q]).sum(), ok[q].sum(), pb[q][bad].min()))
raw = sf[np.arange(T), (h * 14 + e).astype(int)]; adj = np.array([(mp <= p + 1e-12).mean() for p in raw]); adj[~ok] = 1
print("minP smallest adjusted:", [(name[use[j % A]], LAGS[j // A], int(h[j]), int(e[j]), float(raw[j]), round(float(adj[j]), 3)) for j in np.argsort(adj, kind="stable")[:5]])
for i in [i for i in use if fam[i] == "epstein"]: j = 3 * A + list(use).index(i); print(f"  {name[i]:30} 1-14: coverage {pb[j]:.2f} hits {int(h[j])}/{int(e[j])} raw {raw[j]:.3f} z {z[j]:.2f} best possible z {top[j]:.2f}")
print("Oct 2026 strike masks overridden (days marked observed, all of them events):", {q: int(C[name.index(q), 619:650].sum()) for q in ("us_strike", "OUTCOME_B", "OUTCOME_B_no_somalia")})
