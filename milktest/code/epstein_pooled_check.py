"""Attempts to break the pooled 2017-2026 document-release association. Exploratory: run because it survived correction in one sensitivity outcome."""
import io, contextlib, sys, numpy as np
from datetime import timedelta
sys.argv = ["x", "2000"]
with contextlib.redirect_stdout(io.StringIO()): import extended as E
o = E.o; o.NS = 20000; o.n = E.N; one = np.ones(E.N, np.uint8)
def day(i): return str(E.D0 + timedelta(int(i)))
def vec(s): v = np.zeros(E.N, np.uint8); v[list(s)] = 1; return v
F = {"docs": E.S["epstein:document_release"], "attacks": E.S["attack_on_us_forces"]}; docs = sorted(F["docs"]); wave = [d for i, d in enumerate(docs) if i == 0 or d - docs[i - 1] > 7]; F["doc waves (first day after a 7-day gap)"] = set(wave)
def clus(s, k=14):
    L = []; [L.append(d) for d in sorted(s) if not L or d - L[-1] > k]; return set(L)
Y = {"primary": E.S["OUT_primary"], "all_major": E.S["OUT_all_major"], "all_major, one per 14-day cluster": clus(E.S["OUT_all_major"]), "primary, one per cluster": clus(E.S["OUT_primary"])}
q = np.arange(E.N) // 182; fine = np.minimum(q, q.max()); wk = (E.wd >= 5).astype(np.int64)
nulls = {"weekday x recess, within administration": (E.st, E.adm), "half-year blocks": (wk + 2 * E.rec, fine)}
X = np.stack([vec(v) for v in F.values()]); print("document-release days by year:", {y: sum(day(d)[:4] == str(y) for d in docs) for y in range(2017, 2027)})
for yn, s in Y.items():
    print(f"\n{yn}: {len(s)} onset days")
    for nn, (st, sg) in nulls.items():
        for rev in (False, True):
            h, e, x, p, *_ = o.run(vec(s), one, X, np.ones_like(X), st, 8, reverse=rev, seg=sg)
            print(f"  {nn:42}{'reversed' if rev else 'forward ':9}", " | ".join(f"{k[:9]} {lg}: {int(h[a, j])}/{int(e[a, j])} exp {x[a, j]:.1f} p {p[a, j]:.4f}" for a, k in enumerate(F) for j, lg in ((0, "0-1"), (1, "1-3"))))
print("\nBefore 2025 only:"); m = E.adm < 2; b = int(np.flatnonzero(m)[-1]) + 1; o.n = b
for yn in ("primary", "all_major"):
    h, e, x, p, *_ = o.run(vec(Y[yn])[:b], one[:b], X[:, :b], np.ones_like(X[:, :b]), E.st[:b], 9, seg=E.adm[:b]); print(" ", yn, " | ".join(f"{k[:9]} {lg}: {int(h[a, j])}/{int(e[a, j])} exp {x[a, j]:.2f} p {p[a, j]:.4f}" for a, k in enumerate(F) for j, lg in ((0, "0-1"), (1, "1-3"), (3, "1-14"))))
print("\nHits, 0-3 days:"); D = np.array(docs)
for d in sorted(Y["all_major"]):
    g = [d - k for k in D if 0 <= d - k <= 3]
    if g: print("  onset", day(d), "| release", [day(d - v) for v in g])
