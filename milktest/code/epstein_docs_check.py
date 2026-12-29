"""Exploratory follow-up chosen AFTER seeing the prelim scan: how fragile is document_release -> new action at 0-1 / 1-3 days?"""
import csv, sys, pathlib, json, numpy as np
from datetime import date, timedelta
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; o.NS = 20000
R = o.R; D0 = date(2025, 1, 20); n = o.n; K = list(csv.DictReader(open(R / "results/series_key_prelim.csv"))); M = o.M
nm = {k["name"]: i for i, k in enumerate(K)}; X, C = M["X"], M["C"]; one = np.ones(n, np.uint8); st = M["strata"]
E = [r for r in csv.DictReader(open(R / "data/research/epstein_scandals.csv")) if r["type"] == "epstein" and r["subtype"] == "document_release" and r["date_occurred"] >= "2025-01-20"]
A = json.load(open(R / "data/clean/outcomes.json"))["A_primary"]; dd = sorted({a[0] for a in A}); used = set()
print("ONSET -> document releases 0-3 days before")
for d in dd:
    t = date.fromisoformat(d); h = [e for e in E if 0 <= (t - date.fromisoformat(e["date_occurred"])).days <= 3]; used |= {e["date_occurred"] for e in h}
    print(d, "/".join(a[1] for a in A if a[0] == d), "->", "; ".join(f"{e['date_occurred']} [{e['confidence'][:6]}] {e['description'][:95]}" for e in h) or "none")
allr = sorted({e["date_occurred"] for e in E}); print("release days", len(allr), "with a new action 1-3 days later:", sum(any(1 <= (date.fromisoformat(d) - date.fromisoformat(r)).days <= 3 for d in dd) for r in allr)); print("release days with none 0-3 days after:", [r for r in allr if r not in used])
f = nm["epstein:document_release"]; y0 = X[nm["OUTCOME_A_primary"]]; ix = lambda d: (date.fromisoformat(d) - D0).days
def t(lab, y, F=X[f:f + 1]):
    h, e, x, p, pm, z, p5 = o.run(y, one, F, np.ones_like(F), st, 11); print(f"{lab:58}", " | ".join(f"{l}: {int(h[0,k])}/{int(e[0,k])} exp {x[0,k]/e[0,k]:.0%} p {p[0,k]:.3g}" for k, l in ((0, "0-1d"), (1, "1-3d"), (2, "1-7d"))))
t("all 12 onset days", y0)
y = y0.copy(); y[ix("2025-12-24")] = y[ix("2025-12-25")] = 0; t("Dec 19-25 2025 counted as one cluster", y)
y = y0.copy(); y[ix("2025-12-19")] = y[ix("2025-12-24")] = y[ix("2025-12-25")] = 0; t("without December 2025", y)
for a, b in (("OUTCOME_A_alt_dates", "alternate Venezuela and Ecuador dates"), ("OUTCOME_A_loose", "loose definition"), ("OUTCOME_A_quiet30", "any strike after 30 quiet days"), ("OUTCOME_B_no_somalia", "")):
    if b: t(b, X[nm[a]])
G = X[f:f + 1].copy(); G[0] = 0; ev = np.flatnonzero(X[f]); keep = [ev[0]] + [b for a, b in zip(ev, ev[1:]) if b - a > 3]; G[0, keep] = 1; t(f"release waves only ({len(keep)}, first day of each)", y0, G)
loo = []
for i in np.flatnonzero(y0): y = y0.copy(); y[i] = 0; loo.append(o.run(y, one, X[f:f + 1], np.ones((1, n), np.uint8), st, 11)[3][0, 1])
print("leave-one-out 1-3d p range", f"{min(loo):.3g} to {max(loo):.3g}")
ep = np.array([k["family"] == "epstein" for k in K]) & (X.sum(1) >= 5); h, e, x, p, pm, z, p5 = o.run(y0, one, X[ep], C[ep], st, 11); j = [k["name"] for k, u in zip(K, ep) if u].index("epstein:document_release"); print("corrected for the", int(ep.sum()), "Epstein series x 7 lags only: 0-1d", p5[j, 0], "1-3d", p5[j, 1])
