"""Specification curve, last 12 months, planning dates and leave-one-event-out for every series. Same choices for all; names joined only when writing."""
import csv, json, sys, pathlib, numpy as np
from datetime import date
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; from scan import LAGS; o.NS = 20000
R, M = o.R, o.M; X, C, n = M["X"], M["C"], o.n; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = {k["name"]: i for i, k in enumerate(K)}
use = np.array([k["family"] != "military" for k in K]); ks = [k for k, u in zip(K, use) if u]; F, FC = X[use], C[use]; D0 = date(2025, 1, 20); ix = lambda d: (date.fromisoformat(d) - D0).days
PRIM = [x[0] for x in json.load(open(R / "data/clean/outcomes.json"))["A_primary"]]
# earliest reported planning or authorization step, from date_earliest_planning in the research files; onsets with none keep their own date
PLAN = {"2025-03-15": "2025-03-14", "2025-06-21": "2025-06-17", "2025-12-24": "2025-10-15", "2025-12-25": "2025-11-01", "2026-02-28": "2026-01-12", "2026-12-28": "2026-12-17"}
def vec(ds): v = np.zeros(n, np.uint8); v[[ix(d) for d in ds]] = 1; return v
outs = {k: X[nm["OUTCOME_" + k]] for k in ("A_primary", "A_clustered", "A_alt_dates", "A_loose", "A_quiet30")}
outs["A_planning"] = vec([PLAN.get(d, d) for d in PRIM]); outs["A_planning_known_only"] = vec([PLAN[d] for d in set(PRIM) if d in PLAN]); outs["A_announced"] = vec([{"2025-12-24": "2025-12-26"}.get(d, d) for d in PRIM])
seg = np.arange(n) * 4 // n; tr = (M["strata"] % 7 >= 5).astype(np.int64) + 2 * (M["strata"] // 7) + 4 * seg; one = np.ones(n, np.uint8); l12 = one.copy(); l12[:ix("2025-12-29")] = 0
jobs = [(k, "session", "core", y, one) for k, y in outs.items()] + [(k, "trend", "core", y, one) for k, y in outs.items()] + [(k, "session", "last12", y * l12, l12) for k, y in outs.items() if k in ("A_primary", "A_quiet30", "A_planning")]
part, parts = int(sys.argv[1]), int(sys.argv[2])
with open(R / f"results/spec_{part}.csv", "w", newline="") as f:
    w = csv.writer(f)
    for i, (k, nul, win, y, cy) in enumerate(jobs):
        if i % parts != part: continue
        h, e, x, p, pm, z, p5 = o.run(y, cy, F, FC, tr if nul == "trend" else M["strata"], 77, seg=seg if nul == "trend" else None)
        for a, s in enumerate(ks):
            for j, (lo, hi) in enumerate(LAGS):
                if e[a, j]: w.writerow([k, nul, win, s["id"], s["name"], s["is_control"], s["n_days"], f"{lo}-{hi}", int(h[a, j]), int(e[a, j]), round(float(x[a, j] / e[a, j]), 4), round(float(h[a, j] / x[a, j]), 3) if x[a, j] else "", f"{p[a, j]:.4g}", f"{pm[a, j]:.4g}"])
if part == 0:
    y = outs["A_primary"]; days = np.flatnonzero(y); P = []
    for d in days:
        v = y.copy(); v[d] = 0; P.append(o.run(v, one, F, FC, M["strata"], 78)[3])
    P = np.array(P)
    with open(R / "results/leave_one_out.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow("id name lag p_min p_max most_influential_onset".split())
        for a, s in enumerate(ks):
            for j, (lo, hi) in enumerate(LAGS): w.writerow([s["id"], s["name"], f"{lo}-{hi}", round(P[:, a, j].min(), 5), round(P[:, a, j].max(), 5), PRIM and str(date.fromordinal(D0.toordinal() + int(days[P[:, a, j].argmax()])))])
