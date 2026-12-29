"""Post-hoc sensitivity: lags that exclude the same day (0-1 includes it). Exploratory."""
import numpy as np, csv, pathlib
import outcome_scan as o
R = pathlib.Path(__file__).resolve().parents[1]; o.NS = 20000; K = list(csv.DictReader(open(R / "results/series_key.csv"))); nm = [k["name"] for k in K]; M = o.M
show = ["epstein:document_release", "epstein", "attack_on_us_forces", "us_buildup", "control_post_office", "mcdonalds_launch"]; i = [nm.index(s) for s in show]
from scan import sim_calendars
for out in ("OUTCOME_A_primary", "OUTCOME_A_clustered"):
    y = nm.index(out); S = sim_calendars(np.flatnonzero(M["X"][y]), M["strata"], o.NS, 77).astype(bool)
    for a, b in ((0, 0), (1, 1), (1, 2), (0, 3)):
        for s, j in zip(show, i):
            x = M["X"][j]; n = len(x); W = np.zeros(n, bool); [W.__ior__(np.concatenate([np.zeros(l, bool), x[:n - l] > 0])) for l in range(a, b + 1)]
            h = int((W & (M["X"][y] > 0)).sum()); sim = (S & W).sum(1); print(f"{out[8:]:12} days {a}-{b} {s:26} {h}/{int(M['X'][y].sum())} expected {sim.mean():.2f} p {((sim >= h).sum() + 1) / (o.NS + 1):.4f}")
