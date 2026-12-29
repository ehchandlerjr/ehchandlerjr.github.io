import sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parents[1] / "code"))
from scan import scan, sim_calendars, covered
N = 708; ST = (np.arange(N) % 7 + 7 * ((np.arange(N) // 45) % 2)).astype(np.int64)

def test_margins_preserved():
    d = np.sort(np.random.default_rng(1).choice(N, 40, replace=False)); C = sim_calendars(d, ST, 200, 5)
    assert (C.sum(1) == 40).all()
    for row in C[:50]: assert (np.bincount(ST[row > 0], minlength=14) == np.bincount(ST[d], minlength=14)).all()

def test_covered_by_hand():
    c = np.zeros((1, 10), np.uint8); c[0, 2] = 1
    assert covered(c, 1, 3)[0].tolist() == [0, 0, 0, 1, 1, 1, 0, 0, 0, 0]

def test_planted_effect_and_direction():
    r = np.random.default_rng(2); a = np.sort(r.choice(N - 10, 25, replace=False)); X = np.zeros((2, N), np.uint8); X[0, a] = 1; X[1, a[:18] + r.integers(1, 4, 18)] = 1
    p = scan(X, ST, 5000)["p_upper"]; assert p[0, 1, 1] < .001 and p[1, 0, 1] > .01

def test_calibration_clustered_and_weekday_series():
    r = np.random.default_rng(3); X = np.zeros((60, N), np.uint8)
    for i in range(60):
        if i % 2: X[i, np.unique(np.clip((r.choice(N, 6)[:, None] + r.integers(0, 12, (6, 4))).ravel(), 0, N - 1))] = 1
        else: X[i, r.choice(np.flatnonzero(np.arange(N) % 7 < 5), 20, replace=False)] = 1
    p = scan(X, ST, 1000)["p_upper"][:, :, 3]; p = p[~np.eye(60, dtype=bool)]
    print("share p<=.05:", (p <= .05).mean(), " p<=.01:", (p <= .01).mean()); assert (p <= .05).mean() < .07
