import sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parents[1] / "code")); import outcome_scan as o
o.NS = 4000; N = 708; ST = (np.arange(N) % 7).astype(np.int64)
def go(y, F, FC=None): return o.run(y.astype(np.uint8), np.ones(N, np.uint8), F.astype(np.uint8), np.ones_like(F, np.uint8) if FC is None else FC, ST, 1)
def test_planted_survives_maxT_and_noise_does_not():
    r = np.random.default_rng(1); F = (r.random((150, N)) < .04); y = np.zeros(N, bool); a = np.flatnonzero(F[0])[4:20]; y[np.minimum(a + 2, N - 1)] = 1
    pm = go(y, F)[4]; assert pm[0, 1] < .01 and (pm[1:] < .05).sum() <= 7
def test_familywise_error_near_nominal():
    r = np.random.default_rng(2); bad = 0
    for i in range(40):
        F = r.random((60, N)) < .05; y = np.zeros(N, bool); y[r.choice(N, 15, replace=False)] = 1; bad += go(y, F)[4].min() <= .05
    assert bad <= 6
def test_missing_days_not_counted():
    F = np.zeros((1, N)); FC = np.ones((1, N), np.uint8); FC[0, 100:200] = 0; y = np.zeros(N); y[[150, 400]] = 1
    assert go(y, F, FC)[1][0, 0] == 1
