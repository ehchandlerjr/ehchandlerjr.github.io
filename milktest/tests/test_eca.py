import sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parents[1] / "code"))
from eca import rates, simulate, test_pair as pair
N = 708
STRATA = np.arange(N) % 7 + 7 * ((np.arange(N) // 45) % 2)

def test_rates_by_hand():
    pre, trig = rates(np.array([10, 50]), np.array([12, 80]), 1, 3, 100)
    assert pre == 0.5 and trig == 0.5

def test_null_preserves_count_and_strata():
    rng = np.random.default_rng(1)
    d = np.sort(rng.choice(N, 40, replace=False))
    s = simulate(d, STRATA, rng)
    assert len(s) == 40
    assert sorted(STRATA[s]) == sorted(STRATA[d])

def test_recovers_planted_effect():
    rng = np.random.default_rng(2)
    a = np.sort(rng.choice(N - 10, 25, replace=False))
    b = np.unique(a[:18] + rng.integers(1, 4, 18))
    r = pair(a, b, 1, 3, STRATA, 400)
    assert r["p"] < 0.01 and r["lift"] > 2

def test_calibrated_under_null():
    rng = np.random.default_rng(3)
    p = [pair(rng.choice(N, 20, replace=False), rng.choice(N, 15, replace=False), 1, 14, STRATA, 60, i)["p"] for i in range(100)]
    assert np.mean(np.array(p) <= 0.05) <= 0.12
