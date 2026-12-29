import sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parents[1] / "code")); from hazard import firth
def test_firth_matches_known_2x2():
    # Firth for a saturated 2x2 table equals adding 1/2 to each cell
    y = np.array([1] * 3 + [0] * 7 + [1] * 1 + [0] * 19.0.__int__()); x = np.array([1] * 10 + [0] * 20); b = firth(np.column_stack([np.ones(30), x]), y.astype(float))[0]
    assert abs(b[1] - np.log((3.5 / 7.5) / (1.5 / 19.5))) < 1e-4
def test_firth_finite_under_separation():
    y = np.r_[np.ones(5), np.zeros(20)]; assert np.isfinite(firth(np.column_stack([np.ones(25), y]), y)[0]).all()
