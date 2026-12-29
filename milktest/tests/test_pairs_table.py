import sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "code")); import pairs_table as P
def test_even_precursor_not_linked_but_planted_link_is():
    n = 700; rng = np.random.default_rng(3); st = np.arange(n) % 7; moon = np.zeros(n, np.uint8); moon[::29] = 1
    rand = (rng.random(n) < .4).astype(np.uint8); src = (rng.random(n) < .05).astype(np.uint8); dst = np.zeros(n, np.uint8); d = np.flatnonzero(src[:-3]); dst[d + 2] = 1
    X = np.stack([moon, rand, src, dst]); m, sd = P.outcome_side(X, np.ones_like(X), st)
    from scan import covered
    def p(a, b, j): ok = np.ones(n); ok[:P.HI[j]] = 0; y = X[b] * ok; h = y @ covered(X[a:a + 1], P.LO[j], P.HI[j])[0]; return P.tail(np.array([h]), np.array([y.sum()]), m[a, b, j:j + 1], sd[a, b, j:j + 1])[0]
    assert p(0, 1, 4) > .05      # full-moon-like series, 1-30 days: covers everything
    assert p(2, 3, 1) < 1e-10    # planted link at 2 days
def test_outcome_side_matches_simulation():
    n = 400; rng = np.random.default_rng(4); st = np.arange(n) % 5; X = (rng.random((2, n)) < .15).astype(np.uint8); m, sd = P.outcome_side(X, np.ones_like(X), st)
    from scan import covered
    W = covered(X[:1], 1, 3)[0].astype(float); W[:3] = 0; k = np.arange(n) >= 3; s = []
    for _ in range(4000):
        y = np.zeros(n)
        for g in range(5): i = np.flatnonzero((st == g) & k); y[rng.choice(i, int(X[1][i].sum()), replace=False)] = 1
        s.append(y @ W)
    assert abs(np.mean(s) - m[0, 1, 1]) < .15 and abs(np.std(s) / sd[0, 1, 1] - 1) < .06
