import sys, pathlib, numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parents[1] / "code")); import hawkes as h
def sim(link, seed=3, n=2000, K=8):
    r = np.random.default_rng(seed); Y = np.zeros((K, n))
    for t in range(n):
        p = np.full(K, .1)
        if t: p[1] += link * Y[0, t - 1]
        Y[:, t] = r.random(K) < p
    H = np.concatenate([h.hist(Y, x) for x in (1, 3, 10)]).T; st = np.arange(n) % 7; a, lam, d, *_ = h.one(Y[1], np.ones(n), st, H, 1200); return a[2:].reshape(3, K).sum(0), d.sum()
def test_planted_link_found(): w, g = sim(.6); assert w.argmax() == 0 and w[0] > .3 and g > 10
def test_no_link_no_gain(): w, g = sim(0.); assert w.max() < .2 and g < 4
