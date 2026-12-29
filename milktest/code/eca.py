"""Event coincidence analysis with a structure-preserving Monte Carlo null."""
import numpy as np

SEED = 20250120
LAGS = [(0, 1), (1, 3), (1, 7), (1, 14), (1, 30), (1, 60), (1, 90)]


def rates(a, b, lo, hi, n):
    """Precursor rate: share of b days with an a in [b-hi, b-lo].
    Trigger rate: share of a days with a b in [a+lo, a+hi].
    Days whose window leaves the observed range are excluded, not scored as misses."""
    a, b = np.unique(a), np.unique(b)
    def share(x, y, l, h, ok):
        x = x[ok]
        if not len(x):
            return np.nan
        return float(np.mean(np.searchsorted(y, x + h, "right") > np.searchsorted(y, x + l, "left")))
    return share(b, a, -hi, -lo, b - hi >= 0), share(a, b, lo, hi, a + hi < n)


def simulate(days, strata, rng, tries=50):
    """Redraw a calendar: shuffle the gaps between events (keeps count and spacing), place at a
    random offset, then move each event to the nearest free day in its original stratum
    (stratum = weekday x session status), which keeps those margins exact."""
    days = np.unique(days)
    n = len(strata)
    if len(days) == 0:
        return days
    gaps = rng.permutation(np.diff(days))
    span = int(gaps.sum())
    start = int(rng.integers(0, n - span))
    raw = start + np.concatenate([[0], np.cumsum(gaps)]).astype(int)
    want = rng.permutation(strata[days])
    used, out = set(), []
    for t, s in zip(raw, want):
        pool = np.flatnonzero(strata == s)
        for c in pool[np.argsort(np.abs(pool - t), kind="stable")]:
            if c not in used:
                used.add(c); out.append(c); break
    return np.sort(np.array(out))


def test_pair(a, b, lo, hi, strata, nsim=1000, seed=SEED):
    """One-sided p for the precursor rate; the outcome b is fixed and a is resimulated."""
    rng = np.random.default_rng(seed)
    n = len(strata)
    pre, trig = rates(a, b, lo, hi, n)
    null = np.array([rates(simulate(a, strata, rng), b, lo, hi, n)[0] for _ in range(nsim)])
    exp = float(null.mean())
    return dict(precursor=pre, trigger=trig, expected=exp, lift=pre / exp if exp else np.nan,
                p=(1 + np.sum(null >= pre - 1e-12)) / (nsim + 1))
