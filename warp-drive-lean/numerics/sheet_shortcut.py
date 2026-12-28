# Numerical check, not a proof. Our space is the bowl y = -K|x|^2/2 in flat space (c = 1).
# Time along the sheet (shortest path, found numerically) against the straight line below it.
# Then the largest saving in a Randall-Sundrum-type world, as an order-of-magnitude estimate.
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(0)
def times(K, L, off, n=40):
    P, Q = np.array([-L/2, off, 0.]), np.array([L/2, off, 0.])
    up = lambda X: np.c_[X, -K*(X**2).sum(1)/2]
    def T(v):
        X = np.vstack([P, v.reshape(-1, 3), Q]); return np.linalg.norm(np.diff(up(X), axis=0), axis=1).sum()
    s = np.linspace(0, 1, n+1)[1:-1, None]
    r = minimize(T, (P+(Q-P)*s + 1e-3*L*rng.normal(size=(n-1, 3))).ravel(), method="L-BFGS-B",
                 options=dict(maxiter=20000, maxfun=10**7, ftol=1e-15))
    return r.fun, np.linalg.norm(up(np.array([P]))-up(np.array([Q])))
print(" K*L   offset  sheet/line - 1   (KL)^2/24")
for KL, off in ((.1, 0), (.3, 0), (1, 0), (1, .5), (3, 0)):
    a, b = times(KL, 1., off); print(f"{KL:4.1f} {off:6.1f} {a/b-1:14.6f} {KL**2/24:12.6f}")
print("\nMost that can be saved before the region would collapse, extra dimension l = 50 micrometres:")
G8pi, l = 2.0766e-43, 5e-5            # 8 pi G / c^4 in SI
for L in (1e-4, 1e-2, 1, 1e4):
    energy = 1/(G8pi*L**2); K = G8pi*l*energy/2
    print(f"trip {L:8g} m: fraction saved {(K*L)**2/24:.1e}")
