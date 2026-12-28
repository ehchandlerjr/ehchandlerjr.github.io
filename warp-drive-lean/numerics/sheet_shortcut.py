# Numerical check, not a proof. Our space is the bowl y = -K|x|^2/2 in flat space (c = 1).
# Time along the sheet (shortest path, found numerically) against the straight line below it.
# Then the largest saving in a Randall-Sundrum-type world, as a rough estimate.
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
print("\nRough size at the edge of collapse (2GM/Rc^2 = 1, ball of diameter L), warped dimension of")
print("curvature length l = 50 micrometres. Flat-space bend with a warped-space constant: trust only the scaling.")
l = 5e-5                              # kappa*rho = 12/L^2; K = kappa*l*rho/6 (even bend) or /2 (one direction)
for L in (1e-2, 1, 1e4):
    even, one = [(l*12/L**2/d*L)**2/24 for d in (6, 2)]
    print(f"trip {L:8g} m: fraction saved {even:.0e} (even bend) to {one:.0e} (one direction)")
