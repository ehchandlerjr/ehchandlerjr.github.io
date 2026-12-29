# Best arrangement of a capped negative part (Warp/Best.lean): linear programme against the formula.  Not a proof.
import numpy as np, math
from scipy.optimize import linprog
R=1.;n=4000;b=(np.arange(n)+.5)*R/n;A=2*np.pi*b*R/n;k=4*np.log(R/b)
for q,E in((1,.01),(1,.3),(5,.05),(.4,1.2)):
    z=linprog(-k*A,A_eq=[A],b_eq=[E],bounds=(0,q),method='highs'); w=math.sqrt(E/math.pi/q)
    print(f"cap {q}, amount {E}: best found {-z.fun:.5f}, formula {4*E*(math.log(R/w)+.5):.5f}, disc radius {w:.3f}, found {b[z.x>q/2].max():.3f}")
