# Numerical check and unit conversion, not a proof.
import math, numpy as np
# 1. the accounting identity behind the limit, on an arbitrary profile and weight
x=np.linspace(-30,30,600001); h=x[1]-x[0]; a=.37
g=1+.6*np.exp(-x**2)*np.sin(3*x); g1=np.gradient(g,h); g2=np.gradient(g1,h)
T=np.exp(-(x-1)**2)-.8*np.exp(-2*(x+1)**2); S=-g2/g+.5*(g1/g)**2
I=lambda y,z:np.sum((y[1:]+y[:-1])/2*np.diff(z))
phi=np.concatenate([[0],np.cumsum((1/g[1:]+1/g[:-1])/2*h)])
print("total after reshaping", I(g*g*(T+a*S),phi), " predicted", I(g*T,x)+a/2*I(g1**2/g,x))
# 2. how briefly a bubble's negative energy may last (duration_allowed, v = 1, r close to R).
#    C = 500.56/(16 pi^2) for one massless scalar field, from Fewster's lectures, arXiv 1208.5399, eq. (4):
#    500.56 is the lowest eigenvalue of d^4/dt^4 on a unit interval with clamped ends.
C=500.564/(16*math.pi**2); lp=1.616e-35
for R in (1,100,1e4):
    t=(32*math.pi*C)**.25*math.sqrt(lp*R); print(f"R = {R:g} m: c*tau <= {t:.1e} m")
print(f"C needed for tau = R = 100 m: {100**2/(32*math.pi*lp**2):.0e}, that is {100**2/(32*math.pi*lp**2)/C:.0e} scalar fields")
