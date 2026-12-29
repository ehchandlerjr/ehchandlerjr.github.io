# Cheapest ordinary masses that undo a tide (Warp/Tides.lean), and undoing it throughout a room.  Not a proof.
import numpy as np
from scipy.optimize import linprog
G=6.674e-11; rng=np.random.default_rng(1)
# 1. linear programme over directions, against the largest stretch
m=4000; z=1-2*(np.arange(m)+.5)/m; t=np.pi*(1+5**.5)*np.arange(m); s=np.sqrt(1-z*z); n=np.c_[s*np.cos(t),s*np.sin(t),z]
ij=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
for _ in range(3):
    E=rng.normal(size=(3,3)); E=E+E.T; E-=np.trace(E)/3*np.eye(3)
    r=linprog(np.ones(m),A_eq=np.array([3*n[:,i]*n[:,j]-(i==j) for i,j in ij]),b_eq=[-E[i,j] for i,j in ij],method='highs')
    print("cheapest total weight",round(r.fun,4)," largest stretch",round(np.linalg.eigvalsh(E)[-1],4))
# 2. the same over a whole room: a layer on the sphere of radius 1, density proportional to 1 - 3cos^2 plus just enough to be positive
e=1.; w=4*np.pi/m; sig=5/(8*np.pi)*(-e*(1.5*z*z-.5)+e)          # undoes the tide with stretches (-e/2,-e/2,e)
print("layer: smallest density",round(sig.min(),4)," mass",round((sig*w).sum(),4),"x e R^3")
x=rng.normal(size=(200,3)); x*=(.8*rng.random(200)**(1/3)/np.linalg.norm(x,axis=1))[:,None]
d=n[None]-x[:,None]; a=((sig*w)[None,:,None]*d/np.linalg.norm(d,axis=2)[...,None]**3).sum(1)
print("layer: worst leftover pull in the inner 80%",np.abs(a+x*np.array([-e/2,-e/2,e])).max())
# 3. real cases, room of 1 m radius
for name,M,D in(("space station",5.972e24,6.78e6),("100 km from a neutron star of 1.4 suns",1.4*1.989e30,1e5)):
    E=2*G*M/D**3; print(f"{name}: stretch {E:.3g} per s^2, at least {E/G:.3g} kg at 1 m")
# 4. solid lead filling the belt |z| < r/sqrt(3) from 1 m outwards, for the space station
E=2*G*5.972e24/6.78e6**3; rho=11340.; k=4*np.pi*(1/3**.5-1/27**.5); b=np.exp(E/(G*rho*k)); print(f"lead belt: out to {b:.2f} m, {rho*4*np.pi/3/3**.5*(b**3-1)/1000:.0f} tonnes")
u=lambda r:rng.uniform(-r,r,(4000000,3)); p=u(b); r=np.linalg.norm(p,axis=1); q=(r>1)&(r<b)&(abs(p[:,2])<r/3**.5)
print("  check by random points: undone",f"{G*rho*(2*b)**3/len(p)*((1-3*(p[q,2]/r[q])**2)/r[q]**3).sum():.3g}")
