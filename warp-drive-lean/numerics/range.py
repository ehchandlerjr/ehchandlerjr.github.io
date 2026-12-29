# How far a device of mass M keeps its head start: exact light paths outside it against the formula
#   D* = (2 rho^2 / M) exp(G / 2M).   A check, not a proof.  Lengths in metres, G = c = 1 (M = GM/c^2).
# Outside the device: Schwarzschild.  Inside: crossing time 2 rho - G, by definition of the head start G.
import math, numpy as np
from scipy.optimize import brentq
x,w=np.polynomial.legendre.leggauss(400)
def sweep_time(r0,D,M):
    # r = r0 cosh(u) keeps very long paths well resolved
    U=math.acosh(D/r0); u=U/2*(x+1); W=U/2*w
    c=np.cosh(u); s=1/c; e=M/r0
    q=1-2*e*(1+s+s*s)/(1+s)
    phi=np.sum(W*s/np.sqrt(q))
    k=math.sqrt(1-2*e)/((1-2*e*s)*np.sqrt(q))-1
    return phi,r0*np.sum(W*c*k)-r0*r0/(D+math.sqrt(D*D-r0*r0))   # time minus D
def around_excess(D,M):                        # time minus 2D, doors opposite each other
    f=lambda L:sweep_time(math.exp(L),D,M)[0]-math.pi/2
    r0=math.exp(brentq(f,math.log(3.2*M),math.log(D*.9),xtol=1e-14))
    return 2*sweep_time(r0,D,M)[1],r0
def through_excess(D,M,rho,G): return 4*M*math.log((D-2*M)/(rho-2*M))-G
def exact(M,rho,G):
    h=lambda L:through_excess(math.exp(L),M,rho,G)-around_excess(math.exp(L),M)[0]
    lo=math.log(max(30*M,1.5*rho)); 
    if h(lo)>0: return None
    hi=lo
    while h(hi)<0:
        hi+=1
        if hi>math.log(1e13): return None
    return math.exp(brentq(h,hi-1 if hi>lo else lo,hi))
print("check against exact paths (M, rho, G): exact range / formula")
for M,rho,G in ((1e-4,1,4e-4),(1e-4,1,.002),(1e-3,1,.004),(1e-3,1,.02),(1e-2,1,.04),(1e-2,1,.2),(.03,1,.1),(.1,1,1.)):
    e=exact(M,rho,G); f=2*rho**2/M*math.exp(G/2/M); print(f"  {M:g} {rho:g} {G:g}: {e:.4g} / {f:.4g} = {e/f:.3f}")
ly=9.46e15
print("same, against the exact radial path: beats flat-space light up to rho exp(G / 4M)")
for M,rho,G in ((1e-3,1,.02),(1e-2,1,.2),(.1,1,1.)):
    e=brentq(lambda L:through_excess(math.exp(L),M,rho,G),math.log(rho),60); print(f"  {M:g} {rho:g} {G:g}: ratio {math.exp(e)/(rho*math.exp(G/4/M)):.3f}")
print("device radius 100 m, head start 100 m of light travel (0.33 microseconds):")
for name,M in (("Earth",4.435e-3),("Saturn",.4222),("half Jupiter",.705),("Jupiter",1.41),("3 Jupiters",4.23),("10 Jupiters",14.1)):
    l=math.log10(2*100**2/M)+100/2/M/math.log(10)
    print(f"  {name:13s} M = {M:.3g} m: 10^{l:.1f} m = 10^{l-math.log10(ly):.1f} light years; against flat-space light 10^{2+100/4/M/math.log(10):.1f} m")
def mass_for(R):                               # mass at which the range has shrunk to R
    return brentq(lambda M:math.log(2e4/M)+50/M-math.log(R),1e-3,40)
for n,R in (("one light year",ly),("the Moon",3.84e8),("1 AU",1.5e11),("observable universe",4.4e26)): print(f"  range is {n}: {mass_for(R)/1.41:.2f} Jupiter masses")
