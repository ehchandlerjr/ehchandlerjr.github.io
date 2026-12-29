# Spinning devices (Warp/Spin.lean).  Checks, not proofs.   G = c = 1.
import numpy as np, mpmath as mp
mp.mp.dps=20
# 1. Clock equation  Lap(alpha) = alpha K_ij K^ij  outside a spinning black hole (Kerr, mass 1, spin a)
def kerr(a):
    S=lambda r,t:r*r+a*a*mp.cos(t)**2; Dl=lambda r:r*r-2*r+a*a; A=lambda r,t:(r*r+a*a)**2-a*a*Dl(r)*mp.sin(t)**2
    al=lambda r,t:mp.sqrt(S(r,t)*Dl(r)/A(r,t)); om=lambda r,t:2*a*r/A(r,t)
    grr=lambda r,t:S(r,t)/Dl(r); gtt=S; gpp=lambda r,t:A(r,t)*mp.sin(t)**2/S(r,t)
    return al,om,grr,gtt,gpp
for a,r,t in((.5,3,1.1),(.9,2.5,1.4),(.99,4,.7)):
    al,om,g1,g2,g3=kerr(mp.mpf(a)); r=mp.mpf(r); t=mp.mpf(t); sq=lambda r,t:mp.sqrt(g1(r,t)*g2(r,t)*g3(r,t))
    lap=(mp.diff(lambda x:sq(x,t)/g1(x,t)*mp.diff(lambda y:al(y,t),x),r)+mp.diff(lambda x:sq(r,x)/g2(r,x)*mp.diff(lambda y:al(r,y),x),t))/sq(r,t)
    K2=g3(r,t)/(2*al(r,t)**2)*(mp.diff(lambda x:om(x,t),r)**2/g1(r,t)+mp.diff(lambda x:om(r,x),t)**2/g2(r,t))
    print(f"Kerr a={a}: Lap(alpha) = {mp.nstr(lap,10)}   alpha K^2 = {mp.nstr(al(r,t)*K2,10)}")
# 2. Circles round the equator: ruler length over light time, with and against the spin
for a,r in((.9,2.5),(.9,4.),(.9,20.)):
    al,om,_,_,g3=kerr(mp.mpf(a)); h=mp.pi/2; b=om(r,h)*mp.sqrt(g3(r,h)); A=al(r,h)
    print(f"  r={r}: speed with {float(A+b):.3f}, against {float(A-b):.3f}, there and back {float(2/(1/(A+b)+1/(A-b))):.3f}")
# 3. Thin spinning ring, weak gravity, radius 1, thickness e, line grazing its edge.  Numbers per unit of ring mass.
e=.01; ph=(np.arange(20000)+.5)*2*np.pi/20000
def line(X,D,v):
    u=v/(1+v*v); q=np.sinh(np.linspace(-1,1,2001)*np.arcsinh(D/e))*e; U=np.zeros_like(q); W=U.copy()
    for i,z in enumerate(q):
        k=1/np.sqrt((X-np.cos(ph))**2+(z-np.sin(ph))**2+e*e); U[i]=k.mean(); W[i]=(k*np.cos(ph)).mean()
    w=np.trapezoid; U=w(U,q); W=w(W,q)*u
    return 2*U-4*W,2*U+4*W,U            # delay against flat space with / against the spin; ruler length minus flat length
print("straight line grazing the ring, doors 2 radii away on each side: delay with the spin, against it, extra ruler length")
for v in(0,.5,.999):
    a,b,c=line(1.,2.,v); print(f"  v={v}: {a:.2f} {b:.2f} {c:.2f}  beats ruler: {a<c}")
# 4. A path that follows the ring round at distance e, per unit of path length.  Fine points near the path.
print("path following the ring: delay with the spin, against it, extra ruler length")
def along(e,v):
    u=v/(1+v*v); s=np.linspace(np.log(e/100),np.log(np.pi),200001); f=np.exp(s); k=f/np.sqrt(4*np.sin(f/2)**2+e*e)/np.pi
    U=np.trapezoid(k,s); W=np.trapezoid(k*np.cos(f),s)*u
    return 2*U-4*W,2*U+4*W,U
for e in(.1,.01,1e-4):
    for v in(.2,.3,.5,.9):
        a,b,c=along(e,v); print(f"  thickness {e}, v={v}: {a:.2f} {b:.2f} {c:.2f}  beats ruler: {a<c}; there and back: {a+b<2*c}")
