# End-to-end check of the moving-device formula in Warp/Moving.lean.  Not a proof.
# Take a weak, moving, switched-on-and-off change of the metric, h_tt = H.  Its true delay is (1/2) int H ds.
# Its source, from Einstein's linearised equations, must give the same delay through 2 int T_kk / v.
import sympy as S, numpy as np, math
t,x,y,z=X=S.symbols('t x y z'); H=S.Function('H')(*X); eta=S.diag(-1,1,1,1)
h=S.zeros(4); h[0,0]=H; tr=-H; k=(1,1,0,0); up=lambda i:eta[i,i]
def Ric(a,b):
    return (sum(up(c)*(S.diff(h[c,b],X[c],X[a])+S.diff(h[c,a],X[c],X[b])-S.diff(h[a,b],X[c],2)) for c in range(4))-S.diff(tr,X[a],X[b]))/2
Rkk=S.expand(sum(k[a]*k[b]*Ric(a,b) for a in range(4) for b in range(4)))
print("8 pi T_kk + (H_yy + H_zz)/2 =",S.simplify(Rkk+(S.diff(H,y,2)+S.diff(H,z,2))/2))
# H = -exp(-(x - beta t)^2/L^2 - (t/T)^2 - b^2)
def test(beta,L,T,D):
    b=(np.arange(200)+.5)*.03; yy=np.linspace(-9,9,181); lv=np.linspace(math.log(1e-9),math.log(4*D),1400)
    tot=0; W=2*math.pi*b*(b[1]-b[0])*(yy[1]-yy[0])
    for q in yy:
        v=np.exp(lv)[:,None]; tau=q-v
        Hh=-np.exp(-(q-beta*tau)**2/L**2-(tau/T)**2-b**2)
        Tkk=-(4*b**2-4)*Hh/(16*math.pi)
        vmin=np.hypot(D-q,b); vmin=b*b/(vmin+D-q); vmax=np.hypot(D+q,b)+D+q
        s=(1+np.tanh((lv[:,None]-np.log(vmin))/.02))/2*(v<vmax)     # soft edge, for a smooth sum
        tot+=2*np.sum(Tkk*s*W)*(lv[1]-lv[0])
    true=.5*-math.sqrt(math.pi/((1-beta)**2/L**2+1/T**2))
    return tot,true
for beta,L,T in ((0,1,2),(.5,1,2),(.9,1,2),(-.6,1,2),(1.5,1,1)):
    print(f"device speed {beta:4}: "+"; ".join(f"doors {D:g}: {test(beta,L,T,D)[0]:.4f}" for D in(20,2000))+f"; true {test(beta,L,T,20)[1]:.4f}")
# The cases above have zero total on every plane.  This one does not: a mass m = 1 moving at speed beta.
# Plane total M = gamma (1 - beta); planes felt in full from b^2/2D to 2D(1-beta)/(1+beta).
print("moving mass, doors at 1e5, distance 1 from the path: direct field sum / price_moving with equality")
from math import log,sqrt
for beta in (0,.5,.9,-.5):
    g=1/sqrt(1-beta*beta); D=1e5; M=g*(1-beta)
    u=np.linspace(-math.asinh(D*g*(1-beta))-1,math.asinh(D*g*(1-beta))+1,400001); X=np.sinh(u); s=X/(g*(1-beta)); ok=abs(s)<=D
    # rest frame: h_kk = 4 m (k.u)^2 / r', k.u = gamma (1-beta), r' = sqrt(gamma^2 (s - beta s)^2 + b^2)
    f=2*(g*(1-beta))**2/np.cosh(u)*np.cosh(u)/(g*(1-beta))*ok
    direct=np.sum((f[1:]+f[:-1])/2)*(u[1]-u[0]); print(f"  speed {beta}: {direct:.3f} / {2*M*log(2*D*(1-beta)/(1+beta)*2*D):.3f}")
