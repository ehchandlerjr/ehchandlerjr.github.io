# Strong-gravity checks for Warp/Static.lean.  Not a proof.  G = c = 1.
import sympy as S, numpy as np
r,th=S.symbols('r theta',positive=True); P=S.Function('P')(r); m=S.Function('m')(r); f=1-2*m/r; N=S.exp(P)*S.sqrt(f)
rho=S.diff(m,r)/(4*S.pi*r**2); pr=f*S.diff(P,r)/(4*S.pi*r)-rho
# sideways pressure from energy-momentum conservation
pt=pr+r/2*(S.diff(pr,r)+(rho+pr)*S.diff(N,r)/N)
lap=S.sqrt(f)/r**2*S.diff(r**2*S.sqrt(f)*S.diff(N,r),r)
print("round case, Laplacian of N - 4 pi N (rho + p1 + p2 + p3) =",S.simplify(lap-4*S.pi*N*(rho+pr+2*pt)))
# Is a non-negative total along the centre ray alone enough?  Take m = 0, g = exp(-P): time = 2 int g dr.
# Total null energy along that ray (affine) is -(1/2pi) int g'/r dr  (8 pi T_kk = R_kk).
x=(np.arange(400000)+.5)*1e-5*1.; d=x[1]-x[0]
g=1+.05*np.exp(-(x/.15)**2)-.03*np.exp(-((x-1)/.3)**2); gp=np.gradient(g,x)
print("centre ray: total null energy %.4f (positive), head start %.4f (positive)"%(-np.sum(gp/x)*d/2/np.pi,2*np.sum(1-g)*d))
