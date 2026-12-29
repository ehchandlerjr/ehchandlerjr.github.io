# Checks for Warp/HeadStart.lean.  Not a proof.  G = c = 1, lengths in metres.
import sympy as S, numpy as np, math
# 1. geometry, exactly: Einstein tensor of -e^(2P) f dt^2 + dr^2/f + r^2 dOmega, f = 1 - 2m/r
t,r,th,ph=S.symbols('t r theta phi',positive=True); P=S.Function('P')(r); m=S.Function('m')(r)
f=1-2*m/r; X=[t,r,th,ph]; g=S.diag(-S.exp(2*P)*f,1/f,r**2,r**2*S.sin(th)**2); gi=g.inv()
Ga=[[[S.simplify(sum(gi[a,d]*(S.diff(g[d,b],X[c])+S.diff(g[d,c],X[b])-S.diff(g[b,c],X[d])) for d in range(4))/2) for c in range(4)] for b in range(4)] for a in range(4)]
def Ric(b,c): return sum(S.diff(Ga[a][b][c],X[a])-S.diff(Ga[a][b][a],X[c])+sum(Ga[a][a][d]*Ga[d][b][c]-Ga[a][c][d]*Ga[d][b][a] for d in range(4)) for a in range(4))
null=S.simplify(Ric(0,0)/(S.exp(2*P)*f)+Ric(1,1)*f)   # R_kk for unit-energy radial light = 8 pi (rho + p)
print("8 pi (rho + p) - 2 f P'/r =",S.simplify(null-2*f*S.diff(P,r)/r))
R=S.simplify(sum(gi[a,a]*Ric(a,a) for a in range(4)))
print("8 pi rho - 2 m'/r^2 =",S.simplify(Ric(0,0)/(S.exp(2*P)*f)+R/2-2*S.diff(m,r)/r**2))
# 2. ledger on random devices, weak to strong
rng=np.random.default_rng(1); D=3.; n=200001; x=np.linspace(0,D,n)[1:]; dx=D/(n-1)
I=lambda y:np.sum((y[1:]+y[:-1])/2)*dx
bump=lambda c,w:np.where(abs(x-c)<w,np.cos(np.pi*(x-c)/2/w)**4,0)
worst=9;strong=0
for k in range(400):
    a=10**rng.uniform(-3,.7); N=sum(a*rng.normal()*bump(rng.uniform(.3,.8),rng.uniform(.05,.2)) for _ in range(3))
    q=N/x; c=np.concatenate([[0],np.cumsum((q[1:]+q[:-1])/2)*dx]); Phi=c-c[-1]
    mm=np.concatenate([[0],np.cumsum(rng.normal()*.15*x[1:]**2*bump(.6,.3)[1:]+rng.normal()*.3*bump(.8,.15)[1:])*dx]); u=2*mm/x
    if u.max()>=.98: continue
    A=2*I(1-np.exp(-Phi)/(1-u)); gap=-A/2-I(u)-I(N); worst=min(worst,gap); strong=max(strong,u.max(),abs(Phi).max())
print(f"smallest margin on random devices: {worst:.2e} (never negative beyond rounding); largest field {strong:.1f}")
print("no mass, only negative pressure: head start / (2 x negative energy)")
for a in (1e-3,1e-2,.1,1,5):
    N=-a*bump(.6,.3); q=N/x; c=np.concatenate([[0],np.cumsum((q[1:]+q[:-1])/2)*dx]); Phi=c-c[-1]
    A=2*I(1-np.exp(-Phi)); print(f"  strength {a:g}: head start {A:.4g}, ratio {A/(-2*I(N)):.4f}")
# 3. sizes
J=1.41; kg=1.3466e27
print("round device, 100 m head start, no net cost from mass: %.0f m = %.0f Jupiter masses = %.1e kg"%(50,50/J,50*kg))
for M in (.00443,.141,1.41):
    for d in (3.84e8,1.5e11,9.46e15): print(f"  M = {M/J:.3g} Jupiter, doors at {d:.2g} m, any head start left at all: > {2*M*math.log(d/100)/J:.3g} Jupiter masses")
print("any shape, weak gravity, R = 100 m, head start 1 m, M = 0: negative energy in metres and Jupiter masses")
for w in (10,1,1e-3,1e-10,1.6e-35): e=1/4/math.log(100/w); print(f"  width {w:g} m: {e:.3g} m = {e/J:.2g}")
