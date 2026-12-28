# Numerical check, not a proof. Needs: pip install jax numpy. Units: G = c = 1, outer radius 1.
# Static shell, p_r = 0, smooth density bump on [1/2,1] (R2=1), tangential stress holds it up.
# Add g_tx = eps*S(r), S=1 inside, 0 outside, changing only where density is well above 0.
import jax, jax.numpy as J, numpy as np, sys
jax.config.update("jax_enable_x64",True)
xg,wg=np.polynomial.legendre.leggauss(24); xg=(xg+1)/2; wg=wg/2
R1=.5
def mass(r,M):   # r in R; density ~ (s(1-s))^3 / r^2
    s=J.clip((r-R1)/(1-R1),0,1); return M*s**4*(35-84*s+70*s**2-20*s**3)
def aof(r,M):    # a(r), outside = Schwarzschild
    lo=J.clip(r,R1,1.); q=lo+(1-lo)*xg; m=mass(q,M)
    inner=.5*J.log(1-2*M)-J.sum(wg*(1-lo)*m/(q*(q-2*m)))
    return J.where(r<1,inner,.5*J.log(1-2*M/J.maximum(r,1.)))
def step(r):
    s=J.clip((r-.55)/.4,0,1); return 1-s**3*(10-15*s+6*s*s)
def metric(X,M,e):
    x=X[1:]; r=J.sqrt(x@x); b=1/(1-2*mass(r,M)/r)-1
    g=J.zeros((4,4)).at[1:,1:].set(J.eye(3)+b*J.outer(x,x)/r**2)
    c=e*step(r)
    return g.at[0,0].set(-J.exp(2*aof(r,M))).at[0,1].set(c).at[1,0].set(c)
def Ein(X,M,e):
    g=metric(X,M,e); gi=J.linalg.inv(g)
    def Ga(X):
        g=metric(X,M,e); d=jax.jacfwd(metric)(X,M,e); 
        return .5*J.einsum('ad,dmk->amk',J.linalg.inv(g),d+J.swapaxes(d,1,2)-J.transpose(d,(2,0,1)))
    G=Ga(X); dG=jax.jacfwd(Ga)(X)
    Ri=J.einsum('amka->mk',dG)-J.einsum('amak->mk',dG)+J.einsum('aad,dmk->mk',G,G)-J.einsum('akd,dma->mk',G,G)
    E=Ri-.5*g*J.sum(gi*Ri); L=J.linalg.cholesky(g[1:,1:]+0*g[1:,1:])
    # orthonormal frame: normal n plus triad
    ti=J.linalg.inv(L).T; gi3=J.linalg.inv(g[1:,1:]); sh=gi3@g[0,1:]; N=J.sqrt(g[0,1:]@sh-g[0,0])
    F=J.zeros((4,4)).at[:,0].set(J.concatenate([J.array([1.]),-sh])/N).at[1:,1:].set(ti)
    return F.T@E@F
EE=jax.jit(jax.vmap(Ein,(0,None,None)))
rs=np.linspace(.505,.995,50); th=np.linspace(0,np.pi,13)
P=np.array([[0,r*np.cos(t),r*np.sin(t),0] for r in rs for t in th])
eta=np.diag([-1.,1,1,1])
def margins(T):
    # NEC: exists l with T + l*eta >= 0 ; DEC: type I with rho >= |p|
    s=np.abs(T).max((1,2))+1e-300; T=T/s[:,None,None]
    lo=np.full(len(T),-3.);hi=-lo; f=lambda l:np.linalg.eigvalsh(T+l[:,None,None]*eta)[:,0]
    for _ in range(45):
        a=lo+(hi-lo)*.382;b=lo+(hi-lo)*.618; w=f(a)<f(b); lo=np.where(w,a,lo);hi=np.where(w,hi,b)
    nec=f((lo+hi)/2)
    w,v=np.linalg.eig(eta@T); im=np.abs(w.imag).max(1); w=w.real; v=v.real
    nn=np.einsum('nai,ab,nbi->ni',v,eta,v); k=nn.argmin(1); I=np.arange(len(T)); rho=-w[I,k]
    p=np.abs(np.where(np.arange(4)[None]==k[:,None],0,w)).max(1)
    return nec, np.where(im>1e-7,-1,rho-p)
def ok(M,e): a,b=margins(np.array(EE(P,M,e))); return a.min()>-1e-8,b.min()>-1e-8
if __name__=="__main__":
    T=np.array(EE(P,.15,0.)); r=P[:,1:]; rr=np.linalg.norm(r,axis=1); s=(rr-.5)/.5; rho=.15*(140*s**3*(1-s)**3)/.5/rr**2*2
    m=np.array([float(mass(q,.15)) for q in rr])
    print("static check: |rho err|",np.abs(T[:,0,0]-rho).max()," trace check p_t",np.abs((T[:,1,1]+T[:,2,2]+T[:,3,3])/2-rho*m/(2*(rr-2*m))).max(),"max rho",rho.max())
    print(" 2M/R  clock A  eps_NEC  v_NEC   eps_DEC  v_DEC   c-A(light deficit)")
    for C in (.01,.03,.1,.2,.333,.5,.6,.7,.78):
        M=C/2; A=float(J.exp(aof(.4,M))); out=[]
        for j in (0,1):
            lo,hi=0.,1.
            if not ok(M,0.)[j]: out+=[-1]; continue
            for _ in range(16):
                mid=(lo+hi)/2; lo,hi=(mid,hi) if ok(M,mid)[j] else (lo,mid)
            out+=[lo]
        n,d=out
        fast=lambda e:np.sqrt(A*A+e*e)+e   # fastest light one way inside, outside units
        print(f"{C:5.3f} {A:7.4f} {n:8.5f} {n/A:8.5f} {d:8.5f} {d/A:8.5f}  fastest light inside {fast(max(n,d)):.4f}")
