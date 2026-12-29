# Can any equilibrium model explain a set of adsorption data?  (Thermo/Adsorb.lean, some_model_iff)  Made-up data only.
# Input: ln(activity) and uptake, one column per species.  Output: the smallest relative error in the uptakes that would let
# SOME free energy explain every point.  Zero means the data are already consistent.
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
def least_error(mu,n):
    N,k=n.shape; nv=N*k+N+1; a,b=[z.ravel() for z in np.meshgrid(range(N),range(N),indexing='ij')]; o=a!=b; a,b=a[o],b[o]; m=len(a); R=np.arange(m)
    rows=[R,R]; cols=[N*k+a,N*k+b]; val=[np.ones(m),-np.ones(m)]            # T_a - T_b + mu_a.(n_b - n_a) <= 0
    for i in range(k): rows+=[R,R]; cols+=[b*k+i,a*k+i]; val+=[mu[a,i],-mu[a,i]]
    A=sp.csr_matrix((np.concatenate(val),(np.concatenate(rows),np.concatenate(cols))),(m,nv))
    I=sp.eye(N*k); Z=sp.csr_matrix((N*k,N)); e=sp.csr_matrix(-n.ravel()[:,None])
    A=sp.vstack([A,sp.hstack([I,Z,e]),sp.hstack([-I,Z,e])]); u=np.concatenate([np.zeros(m),n.ravel(),-n.ravel()])
    c=np.zeros(nv); c[-1]=1
    return linprog(c,A_ub=A,b_ub=u,bounds=[(0,None)]*(N*k)+[(None,None)]*N+[(0,None)],method='highs').x[-1]
rng=np.random.default_rng(2)
def lang(c,K,q): return sum(qs*(k*c)/(1+(k*c).sum(1))[:,None] for k,qs in zip(K,q))
def power(c,K,p): z=(K*c)**p; return z/(1+z.sum(1))[:,None]
K1,K2=np.array([5,1.]),np.array([.1,3.]); grid=lambda h,m:np.stack(np.meshgrid(*[np.linspace(-h,h,m)]*2),-1).reshape(-1,2)
print("smallest error that makes the data consistent; 49 mixtures of two ions on a grid, ln(activity) within +- h")
for h in (3,1,.3):
    mu=grid(h,7); c=np.exp(mu); two=lang(c,[K1,K2],[1.,.5]); lag=two.copy(); lag[::2]*=.7
    out={"two site types":two,"power law, one exponent":power(c,K1,np.array([.6,.6])),"power law, exponents 0.5 and 1":power(c,K1,np.array([.5,1.])),
         "half the points stopped early (30% low)":lag,"two site types with 2% noise":two*(1+.02*rng.normal(size=two.shape))}
    print(f" h = {h}"); [print(f"   {k}: {least_error(mu,v):.2%}") for k,v in out.items()]
