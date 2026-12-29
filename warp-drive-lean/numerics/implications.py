# Every implication between conditions, for round, unchanging devices in weak gravity (first order).
# A Galois connection: sets of conditions <-> sets of devices.  A set of conditions forces another exactly
# when no device has the first without the second.  At first order all conditions are linear in the matter, so each
# case is a linear programme.  A check on a grid, not a proof.   G = c = 1, device radius 1, doors at the surface.
import numpy as np, itertools, sys, scipy.sparse as sp
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
import os; pi=np.pi
def build(n):
    h=1/n; r=(np.arange(n)+.5)*h; I=np.eye(n); Z=np.zeros((n,n)); pi=np.pi
    # unknowns: energy density rho_i at cell centres, radial pressure P_i at cell edges i = 0..n-1 (P = 0 at the surface)
    E=np.hstack([I,Z]); up=np.zeros((n,n)); up[np.arange(n-1),np.arange(1,n)]=1
    Pr=np.hstack([Z,(I+up)/2]); dP=np.hstack([Z,(up-I)/h]); Pt=Pr+(r/2)[:,None]*dP         # balance of forces
    vol=4*pi*((r+h/2)**3-(r-h/2)**3)/3
    m=np.tril(np.ones((n,n)),-1)@np.diag(vol)+np.diag(vol/2); m=np.hstack([m,Z])
    dPhi=4*pi*r[:,None]*(E+Pr); Phi=-(np.triu(np.ones((n,n)),1)+I/2)@dPhi*h
    u=m/r[:,None]; nu=Phi-u; M=np.hstack([vol,np.zeros(n)])[None]
    rays=[]
    for b in np.arange(0,n)*h:
        lo=np.sqrt(np.maximum((r-h/2)**2-b*b,0)); hi=np.sqrt(np.maximum((r+h/2)**2-b*b,0)); L=2*(hi-lo); c=1-np.minimum(b/r,1)**2
        rays.append(L@(E+c[:,None]*Pr+(1-c)[:,None]*Pt))
    C={ # name: rows that must all be >= 0
     'energy density >= 0':E,'mass inside >= 0':m,'total mass >= 0':M,
     'energy + radial pressure >= 0':E+Pr,'energy + sideways pressure >= 0':E+Pt,'energy + all pressures >= 0':E+Pr+2*Pt,
     'centre ray total >= 0':rays[0][None],'all ray totals >= 0':np.array(rays),
     'no fast clocks':-nu,'light never beats the ruler':-nu.sum(0)[None],'no head start':-(Phi-2*u).sum(0)[None]}
    return C
C=build(60); FINE={k:build(k) for k in (30,120)}; FINE[60]=C
K=list(C)
def worst(a,C=C):
    pre,goal=a; A=[-C[K[i]] for i in pre]; A=np.vstack(A) if A else None; best=0
    G=C[K[goal]]; rows=G if len(G)<=1 else G[np.unique(np.linspace(0,len(G)-1,12).astype(int))]
    for g in rows:
        s=np.abs(g).max() or 1
        z=linprog(g/s,A_ub=A,b_ub=None if A is None else np.zeros(len(A)),bounds=(-1,1),method='highs')
        best=min(best,z.fun)
    return best
def job(goal):
    found=[]; others=[i for i in range(len(K)) if i!=goal]; out=[]
    for k in range(0,4):
        for pre in itertools.combinations(others,k):
            if any(set(f)<=set(pre) for f in found): continue
            w=worst((pre,goal))
            if w>-1e-3: found.append(pre)
            elif w>-3e-2: out.append((pre,w))
    # a violation that shrinks as the grid gets finer may be an artefact of the grid
    out=[(f,w,[worst((f,goal),FINE[k]) for k in (30,60,120)]) for f,w in sorted(out,key=lambda x:(len(x[0]),-x[1]))[:4]]
    return goal,found,out
if __name__=='__main__':
    with ProcessPoolExecutor() as ex:
        for goal,found,out in ex.map(job,range(len(K))):
            print("\n"+K[goal]+"  is forced by:")
            for f in found: print("   ", " AND ".join(K[i] for i in f))
            for f,w,c in out: print("    close call:"," AND ".join(K[i] for i in f)," grids 30, 60, 120: %.3g, %.3g, %.3g"%tuple(c),"-> shrinking, undecided" if c[2]>.8*c[1] else "-> not forced")
