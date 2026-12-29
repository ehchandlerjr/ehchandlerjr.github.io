# Networks of devices (Warp/Network.lean).  Not a proof.
import numpy as np, math
rng=np.random.default_rng(0)
# 1. min-plus powers on random networks: best speed of the network against its best device
bad=0
for _ in range(300):
    n=12; P=rng.uniform(0,10,(n,2)); d=np.hypot(*(P[:,None]-P[None]).T).T; w=d.copy(); k=1
    for _ in range(5):
        a,b=rng.choice(n,2,replace=False); q=rng.uniform(.2,1); w[a,b]=min(w[a,b],q*d[a,b]); k=min(k,q)
    for _ in range(4): w=np.min(w[:,:,None]+w[None],axis=1)          # min-plus square
    bad+=np.any(w<k*d-1e-9)
print("random networks faster than their best device:",bad,"of 300")
# 2. chains of massive devices, radius 100 m, head start 100 m each, one Jupiter mass
M,rho,G=1.41,100.,100.
one=2*rho*math.exp(G/4/M); lim=rho*math.exp(1+G/4/M)
print(f"one device at a door: {rho*(1+math.exp(G/2/M)):.3g} m, the limit for any chain (any_chain)")
print(f"one device midway: longest trip {one:.3g} m; bound for an evenly spaced chain {lim:.3g} m")
for L in (1e4,1e6,1e8):
    N=np.arange(1,int(lim/L)+2); f=np.array([0]+list(np.cumsum(np.log(N))))[1:]
    s=N*G-4*M*(N*math.log(L/rho)+f); i=s.argmax(); z=N[s>=0]
    print(f"  spacing {L:g} m: most saved {s[i]:.4g} m with {N[i]} devices; still ahead up to {(z.max()+1)*L:.3g} m")
