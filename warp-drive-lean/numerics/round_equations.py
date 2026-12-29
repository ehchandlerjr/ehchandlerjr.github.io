# Einstein equations used in Warp/StrongRound.lean, metric -h dt^2 + dl^2/h + r(l)^2 dOmega^2.  Both lines should print 0.
import sympy as S
t,l,th,ph=X=S.symbols('t l th ph'); h=S.Function('h')(l); r=S.Function('r')(l)
g=S.diag(-h,1/h,r**2,r**2*S.sin(th)**2); gi=g.inv(); R4=range(4)
G=[[[sum(gi[a,d]*(S.diff(g[d,b],X[c])+S.diff(g[d,c],X[b])-S.diff(g[b,c],X[d])) for d in R4)/2 for c in R4] for b in R4] for a in R4]
Ric=lambda b,c:sum(S.diff(G[a][b][c],X[a])-S.diff(G[a][b][a],X[c])+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for d in R4) for a in R4)
R0,R1,R2=Ric(0,0)/h,Ric(1,1)*h,Ric(2,2)/r**2   # orthonormal; differences equal Einstein tensor sums
print("radial: 8pi(rho+p)+2h r''/r =",S.simplify(R0+R1+2*h*r.diff(l,2)/r))
u=h/r**2; print("sideways: (r^4u')'+2-2r^2*8pi(rho+pt) =",S.simplify(S.diff(r**4*S.diff(u,l),l)+2-2*r**2*(R0+R2)))
