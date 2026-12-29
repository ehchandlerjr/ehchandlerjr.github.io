# Test of the 1971 "strong gravity" idea (one spin-2 particle, f2(1275), carries energy-momentum for all strongly interacting particles)
# against lattice QCD.  Strict version: the form factor A(t) is 1/(1 - t/m^2) for EVERY particle, m = 1.275 GeV.
# Published fits: pion monopoles 2307.11707 table III; proton dipoles 2310.08484 table III (alpha, Lambda in GeV; gluons, then quarks).
fits={'pion':(1,[(.546,1.129),(.481,1.262)]),'proton':(2,[(.501,1.262),(.510,1.477)])}; m=1.275
for name,(n,p) in fits.items():
    A=lambda q:sum(a/(1+q/L**2)**n for a,L in p)/sum(a for a,_ in p)
    print(name,"  slope at 0:",round(sum(n*a/L**2 for a,L in p)/sum(a for a,_ in p),2),"per GeV^2, idea says",round(1/m**2,2))
    for q in(.5,1,2): print(f"   -t={q}: lattice {A(q):.2f}, idea {1/(1+q/m**2):.2f}")
