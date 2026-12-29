# Room left for an extra force, relative to gravity, and the "special substance" bound (Nuclear/HiddenForce.lean).
import math
G=6.674e-11; g=9.81
eta=1.5e-15+2*math.hypot(2.3,1.5)*1e-15; q=eta/(1.00105-1.00026)      # MICROSCOPE 2209.15487; charges from 1712.00483
print(f"force on nucleon number, range beyond the Earth's radius: at most {q:.1e} of gravity")
print(f"atomic size: 1.6e23 of gravity = {1.6e23*G*(1.6726e-27)**2/(8.988e9*1.602e-19**2):.0e} of the electric force between protons")
m=.223; r=(3*m/(4*math.pi*11340))**(1/3); M=1000.                       # 223 g as dense as lead lifts 1 tonne
def report(name,q,pull):
    p=M/m*g/pull; s=p*p/q; P=3*G*m*m*s/(8*math.pi*r**4)
    print(f"{name}: must act on ordinary matter {p:.1e} x gravity, so on itself {s:.1e} x gravity; pressure {P:.0e} Pa = {P/3.6e11:.0e} x Earth's centre")
report("long range",q,g)
report("range 1 m, ordinary limit 1e-3",1e-3,2*math.pi*G*2700*1.)
