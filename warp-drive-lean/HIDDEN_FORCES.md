# How much room is left for a new force?

A new force is an addition to known physics; quantum chromodynamics would not have to be wrong. No experiment can show that such a force is exactly zero. Experiments can say how strong it may still be at each range.

| Range of the force | Largest strength allowed | Source |
|---|---|---|
| Thousands of km and more, acting on the number of protons and neutrons | about 10⁻¹¹ of gravity | MICROSCOPE satellite, 2209.15487, with charges from 1712.00483 |
| 1 mm to 1 m, any force like gravity | about 10⁻³ of gravity | Quoted in 2102.00022 and astro-ph/0309411 |
| 0.04 mm | as strong as gravity | 2002.11761 |
| 0.1 nm, the size of an atom | about 10²³ times gravity, still only 10⁻¹³ of the electric force | 1712.02984 |

**So the open room is at short range.** Below the width of a hair a new force could be far stronger than gravity without having been seen. It would still be tiny next to the electric forces that run chemistry.
Fischbach's 1986 force, about 1% of gravity over a few hundred metres, is excluded.

## Could one substance be special?

Suppose the new force hardly touches ordinary matter, but element 115 carries a huge charge for it. `Nuclear/HiddenForce.lean` shows the price (`special_substance`):

> If ordinary matter acts on itself with strength at most `q`, and the special substance acts on ordinary matter with strength `p`, then it acts on itself with strength at least `p² / q`.

Example (`numerics/hidden_force.py`): 223 g of the substance lifts one tonne by pushing on the whole Earth. Then it must act on itself about 2 × 10¹⁸ times more strongly than gravity, and the pressure inside the lump is some 30 times that at the centre of the Earth.
It would crush itself or fly apart. With a range of 1 m the pressure is far higher still.

**What this assumes:** forces that add up, carried by fields that all attract or all repel like charges, and a strength that does not depend on the surroundings.

**The ways out:**

- One field that attracts and one that repels, balanced so that ordinary matter feels nothing (`way_out`). It is possible on paper, but the balance must hold for every material tested, to about one part in 10¹¹.
- A force that hides in dense matter ("screening"). Such theories are studied seriously and are not covered here.

## Put in by hand

| Hypothesis | Evidence |
|---|---|
| The experimental limits | published; the 0.04 mm to 1 m limits are for forces like gravity, not for every kind |
| Limit of 10⁻¹¹ | our arithmetic from the final MICROSCOPE result at about 95% confidence; the first result gave the same size |
| Lump as dense as lead, round | an assumption; it hardly matters |
