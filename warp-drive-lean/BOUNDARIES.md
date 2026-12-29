# Where impossible stops

Each row is a dial. One side is ruled out. The other side is **not ruled out by what we have**, which
is not the same as possible.

| Dial | Ruled out | Not ruled out | Basis |
|---|---|---|---|
| Effect outside the bubble | Exactly none, ordinary matter | Some pull outside | Known (positive mass theorem) |
| Speed of a bubble with ordinary mass | See the curve below | Slower than the curve: **works** | Numerical, one family of shells |
| Faster than outside light, Einstein's gravity | If no light ray ever sees negative energy (plus technical conditions) | If some do | Known (Olum; Gao and Wald) |
| One extra field (scalar-tensor), coupling `ω` | `ω ≥ -3/2`, positive field, ordinary matter: no light ray is defocused in the rescaled metric | `ω < -3/2`, where the field itself has negative energy; or `φ` reaching zero | `scalarTensor_boundary`, proved from the field equation |
| Twisting spacetime (Einstein-Cartan) | Below about 10^32 K | Above it | `torsion_boundary` proves the crossing point; the formulas for spin and hot matter are assumed |
| Any theory with the reshaping symmetry, one space dimension: its number `a` | `a < 0`: an infinite battery. `a = 0`: no negative energy at all | `a > 0`: negative energy unavoidable, with an exact limit | `Theory.number_nonneg`, `nonneg_of_zero`, `exists_negative`, `limit`, proved |
| How long a bubble's deepest negative energy lasts, any shape (`C`: the theory's strength) | Longer than about `C^(1/4) √(Planck length × R / v)`: for 100 m and one known field, 2e-16 m of light travel | Shorter flickers, or a theory with far larger `C` | `duration_allowed`, proved from an assumed limit |
| Quantum negative energy | Walls thicker than about 100 Planck lengths (times speed over c), for the Alcubierre shape | Thinner walls | Known estimate (Pfenning and Ford) |
| Extra dimension, our space a sheet in it (gravity signals only) | Compact object: sheet level in every direction far away, static, flat larger space, no negative energy | **Shortcuts proved to exist** past a straight wall of matter, or wherever energy is positive everywhere | `fold_shortcut`, `shortcut_of_positive_energy`, `flat_of_rayEnergy_nonneg` |
| Extra dimension, size against trip length | Nothing | The saving is tiny but not zero for trips much longer than the dimension's curvature length | Rough estimate |
| One extra field with energy law `P(X)` | Waves without runaway growth | Waves with it | `ghostfree_not_enough`; short algebra from standard formulas |
| Several extra fields | nothing general | Stable negative energy exists if the background has a preferred direction and some waves outrun light | Literature (Dubovsky and others, hep-th/0512260) |
| Quantum fields with Einstein's gravity | Time machines, and wormholes between separate universes, if a conjectured energy condition holds | **Faster-than-light signals: the authors say more is needed to exclude them** | Literature (Graham and Olum, 0705.3193, section IV D) |
| Galileons with Einstein's gravity | Stable, static, round wormholes | Negative energy itself: possible without obvious sickness | Literature (Rubakov, 1601.06566) |
| Beyond-Horndeski theories | nothing found | Light rays can be defocused without the usual instability; full stability is debated | Literature (Mironov, Rubakov and Volkova, 1812.07022, who say their stability check is incomplete) |

## The first "yes": shortcuts through an extra dimension

Suppose our space is a thin sheet in a larger space. Light and matter are stuck to the sheet, and
gravity is not. Energy on the sheet bends it. A bent sheet has a straight line beneath it, shorter than
any path along it.

**Proved** (`Warp/ExtraDimension.lean`): if every light ray on the sheet sees positive energy, then
every two different points have such a shortcut. A straight wall of matter also works (`fold_shortcut`): it
gives a shortcut between any two points at different depths, though its energy fades away on both sides.
Nothing goes faster than light in the larger space. In four
dimensions positive energy blocks shortcuts; here it creates them. `bowl_shortcut` is an explicit
example, and `numerics/sheet_shortcut.py` finds savings of up to 30% for strongly bent bowls.

The idea is not new: Ishihara (gr-qc/0007070) argued it locally for general sheets, and Caldwell and
Langlois (gr-qc/0103070) measured it for expanding universes.

**What it does not give:**

- **You cannot ride it.** In these models people and light are stuck to the sheet. Only gravity takes
  the shortcut. It is a faster message, not a faster ship.
- **A compact object does not work in this setting.** If the sheet settles to one level in every
  direction, it is level everywhere (`flat_of_rayEnergy_nonneg`). A wall has to go on forever. Isolated
  objects need a curved larger space, where only Ishihara's local argument is available.
- **The matter is unusual.** To stay still it must pull sideways: tension equal to 2/3 of its energy
  density for an even bend, and equal to all of it for a wall. Its energy is positive for all observers,
  but it is not dust or gas, and it breaks the "strong" energy condition.
- **The larger space is assumed**, and so is the standard rule linking bending to energy. Extra
  dimensions that are flat and compact give no shortcut (gr-qc/0103070); bending or warping is needed.
- **The effect is tiny.** Gravity has been tested down to 0.052 mm with no sign of one (2002.11761).
  At that scale, even at the edge of collapse into a black hole, the saving is very roughly
  `(curvature length / length of trip)²`: at most a few parts in a billion for a metre.

## Negative energy without assuming quantum mechanics

Faster than light in four dimensions needs negative energy, so the question is how much any theory can
have. `Warp/NegativeEnergy.lean` starts with nothing and adds one thing at a time. There is no Hilbert
space, operator, Hamiltonian, commutator or Planck's constant anywhere in it.

| Added | What follows |
|---|---|
| States can be mixed; energy respects mixing | If the vacuum is a mixture containing every other state, and energy averages zero in it, negative energy is **unavoidable** (`negative_unavoidable`) |
| States can be resized | A limit on energy averaged over a time `τ` can only have the form `-C / τ^d` (`floor_scales`) |
| One space dimension, energy moving one way, the timing of a state can be reshaped, no infinite battery | **One number `a` decides everything**, as below |

- `a` cannot be negative.
- If `a = 0`, energy is nowhere negative. This is the classical case.
- If `a > 0`, negative energy is unavoidable, and its exact limit is `-(a/2) ∫ g'²/g` for every weight `g`.
- For every `a ≥ 0` such a theory exists (`theory_exists`).

The total energy is not assumed positive. That follows from having any lower limit at all.

In quantum theory `a = c ħ / 24π`, where `c` counts the kinds of field. The limit is then the known one
(Flanagan, gr-qc/9706006; Fewster and Hollands, math-ph/0412028). What is done here is to remove the
quantum assumptions. We have not found that written down elsewhere, after a short search.

**In four dimensions the symmetry is much smaller**, so `C` is not fixed by this argument. It is an open
dial. For known fields it is finite along the path of a slower-than-light observer. **Along a light ray
there is no such limit** (Fewster and Roman, gr-qc/0209036). That matters, because shortcuts are decided by light
rays. It is one reason the quantum question is still open.

**Against the bubble's price.** Any bubble of the kind in `negativeEnergy_bubble` must somewhere have
negative energy density of at least `v² r³ / (32π R⁵)` (`density_needed`). For 100 m at light speed that
is about 10^21 kg per cubic metre. One known field can hold that for only 6e-25 seconds. To hold it for the
time light takes to cross the bubble would take about 10^71 kinds of field. This assumes gravity responds
to the average energy, and that flat-space limits hold over such short times.

## Which theories are still credible

In 2017 gravitational waves and light from the same event arrived within about two seconds after 130
million years, so gravity and light travel at the same speed to about 1 part in 10^15.

| Family | Status | Helps with shortcuts? |
|---|---|---|
| Einstein | Passes | No, without negative energy |
| `f(R)`, simple scalar-tensor | Passes if tuned to hide in the solar system | No, while the field stays healthy |
| Horndeski and DHOST with varying gravity speed | Mostly ruled out as dark energy by the 2017 event | Not needed further |
| Horndeski and DHOST with gravity at light speed | Allowed | Negative energy possible; no stable shortcut known to us |
| Einstein-Aether | Severely restricted by the 2017 event (1710.06394) | Not checked |
| Twisting spacetime (Einstein-Cartan) | Passes; differs only at extreme density | Only where the theory is not trusted |
| Warped extra dimension (Randall-Sundrum) | Allowed if its curvature length is below roughly 0.05 mm | **Gravity signals only**, by a tiny amount |
| Quantum fields with Einstein's gravity | Our best current physics | Open. Microscopic wormholes appear allowed; human-size ones need an invented dark sector (2008.06618). Both are slower than going around |

## Notes

**Scalar-tensor.** Rescaling the metric does not move light cones, so a faster-than-light path in one
metric is one in the other. In the rescaled metric light rays see
`matter/φ + (ω + 3/2)(slope/φ)²`. This includes `f(R)` gravity (`ω = 0`), so for `φ > 0` it has no
advantage over Einstein here. Applying the known no-shortcut theorem to the rescaled metric also needs
its technical conditions; that step is not in Lean.

**Twist.** 8e31 K is about 0.6 of the Planck temperature, and the density there exceeds the Planck
density. The theory is not trusted there, so this marks where the argument runs out, not a recipe.
It assumes 100 kinds of particle and the coefficient `1/32` used by Poplawski; other treatments
differ. Ordinary heat does not help: it adds positive energy.

## The speed curve

`numerics/warp_shell.py`: a static shell between radii `R/2` and `R`, held up by sideways stress, with
the bubble's shift switched on inside. Tested against all observers (null and dominant energy
conditions). Relative rounding tolerance 1e-8. A finer grid gives the same limits within 3%.

| `2GM/Rc²` | Highest shift (fraction of c) | Fastest light inside, outside light = 1 |
|---|---|---|
| 0.01 | 0.00035 | 0.994 |
| 0.1 | 0.0039 | 0.935 |
| 0.333 | 0.017 | 0.769 |
| 0.5 | 0.027 | 0.630 |
| 0.7 | 0.024 | 0.405 |

- At 0.333 this agrees with the published shell (arXiv 2405.02709), which reports 0.02 with a
  different profile. For a 20 m radius that is 2.4 Jupiter masses.
- The curve belongs to this family of shells. Better shapes may do better.
- The mass slows light more than the bubble speeds it up, so light inside is always slower than light
  outside. It is not a shortcut.
- Shells like this do not show how to speed up or slow down. Inside, the shift can be
  removed by resetting clocks, so what it does for a passenger is debated (see arXiv 2602.16495).
