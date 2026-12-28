# Where impossible stops

Each row is a dial. One side is ruled out. The other side is **not ruled out by what we have**, which
is not the same as possible.

| Dial | Ruled out | Not ruled out | Basis |
|---|---|---|---|
| Effect outside the bubble | Exactly none, ordinary matter | Some pull outside | Known (positive mass theorem) |
| Speed of a bubble with ordinary mass | See the curve below | Slower than the curve: **works** | Numerical, one family of shells |
| Faster than outside light, Einstein's gravity | If no light ray ever sees negative energy (plus technical conditions) | If some do | Known (Olum; Gao and Wald) |
| One extra field (scalar-tensor), coupling `ω` | `ω ≥ -3/2`: every light ray is focused | `ω < -3/2`, where the field itself has negative energy; or `φ` reaching zero | `scalarTensor_boundary`, proved |
| Twisting spacetime (Einstein-Cartan) | Below about 8e31 K | Above it | `torsion_boundary`, proved; number computed for a hot plasma |
| Quantum negative energy | Walls thicker than about 100 Planck lengths (times speed over c), for the Alcubierre shape | Thinner walls | Known estimate (Pfenning and Ford) |
| Extra dimension, our space a sheet in it | Sheet flat far away, static, flat larger space, no negative energy: no shortcut | **Shortcuts proved to exist** when every light ray sees positive energy | `shortcut_of_positive_energy`, `flat_of_rayEnergy_nonneg`, proved |
| Extra dimension, size against trip length | Trips much longer than the extra dimension: saving is negligible (see below) | Trips as short as the extra dimension, below about 0.05 mm | Estimate |
| One extra field with energy law `P(X)` | Waves with neither ghosts nor runaway growth | Unhealthy waves | `healthy_field_focuses`, `ghostfree_not_enough`, proved |
| Galileons (extra field with second derivatives in its law) | Stable, static, round wormholes | Negative energy itself: possible without obvious sickness | Literature (Rubakov, 1601.06566) |
| Beyond-Horndeski theories | nothing found | Light rays can be defocused without the usual instability; full stability is debated | Literature (Mironov, Rubakov and Volkova, 1812.07022, who say their stability check is incomplete) |

## The first "yes": shortcuts through an extra dimension

Suppose our space is a thin sheet in a larger space. Light and matter are stuck to the sheet, and
gravity is not. Energy on the sheet bends it. A bent sheet has a straight line beneath it, shorter than
any path along it.

**Proved** (`Warp/ExtraDimension.lean`): if every light ray on the sheet sees positive energy, then
every two different points have such a shortcut. Nothing goes faster than light locally. In four
dimensions positive energy blocks shortcuts; here it creates them. `bowl_shortcut` is an explicit
example, and `numerics/sheet_shortcut.py` finds savings of up to 30% for strongly bent bowls.

The idea is not new: Ishihara (gr-qc/0007070) argued it locally for general sheets, and Caldwell and
Langlois (gr-qc/0103070) measured it for expanding universes.

**What it does not give:**

- **You cannot ride it.** In these models people and light are stuck to the sheet. Only gravity takes
  the shortcut. It is a faster message, not a faster ship.
- **It is not a device in this setting.** If the sheet is flat far away it must be flat everywhere
  (`flat_of_rayEnergy_nonneg`). Isolated objects need a curved larger space, where only Ishihara's
  local argument is available.
- **The matter is unusual.** To stay still in this setting it must pull sideways strongly (for an even
  bend, tension equal to 2/3 of its energy density). It has positive energy for all observers, but it
  is not dust or gas.
- **The larger space is assumed.** Nobody has seen an extra dimension.
- **The effect is tiny.** Gravity tests reach about 0.05 mm without finding one (2002.11761). With
  that size, and as much energy as a region can hold before it collapses, the estimated saving is
  about `(size of dimension / length of trip)² / 100`: 3 parts in 10^11 for a metre.

## Which theories are still credible

In 2017 gravitational waves and light from the same event arrived within about two seconds after 130
million years, so gravity and light travel at the same speed to about 1 part in 10^15.

| Family | Status | Helps with shortcuts? |
|---|---|---|
| Einstein | Passes | No, without negative energy |
| `f(R)`, simple scalar-tensor | Passes if tuned to hide in the solar system | No, while the field stays healthy |
| Horndeski and DHOST with varying gravity speed | Mostly ruled out as dark energy by the 2017 event | Not needed further |
| Horndeski and DHOST with gravity at light speed | Allowed | Negative energy possible; no stable shortcut known to us |
| Einstein-Aether, Horava, TeVeS | Severely restricted by the 2017 event | Not checked |
| Twisting spacetime (Einstein-Cartan) | Passes; differs only at extreme density | Only where the theory is not trusted |
| Extra dimension (Randall-Sundrum) | Allowed if smaller than about 0.05 mm | **Yes, for gravity, by a tiny amount** |
| Quantum fields with Einstein's gravity | Our best current physics | Wormholes yes, but slower than going around (2008.06618). Shortcuts are excluded if a conjectured energy condition holds (0705.3193) |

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
