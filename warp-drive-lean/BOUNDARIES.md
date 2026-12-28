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
| Beyond-Horndeski theories | nothing found | Light rays can be defocused without the usual instability; full stability is debated | Literature, not checked here |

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
