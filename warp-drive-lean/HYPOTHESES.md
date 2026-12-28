# Hypothesis log

Evidence levels: **exact** = proved equivalent to the conclusion; **counterexample** = proved to
fail without it; **used** = the proof uses it, necessity unknown; **by hand** = not in Lean.

## Background, below level 0

Lean's type theory itself. Beyond that, the theorems in levels 0 to 2 use no axioms, except:
the integer arithmetic in two worked examples (`drift_is_still`, `stations_relabel`), and
`Conformal.lean`, which uses Mathlib's ordered fields.

## Level 0: `Foundation.lean`

| Input | Status |
|---|---|
| A type `D` of designs; types `Goal d`, `Phys d` | Parameters. |

Removed after the first draft, because they were hidden assumptions:
- designs split into geometry and contents;
- acceptability of contents can be judged without the geometry (false for energy conditions);
- goal and acceptability are yes/no.

## Level 1: `Causal.lean`

| Input | What it buys | Evidence |
|---|---|---|
| A relation "can influence" | Lets the question be asked | Parameter |
| A second relation to compare with | "Faster" has a meaning | Definition; `Beats` is a comparison |
| An identification of events between the two worlds | Same | Parameter. Counterexamples to leaving it implicit: `drift_fakes_speedup`, `clock_setting_fakes_speedup` |
| A class `Adm` of admissible identifications | Makes the claim independent of labels | **Eliminated**: theorems describe the exact set `Beats r b` of identifications; any `Adm` can be chosen afterwards (`robustlyBeats_iff_subset`, `beats_relabel`) |
| Transitivity of the comparison | No local speed-up implies no global one | **exact**: `local_to_global_iff_trans` |
| Excluded middle | Speed-up is the same as "fails to carry influence to influence" | used, as an explicit hypothesis: `beats_iff_not_preserves` |
| Double-negation elimination | "Does not beat" gives "within" | used: `within_of_not_beats` |

Not assumed: reflexivity, no time loops, dimension, topology.

## Level 2: `Cones.lean`, `Conformal.lean`

| Input | What it buys | Evidence |
|---|---|---|
| Directions `T x`, paths with positions and velocities | Influence comes from motion | Parameters |
| A condition `C x` on directions | Light cones | Parameter |
| Both worlds share events, directions and paths (`f = id`) | "Speed-up requires tipped cones" can be stated | Only for that corollary; the general form `beats_iff_unmatched_path` is **exact** and allows two unrelated worlds |
| `Ω > 0` | Rescaling preserves cones | used |

Not assumed: smoothness, linear directions, convex cones, `vel` being the derivative of `pos`.
Not included: time orientation.

## Level 6: flat slices, unit lapse (not yet compiled)

| Hypothesis | Evidence |
|---|---|
| Falloff of the shift | counterexample `β = x` (drafted in Lean, not yet compiled) |
| Unit lapse, for total energy | by hand: a curl-free shift with `N` large where the divergence term is negative |
| Unit lapse, for the sign at each point | not needed (drafted, not yet compiled) |
| Flat slices | by hand: positively curved slices with zero shift have `ρ > 0` |
| `C²` | used; `C¹` is probably enough |

## Generalizations of the handoff's own steps

- Layer 1: `CommRing` weakened to `NonUnitalNonAssocRing` (compiled).
- Layer 2: commutativity removed (compiled).
