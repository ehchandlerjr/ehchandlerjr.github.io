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
| A class `Adm` of admissible identifications | Makes the claim independent of labels | **Still an open choice.** Results can be stated as the set `Beats r b` and `Adm` chosen later, but that postpones the choice, it does not remove it. `robustlyBeats_iff_subset` only unfolds the definition, and an empty `Adm` makes `RobustlyBeats` trivially true |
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
Time orientation is a further input: `futureCone`. The unoriented `cone` must not be used for
motion, because it allows travel into the past (found in review).

## Level 6: flat slices, unit lapse

Compiled, except Theorem 2 itself, which is stated with `sorry`. Results marked (T2) are proved
as implications from Theorem 2.

| Hypothesis | Evidence |
|---|---|
| Falloff of the shift | counterexample: `expansion_positive` (`β = x` has `ρ > 0` everywhere) |
| Unit lapse, for total energy | by hand: a curl-free shift with `N` large where the divergence term is negative |
| Unit lapse, for "`ρ ≥ 0` implies `ρ = 0`" | not needed: `density_zero_any_lapse_of_theorem2` (T2), any `N` that is never zero |
| Flat slices | by hand: positively curved slices with zero shift have `ρ > 0` |
| One shift direction (Theorem 1) | counterexample: `expansion_positive` |
| `κ > 0` | used, only for signs |
| `C²` | used; `C¹` is probably enough |

Theorem 1 needs only that the partial derivatives exist. The hypotheses of Theorems 1 and 2 are
met by an explicit smooth bubble whose energy density is negative somewhere
(`bubble_exists_negative`). For "`ρ ≥ 0` implies `ρ = 0`", only flat space is shown to qualify.

## Generalizations of the handoff's own steps

- Layer 1: `CommRing` weakened to `NonUnitalNonAssocRing` (compiled).
- Layer 2: commutativity removed (compiled).

## Known limits (from the literature review, `REVIEW.md`)

- The energy results of level 6 are known; the target theorems were chosen in advance.
- Levels 0 to 2 are mathematically trivial and are not used by the energy files.
- `IsEulerianDensity` takes the Hamiltonian constraint as a definition. No spacetime metric or
  Einstein tensor appears in Lean.
