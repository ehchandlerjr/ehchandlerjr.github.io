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

Everything here is proved in Lean; there is no `sorry`.

| Hypothesis | Evidence |
|---|---|
| Falloff of the shift | counterexample: `expansion_positive` (`β = x` has `ρ > 0` everywhere) |
| Unit lapse, for total energy | by hand: a curl-free shift with `N` large where the divergence term is negative |
| Unit lapse, for "`ρ ≥ 0` implies `ρ = 0`" | not needed: `density_zero_any_lapse_of_theorem2` any `N` that is never zero; `shift_eq_zero_any_lapse` is stronger |
| Flat slices | by hand: positively curved slices with zero shift have `ρ > 0` |
| One shift direction (Theorem 1) | counterexample: `expansion_positive` |
| `κ > 0` | used, only for signs |
| `C²` | used; `C¹` is probably enough |

Theorem 1 needs only that the partial derivatives exist. The hypotheses of Theorems 1 and 2 are
met by an explicit smooth bubble whose energy density is negative somewhere
(`bubble_exists_negative`). For "`ρ ≥ 0` everywhere", only zero shift qualifies in
two or more dimensions: that is `shift_eq_zero_of_density_nonneg`.

| Hypothesis of the newer results | Evidence |
|---|---|
| Weight `φ` | none beyond `C²`; `master_identity` holds for all |
| Two or more dimensions (zero shift) | by hand: in one dimension `ρ = 0` for every shift |
| Zero outside radius `R` (minimum energy) | used; the reviewer sketches slower falloff for the zero-shift result only |
| Nowhere-negative source (`localized_eq_zero`) | counterexample without it: `localized_device_exists` |
| Field equation (`timeChamber_trivial`) | hypothesis; checked symbolically against the 4D Einstein tensor, not derived in Lean |

## Generalizations of the handoff's own steps

- Layer 1: `CommRing` weakened to `NonUnitalNonAssocRing` (compiled).
- Layer 2: commutativity removed (compiled).

## Curved space and time chambers: `Localized.lean`

| Hypothesis | Evidence |
|---|---|
| Effect zero outside a bounded region | counterexample in three dimensions: `well_source` (positive source, nonzero effect) |
| No light ray along a coordinate direction sees negative energy (`timeChamber_null`) | used |
| Two or more dimensions (`timeChamber_null`) | used |
| Space stretched equally in all directions, at rest (`curved_box_trivial`) | used; the positive mass theorem suggests it can be dropped |
| The field equations | hypotheses, checked symbolically against the 4D Einstein tensor |

## Any law of gravity: `AnyGravity.lean`

| Hypothesis | Evidence |
|---|---|
| None about gravity (`demand_bound`) | the minimum price of a bubble is a fact about its shape |
| The law has the form `matter + extra = demand` (`extra_pays`) | used; laws where the split into matter and extra is ambiguous need a choice here |
| Matter nowhere negative | used |
| Flat slices, unit lapse, zero outside a ball | as for the original bound |

`curvature_covers_iff` holds for any slicing, but only rearranges the constraint at one point.
Santiago, Schuster and Visser (arXiv 2105.03079) already make the general point that the
geometric form of the obstruction survives a change of field equations.

## General bubbles: `LightRays.lean`

| Hypothesis | Evidence |
|---|---|
| Lapse fixed at one, when testing with Eulerian energy density | needed: `highway_density` and `any_bubble_positive` pass that test once the lapse is free |
| Light-ray sum nowhere negative (`shift_eq_zero_of_lightSum_nonneg`) | used; weaker than asking `0 ≤ ρ` and `0 ≤ ρ + Tᵢᵢ` separately |
| Shift starts, stops and stays in a bounded region | used; allows any change in time |
| Flat slices, unit lapse in the light-ray theorem | used; not known here whether it can be dropped |
| Formula for `lightSum` | checked symbolically in three dimensions against the 4D Einstein tensor, not derived in Lean |

**Known already:** Santiago, Schuster and Visser (arXiv 2105.03079, section 7) prove that generic
flat-slice, unit-lapse drives violate the null energy condition, by following the expansion along
observers. The proof here is different (weighted integrals); the conclusion is not claimed as new.

**The fully general boxed-in case is settled in the literature, not in Lean.** Any slicing, lapse,
shift and curvature: if spacetime is exactly flat outside a world tube and matter obeys the dominant
energy condition, then it is flat everywhere, by the positive mass theorem (stated by Gao and Wald,
gr-qc/0007021, section 1). They credit Olum with the no-time-advance result under the null energy
condition, with an extra generic condition.

`any_bubble_positive` takes the curvature `R` and the shift gradient as given functions. It shows
that the Eulerian test cannot rule bubbles out. It does not check any other observer.

## Modified gravity: `Boundaries.lean`

| Hypothesis | Evidence |
|---|---|
| `ω ≥ -3/2` | needed and enough: `scalarTensor_boundary` is an "if and only if" |
| `φ > 0` | used; other signs not explored |
| Field equations and the rescaling formula | hypotheses; the rescaling formula was checked symbolically in four dimensions |
| Torsion adds `-α n²` to energy and pressure | taken from the literature on unpolarised spin fluids |

See `BOUNDARIES.md` for the map.

## Extra dimension: `ExtraDimension.lean`

| Hypothesis | Evidence |
|---|---|
| Larger space flat; sheet thin, static, mirror-symmetric | used; general sheets are argued only locally in the literature |
| Bending equals energy (`rayEnergy`) | Israel's junction condition, checked symbolically at a point; not derived in Lean |
| Every light ray sees strictly positive energy | sufficient, not necessary: `fold_shortcut` has none in some directions. A level sheet has no shortcut: `no_shortcut_of_const` |
| Signals exist that leave the sheet | physical input: gravity does in these models, matter and light do not |
| Height bounded below (`flat_of_rayEnergy_nonneg`) | needed: the bowl and the fold are unbounded and bent |

## Negative energy: `NegativeEnergy.lean`, `Price.lean`

| Hypothesis | Evidence |
|---|---|
| Every state is part of the vacuum (`negative_unavoidable`) | enough but not necessary: the classical waves in `classical_theory` have negative energy although their vacuum contains no other state. For quantum fields it holds inside a region, up to limits (Reeh and Schlieder) |
| Energy density falls as the power `d` of size (`floor_scales`) | used; fields with mass break it at long times |
| Reshaping symmetry with number `a` (`Theory`) | used; special to one space dimension. The form of the extra term, `a · schwarz g`, is assumed |
| States can occur earlier or later (`limit_sharp`) | used only to show the limit is exact |
| No infinite battery (`stable`) | used. That total energy is nonnegative is proved, not assumed |
| Profiles continuous with finite total | used |
| The set of hypotheses is consistent | `theory_exists`, for every `a ≥ 0` |
| The limit in `duration_allowed` | hypothesis, not derived for four dimensions |

## Light rays: `FastestRay.lean`

| Hypothesis | Evidence |
|---|---|
| Neighbouring straight rays obey `B' = -B² - R` | geometry; taken as the starting point, not derived from a metric in Lean |
| The front has no twist | used (`focusing_rule`); true of wavefronts |
| A fastest ray never crosses its neighbours, so a front exists along it | known, not proved here |
| The front leaves flat and arrives opening (`door_to_door`) | Olum's definition gives only "arrives not closing"; strict opening, or his generic condition, is extra |
| `r` is continuous with a finite total | used for the "for ever" theorems |
| The limit holds at every length (`Limited`) | hypothesis; proposed for quantum fields only over short lengths |
| Beating flat-space light, in flat surroundings, forces a route that is fastest for ever | **proved**, `forever_route`, from the list below |
| That route is a complete light ray with a front along it | textbook, not in Lean |
| No law of gravity | none used; `extra_must_pay` names what another law must supply |
| Not vacuous | `forever_possible`, `finite_survives` |

## The bottom layer: `Trunk/Speak.lean`

Situations, statements, and "this statement is true of this situation". No axioms.

| Still assumed | Note |
|---|---|
| Lean's own logic | the language it is written in; other logics can be described in it, not switched to |
| "True of" is a relation | degrees of truth would have to be put into the statements |
| Situations and statements are collections fixed in advance | a real choice |

Uses: `Warp/Unsettled.lean` (a limit on negative energy neither forces nor forbids an opening front),
`Stats/Questions.lean` (an average effect does not determine individual effects). The idea is known, as formal
contexts, Chu spaces and institutions.

## Routes that are fastest for ever: `Forever.lean`

| Hypothesis | Evidence |
|---|---|
| Events are `ℝ × E`: one outside clock everywhere, space finite-dimensional | used; excludes space with holes or a different shape, such as most wormholes |
| Influence passes along (`trans`), and time to spare on one leg is time to spare overall (`push`) | used |
| Limits of influences are influences (`closed`) | used; can fail in spacetimes with edges or holes |
| Time to spare survives small changes (`isOpen`) | used |
| Standing still outside leaves time to spare (`wait`) | needed for "fastest" to mean anything |
| A top speed, uniform in time (`speed`) | used; rules out time machines, and also signals that run backward by the outside clock |
| Influence travels along routes (`route`) | used |
| Flat outside radius `ρ` for all time (`flat`, `light`) | used; so no mass, spin or gravitational waves seen from outside |
| Doors in line with the device (`before`, `after`) | used |
| Not vacuous | `example_world`, `example_shortcut`, in one space dimension |

## Range: `Range.lean`

| Hypothesis | Evidence |
|---|---|
| Lens limit: a front along the whole stretch, nothing defocusing outside `[0, L]`, `r` continuous | used; no law of gravity. "Fastest" gives a front by a textbook step, not in Lean |
| Lens limit: distances are measured by the ray's own parameter | equals ordinary distance outside if the device does not change with time |
| Mass limit: the two travel times `timeThrough`, `timeAround` | **put in by hand**: leading order, Einstein's gravity, empty outside, round, unchanging, doors opposite; `timeAround` needs the route to clear the device; checked in `numerics/range.py` |
| Distance is circumference over `2π`, time is by far-away clocks | matters for `through_le_flat_iff` only |
| Head start `G`: crossing the device's width takes `2ρ - G` | definition; whether any device has `G > 0` is not addressed |

## Price of a head start: `HeadStart.lean`

| Hypothesis | Evidence |
|---|---|
| Round and unchanging, regular centre, no horizon and no neck (`u < 1`), signal through the centre | used in part 1 |
| `Φ'` and `u` continuous: no thin shells or sharp edges | used; those are limits of smooth devices, a step not in Lean |
| Far-away clocks (`Φ D = 0`) | convention |
| `Φ' = 4π r (ρ + p) / f` | Einstein's equation, put in by hand; checked symbolically in `numerics/head_start.py` |
| `m(r) ≥ 0` at every radius | needed for `price` and `no_head_start`, not for `ledger` |
| Any shape: delay is a sum with kernel `4 log(2√(D₁D₂)/b)` | **put in by hand**: weak, unchanging Einstein gravity, distant doors, isotropic distances |
| Any shape: `w` can be the signal's radius | from `ring_average`, for the average over the signal's edge; the link is not in Lean |
| Any shape: positive minus negative part equals the total mass `M` | holds in weak gravity because the stresses of an isolated unchanging body add up to zero |

## Moving devices: `Moving.lean`

| Hypothesis | Evidence |
|---|---|
| Weak gravity, no waves coming in; delay = sum of `2 T_kk / v` | **put in by hand**: linearized Einstein gravity. The change of variable is proved (`plane_rate`); the formula is tested in `numerics/moving.py` |
| Compact device, over about one crossing time before the signal passes | needed for the light front to dominate; excludes a bubble that travels from door to door |
| Cut-offs in `price_moving` | for a slow device `lo = w²/2D`, `mid = R²/2D`, `hi = 2D`, `top` slightly above; for speed `β`, `hi = 2D(1-β)/(1+β)` |
| Doors at fixed far-away positions, far-away clocks | convention; ignores shifts of the order of the mass or emitted energy |
| Every plane `v = const` carries the same total `M` | energy and momentum conservation for an isolated source; put in by hand |
| Distant doors: only the light front counts | leading order in device size over distance; put in by hand |
| Quantum matter has no negative ray total | cited: average value, complete rays, flat space of more than two dimensions, no fixed boundaries, unitary relativistic fields; gravity responds to the average; not in Lean |

## No peak without a source: `Trunk/Peak.lean`, `Warp/Static.lean`, `Thermo/Steady.lean`

| Hypothesis | Evidence |
|---|---|
| The rule `L` is linear and never positive at a peak | true for the Laplacian and for diffusion between compartments (proved there); for the Laplacian of a curved space, textbook |
| One test function `φ` with `L φ > 0` | textbook for the Laplacian on a bounded region; an example is given for compartments |
| `X` compact with edge `B` | a large ball around the device |
| `Δ N = 4π N (ρ + p₁ + p₂ + p₃)` | Einstein's equation for unchanging devices, put in by hand; round case checked in `numerics/strong.py` |
| Metric `-N² dt² + (space)`: no rotation, no internal flows | used in `Static.lean`; `Spin.lean` drops it |
| Clock rate at most 1 on the edge | true far away if the total mass is not negative |

## Spinning devices: `Spin.lean`

| Hypothesis | Evidence |
|---|---|
| Metric `-α² dt² + γ (dx + β dt)(dx + β dt)`, unchanging in time | general for an unchanging spacetime that can be cut into slices of equal time |
| `Δ α = α (K² + 4π (ρ + p₁ + p₂ + p₃))` | Einstein's equation for slices of zero mean curvature, put in by hand; such slices are assumed to exist. Checked for Kerr in `numerics/spin.py`. Energy and pressures are those seen by observers at rest in the slices |
| Drag slower than light: `|β| < α` | used; fails close to a fast-spinning black hole |
| Clock rate at most 1 on the edge | true far away if the total mass is not negative |
| Ring: tension `v²` times density | needed for the ring to hold itself together when its own gravity is weak |

## Round devices in strong gravity: `StrongRound.lean`

| Hypothesis | Evidence |
|---|---|
| Metric `-h dt² + dl²/h + r² dΩ²` | general for a round, unchanging spacetime |
| `r'` never rises; `(r⁴ u')' ≥ -2` | Einstein's equation with null energy not negative along the radius and sideways; checked with computer algebra |
| `r' ≥ 1` | follows from `r' → 1` far away and the line above |
| `r' ≤ k`, `r → 0`, `r⁴ u' → 0` at the centre | smooth centre; rules out wormholes |
| `u > 0` | no horizon |
| `u → 0` far away | flat surroundings |

They hold together: flat space is given as an example in the file.

## Nuclear energy budget: `Nuclear/Budget.lean`

| Hypothesis | Evidence |
|---|---|
| Energy is conserved; nucleons minus antinucleons do not change | no violation ever seen |
| Element 115: at least 7 MeV binding per nucleon | 7.13 for the heaviest known isotope, from estimated masses (AME2020); a standard mass formula gives 7.15 for 299 nucleons |
| At most 8.8 MeV per nucleon in any product | nickel-62, the most tightly bound nucleus known, has 8.79 |
| Antinucleons counted as free | an antiproton caught inside a nucleus is not covered |

## Implications: `Implied.lean`

| Hypothesis | Evidence |
|---|---|
| `no_head_start_clocks`: clock rate at most 1, `0 ≤ 2m/r < 1` | used; no matter equation needed |
| `null_ledger`: `m' = 4π r² ρ` and force balance `p' = 2 (p_side - p) / r` | first order in gravity, put in by hand; the weight of the pressure gradient is dropped |
| `null_ledger`: pressure zero at the surface, doors at the surface | used; the listing says the total mass is then not negative, so farther doors only lose more |

## Scalar-tensor gravity: `ScalarTensor.lean`

| Hypothesis | Evidence |
|---|---|
| `φ r = T + (ω/φ) φ'² + φ''` along the ray | the theory's field equation with the ray's direction put in twice; put in by hand. Light follows the original metric |
| `φ ≥ c > 0`, `ω ≥ -3/2` | needed; not known whether the first can be weakened |
| `T ≥ 0` at every point | used; an average version is not proved |
| Four dimensions; a front along the whole ray | used |

## Networks: `Network.lean`

| Hypothesis | Evidence |
|---|---|
| Each step takes a fixed time, whatever the others do; triangle inequality outside | used in `ratio`, `saving`, `chain`; true only if devices do not disturb each other |
| `chain_limit`: delays of separate masses add | weak gravity, put in by hand; devices well apart, in a row, all alike, evenly spaced, doors one spacing beyond the ends |
| `any_chain`: the same, with any spacing | doors outside every device, on the same line |

## Filling the best places first: `Trunk/Fill.lean`, `Warp/Best.lean`, `Thermo/Sites.lean`

| Hypothesis | Evidence |
|---|---|
| Value of a place does not depend on what is elsewhere | used; true in weak gravity, and for surface sites only without interactions between neighbours |
| A cap `q` on the density | used; no physical value is claimed |
| Head start = sum of `4 log(R/b)` over the light front, total mass zero, positive part on the rim | from `HeadStart.lean` and `Moving.lean`, put in by hand |
| `best_eq` takes the disc's total as given | follows from `π w² q = E`; not proved separately |
| `strongest_first` compares total binding only | coldest limit; mixing entropy is left out |

## Payback: `Payback.lean`

| Hypothesis | Evidence |
|---|---|
| `Limited κ r` on every ray through the device | proposed for quantum fields, not proved |
| Rays are clear (`r = 0`) over `δ₁`, `δ₂` beyond the doors | used; matter of any kind there spoils it |
| Laplacian of the gain across the beam = total of `r` between the doors | first order in gravity, with flat space at both doors as the signal passes; put in by hand |
| No gain at the rim of the device | used; true far from the device up to the effect of its total mass |
| Joining `Limited.unpaid` with straight ramps to `gain_le` | a limit of smooth weights, in words, not in Lean |

## Competitive adsorption: `Thermo/Adsorb.lean` (see `ADSORPTION.md`)

| Hypothesis | Evidence |
|---|---|
| The surface sits at the lowest `F n - μ·n`, for some `F` | equilibrium at fixed temperature; nothing about `F` is assumed |
| `some_model_iff`: measured loadings are all different | used; the free energy is only asked for at the measured loadings |
| Level 1: one ion per site, sites independent, activities given | needed for `share_falls`, `uptake_falls` |
| Level 2: one type of site | needed for `ratio_fixed` |

## Slow-clock trip: `Trip.lean`

| Hypothesis | Evidence |
|---|---|
| Flat space; energy and momentum conserved; exhaust energy at least its momentum | used |
| The ship carries all its fuel | used; pushing from home or gathering fuel escapes the bound |
| Starts and ends at rest | used |
| `ship_time` takes the fuel limit `e^(2y) ≤ R` at every moment | follows from `mass_ratio` applied at that moment; the two are joined in words, not in Lean |

## Round trips: `Trunk/Clock.lean`, `Warp/TimeMachine.lean`, `Thermo/Cycles.lean`

| Hypothesis | Evidence |
|---|---|
| Every point can be reached from every other | used. Without it, infinitely many routes can have no best time |
| Travel times do not depend on when the trip starts | built into `w`; a real limitation for moving devices |
| Steps reversible with positive rates (`detailed_balance_iff`) | used |

## Thermodynamics: `Thermo/`

| Hypothesis | Used for | Evidence |
|---|---|---|
| Reflexive | everything | used |
| Transitive | comparing entropies; **not** needed for entropy to exist | used |
| Side by side (`Consistent`), any size (`Scales`) | everything | used |
| Small helpers do not matter (`Stable`) | everything | used |
| `x` can be compared with every reference mixture | entropy exists | used; Lieb and Yngvason derive this from more physical assumptions |
| Minimum not at the end of the reaction | `∑ ν μ = 0` | used |
| Positive activities, `RT > 0` | mass action | used |
| `μ = μ₀ + RT log a + w` | mass action | definition; all non-ideal behaviour goes into `a` or `w` |

These results are known mathematics, formalized. Not claimed as new.

## Known limits (from the literature review, `REVIEW.md`)

- Theorems 1 and 2 are known; they were chosen in advance. The zero-shift theorem and the minimum
  negative energy were not found in the literature. Not checked: Gauthier, Gravel and Melanson,
  "New Lower Bounds for Warp Drive Energy" (2002), which could not be read.
- Levels 0 to 2 are mathematically trivial and are not used by the energy files.
- `IsEulerianDensity` takes the Hamiltonian constraint as a definition. No spacetime metric or
  Einstein tensor appears in Lean.
