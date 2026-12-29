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
| Any theory with the reshaping symmetry, one space dimension: its number `a` | `a < 0`: an infinite battery. `a = 0`: no negative energy at all | `a > 0`: negative energy unavoidable, with an exact limit | `Theory.number_nonneg`, `nonneg_of_zero`, `exists_negative`, `limit`, `limit_sharp`, proved |
| How long a bubble's deepest negative energy lasts, any shape (`C`: the theory's strength) | Longer than about `3 C^(1/4) √(Planck length × R / v)`: for radius 100 m and one simple free field, 2e-16 m of light travel | Shorter flickers, or a theory with far larger `C` | `duration_allowed`, proved from an assumed limit on density held for a time |
| A light ray that stays fastest for ever, any law of gravity | Any limit of the light-ray kind, however weak, unless `r = 0` all along the ray | No such limit, and a strictly negative total | `what_must_fail`, proved |
| Beating light over the same straight distance in empty flat space, device in flat surroundings | Without a route through the device that is fastest for ever | With one, which itself gains at least the whole head start | `forever_route`, proved from listed assumptions about influence; no curvature or law of gravity |
| A signal that beats its neighbours between two doors, any law of gravity | Nothing negative between the doors; or no positive focusing outside them to pay it back, if any limit of that kind holds | A negative stretch paid back outside | `door_to_door`, `flat_outside`, `finite_survives`, proved |
| Time machines from shortcuts, unchanging network | Clocks can be reset so that nothing arrives before it leaves | A round trip with negative total, for example two shortcuts close together | `no_time_machine_iff`, `two_shortcuts`, proved |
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

In four dimensions, under the conditions in the table above, shortcuts need negative energy, so the
question is how much a theory can have. `Warp/NegativeEnergy.lean` starts with nothing and adds one thing at a time. There is no Hilbert
space, operator, Hamiltonian, commutator or Planck's constant anywhere in it.

| Added | What follows |
|---|---|
| States can be mixed; energy respects mixing | If the vacuum is a mixture containing every other state, and energy averages zero in it, negative energy is **unavoidable** (`negative_unavoidable`). The quantum vacuum is like this only as seen from inside a bounded region, and showing that uses quantum theory (Reeh and Schlieder) |
| States can be resized | If there is a limit on energy averaged over a time `τ`, and nothing sets a length, it has the form `-C / τ^d` (`floor_scales`) |
| One space dimension, energy moving one way, the timing of a state can be reshaped, no infinite battery | **One number `a` fixes the limit**, as below |

For a theory with at least one state:

- `a` cannot be negative.
- If `a = 0`, energy is nowhere negative. Ordinary classical fields are like this.
- If `a > 0` and the vacuum is allowed, negative energy is unavoidable. The limit is `-(a/2) ∫ g'²/g`, for
  weights `g` that are positive everywhere and constant far away. It is exact if states can also occur
  earlier or later (`limit_sharp`).
- **A purely classical field can have `a > 0`.** A one-way wave `ψ` with energy `ψ²/2 + b ψ'` has `a = b²`
  and does have negative energy (`classical_theory`, `classical_negative`). So negative energy is not
  a quantum effect as such.
- For every `a ≥ 0` such a theory exists (`theory_exists`).

**Assumed, not derived:** reshaping changes energy by the specific rule with `a` times the Schwarzian
derivative. That is the known anomaly term of conformal field theory.

The total energy is not assumed positive. That follows from having any lower limit at all.

In quantum theory `a = c ħ / 24π`, where `c` measures how much field there is (1 for the
simplest). This is for one direction; both together have twice the limit. The limit is then the known one
(Flanagan, gr-qc/9706006; Fewster and Hollands, math-ph/0412028). The proof follows theirs. What is done
here is to isolate which assumptions it uses. We made only a short search for earlier versions.

**In four dimensions the symmetry is much smaller**, so `C` is not fixed by this argument. It is an open
dial. Along the path of a slower-than-light observer it is finite for free fields with the simplest coupling to
gravity. For fields coupled directly to curvature there is no limit independent of the state, though
the cost in positive energy is large. For interacting fields it is mostly unknown (Fewster,
1208.5399, section 5).

**Along a light ray** there is no limit over a finite stretch (Fewster and Roman, gr-qc/0209036). Over a
complete ray in flat space the total is never negative (Faulkner and others, 1605.08072). Whether a
suitable version holds in curved space, with gravity responding, is the open question. Shortcuts are
decided by light rays, so this is the part that matters most.

**Against the bubble's price.** Any bubble of the kind in `negativeEnergy_bubble` must somewhere have
negative energy density of at least `v² r³ / (32π R⁵)` (`density_needed`). For radius 100 m at
light speed, with `r` close to `R`, that is about 10^21 kg per cubic metre. One simple free field can hold that
for only 6e-25 seconds. Holding it for the time light takes to travel 100 m would take about 10^71 such fields.
That last number shows the size of the gap and is not a design: flat-space limits fail at that size. This
assumes gravity responds to the average energy. It is a cost for one class of bubble at any speed. It
neither permits nor rules out faster than light in general.

## The light-ray question

`Warp/FastestRay.lean`. **Beating the light next to you is not the same as beating light over the same straight distance in empty
space.** The second is what faster than light usually means here. Beating light that must detour round the device proves less: slow glass can do that.

Follow one light ray. Rays starting beside it spread apart or come together at a rate `θ`. The ray can be the
fastest route only while it does not cross its neighbours (known; used by Olum, gr-qc/9805003). Let `r` be how
strongly the geometry focuses light along the ray. **No law of gravity is used**, only the geometry of
neighbouring straight rays (`focusing_rule`). So `r` is focusing, not energy, until a law links them.

| | Beats neighbouring rays between two doors | Fastest for ever, in both directions |
|---|---|---|
| Needs | A negative total of `r` between the doors, if it arrives opening (`door_to_door`) | A strictly negative total along the whole ray, or `r = 0` throughout (`forever_rigid`) |
| Does a limit on `r` forbid it? | Only if no positive focusing outside pays it back (`flat_outside`). With payback, this test alone does not forbid it for any `κ > 0` (`finite_survives`), but the effect in our example shrinks with `κ` | Yes, however weak the limit (`no_forever_fastest`) |

A "limit" here means `∫ r g² ≥ -κ ∫ g'²` for every smooth weight `g`. For a finite limit, the payback comes within a
distance of about `2κ/θ` of the doors, `θ` the opening rate (`payback`), and in full over the whole ray (`full_payback`).

**Beating flat-space light leads to the second column.** This is proved in `Warp/Forever.lean`
(`forever_route`). The idea: start the trip further back and aim further on. The head start stays the same, so
the fastest route must keep using the device, always within the same time window. Trips of growing
length then have a limiting route, from the endless past to the endless future, on which nothing could have arrived
with time to spare. **That route goes through the device and gains at least the whole head start there.**

The proof uses only events, "can influence", clocks and outside light. It assumes:
- outside a fixed radius, light behaves as in empty flat space, for all time;
- inside, some top speed exists by the outside clock, as large as we like, at all times. So no signal arrives earlier
  than it left by that clock, which leaves out the return trip through a Krasnikov tube;
- standing still outside leaves time to spare;
- influence travels along routes, limits of influences are influences, and time to spare survives small changes;
- the doors are outside the device, and the line through them leads away from it on both sides.

`Warp/ForeverExample.lean` shows that these can all hold together with a shortcut, in one space dimension, so the theorem is not empty.

**What is still not in Lean** is the step from such a route to the right-hand column: that in a smooth spacetime it is
a light ray whose neighbours never cross it; that it is complete, being straight outside and inside only for a bounded time; and
that a front then exists along all of it, by a limiting argument. These are standard.

Earlier work: Penrose, Sorkin and Woolgar (gr-qc/9301015) argue this way for negative mass and remark in section V that it
also works for zero mass if some ray beats the flat arrival time. Olum (gr-qc/9805003) treats flat surroundings by turning the shortcut into a time machine.

**What this means for the device.** Outside it, space is flat, so `r = 0` there. Nothing outside can pay back a
negative stretch: the whole negative total has to sit inside the device. In Einstein's gravity, exactly flat surroundings already mean zero total mass, and
ordinary matter with zero total mass is just empty space (positive mass theorem). So the result matters most for other
laws of gravity and quantum matter, and for showing that one light ray meets the negative part.

**So a shortcut that beats flat-space light needs one of these:**

1. **Every such limit fails.** Escaping this argument only takes breaking the weaker rule that the total along a complete
   fastest ray is not negative; that alone does not give a shortcut. That rule is conjectured to hold when gravity responds
   properly (Graham and Olum, 0705.3193).
   - It is broken on some fixed curved backgrounds (Urban and Olum, 1002.4689).
   - A related result is proved for one simple field, as a small disturbance of a slightly curved background that has no
     negative energy itself (Kontou and Olum, 1507.00297).
   - Fields coupled directly to curvature can break it at Planck-scale values. Whether a self-consistent version
     holds for them is open (same paper).
2. **Another law of gravity**, whose extra terms then have a negative total themselves (`extra_must_pay`).
3. **`r = 0` all along the fastest ray.** The usual way to exclude this is the "generic condition": some tidal effect somewhere on the ray.
4. **No fastest ray exists**, because spacetime has edges, holes or time machines, or no top speed in the device, or signals run backward by the outside clock.
5. **`r` is not a continuous function** (thin shells). If the surroundings are not flat, also: the ray is incomplete, or the total does not converge.
6. **Signals do not follow the light of one spacetime**, as with the extra-dimension sheet above.
7. **The surroundings are not exactly flat**: net mass, spin or gravitational waves. This is the exception most relevant to a real
   device.
   - *Positive mass* delays light more and more on longer trips, so a head start over a short distance is lost over a
     long enough one, and `forever_route` does not apply. A different theorem (Gao and Wald, gr-qc/0007021) then
     says that when both doors are far enough away the fastest routes avoid the device, if light rays are complete, none sees negative energy, and the
     generic condition holds. It limits long trips, but "long" can be very long: see the next section.
   - *Negative mass* is no escape: it makes a ray that is fastest for ever easier to get (Penrose, Sorkin and Woolgar).
8. **The device has no outer edge**, or travels without end, or space has another shape, as with most wormholes.
9. **A door is inside the device**, or the line through the doors runs back into it.

**Known example of the first column:** between the plates of a Casimir device light rays spread apart, and the
middle ray beats its neighbours (Olum). The plates' own mass was left out, and it is not shown that this beats light going around.

**The proposed limit.** Freivogel and Krommydas (1807.03808, eq. 37) propose a limit of this form for quantum
fields with gravity. It relies on a shortest length; without one, there is no limit over a finite stretch. They
propose it only for fastest rays and regions small against the curvature, and expect it to fail over long
distances near an evaporating black hole. It is a proposal, not a theorem.

**Example of the second column:** `forever_possible` gives a front along a whole ray. Its profile is the one met going straight through
Ellis's wormhole. A profile along one ray is not a device.

These are the classical focusing arguments (Raychaudhuri, Penrose, Tipler, Borde, Olum). What we add is a
checked version with no law of gravity.

## How far apart can the doors be?

Two separate limits, in `Warp/Range.lean`. Both assume the device already works; neither says that one can exist. **Both bite only
when both doors are far from the device.** The gain is never more than the head start `G`, however far apart the doors are.

**1. Neighbouring light** (`lens_limit`, `lens_limit_near`, `range_le`; no law of gravity). Suppose nothing defocuses outside the
device and the ray is fastest between doors at distances `D₁`, `D₂`, in the sense that a front runs all along it (the textbook
step from "fastest" to "front" is not in Lean). Then the net focusing inside is at most `n (1/D₁ + 1/D₂)`, with `n = 2` in
ordinary space. So if both doors are far away, the net focusing must be close to zero or below it, even if the total mass is positive.

**2. Mass** (`through_le_flat_iff`, `through_le_around_iff`, `near_door`). For a round, unchanging device of radius `ρ`,
mass `M` (as a length, `GM/c²`) and head start `G` (as a length), with Einstein's gravity and empty space outside and doors on opposite sides
at distances `D₁`, `D₂` from its centre:

| Going through beats | exactly when | with both doors at distance `D` |
|---|---|---|
| light in empty flat space | `D₁ D₂ ≤ ρ² exp(G / 2M)` | `D ≤ ρ exp(G / 4M)` |
| the best route around it | `D₁ D₂ / (D₁ + D₂) ≤ (ρ² / M) exp(G / 2M)` | `D ≤ (2ρ² / M) exp(G / 2M)` |

If one door is within half of the last distance, light going around never catches up, however far the other door is. The
flat-space test always limits both.

The first row depends on a convention, because around a mass there is no unique "same distance in flat space". Here distance is
circumference over `2π` and time is read on far-away clocks. Measuring with rulers changes the numbers a lot. The second row does not
depend on this.

Lean proves the step from the travel times to these distances. The travel times are the standard leading-order ones,
put in by hand. `numerics/range.py` compares the second row with exact light paths, for equal distances: the formula is within
1% for `M/ρ = 0.001`, 4% too long at `0.01`, and 52% too long at `0.1`.

For `ρ = 100 m` and `G = 100 m` (a third of a microsecond), an illustration, not a design:

| Mass | Both doors at this distance, against flat-space light | Against light going around |
|---|---|---|
| Earth | no practical limit | no practical limit |
| 0.7 Jupiter | about 70 times the Earth-Sun distance | the radius of the observable universe, if space were flat that far |
| 1.3 Jupiters | 80,000 km | a light year |
| 3 Jupiters | 40 km | about the distance to the Moon |

At the distances in the last column the signal only ties with light going around, and is slower than light in empty flat space. Every row is
extremely dense: an Earth mass in this space is already several times denser than an atomic nucleus.

**So mass matters once `M` is more than about a hundredth of `G`,** and below that it hardly limits the distance. Positive mass really is an
exception to `forever_route`. That does not remove the need for negative energy. For weak fields and with one standard way of comparing with flat
space, gravity without it only delays light (Visser, Bassett and Liberati, gr-qc/9810026); Gao and Wald object that this depends on the
comparison. Olum (gr-qc/9805003) has a result without the weak-field limit, for signals that beat their neighbours.

## What does a head start cost?

In `Warp/HeadStart.lean`. `A` is the head start over light crossing the same distance in flat space. Masses, energies and times are all
given as lengths (`GM/c²`, `c t`). Time is far-away time: clocks at the doors run slow because of the outside mass, and left uncorrected they can show
an apparent gain of up to about `2M` that is not a faster signal.

**"Negative energy" here means energy density plus pressure along the signal, `ρ + p`, where that sum is negative.** Strong tension can do it
even if the energy density itself is positive.

**What is covered:** devices at rest between the doors that never change. A moving bubble or a device that is switched on is not.

**1. Round devices, any strength of gravity** (`ledger`, `price`, `no_head_start`). The signal goes straight through the centre, `r` is
circumference over `2π` and grows steadily outward, `m(r)` is the mass inside radius `r`, and `f = 1 - 2m/r > 0`:

`∫ 4π r² (ρ + p) / f dr  ≤  - A/2 - 2 ∫ m / r dr`

- If `m(r)` is never negative and equals `M` outside radius `R`, the left side has to be below `-(A/2 + 2M log(D/R))`. Positive mass is an extra
  cost, and it grows with distance.
- If neither `m(r)` nor `ρ + p` is ever negative, there is no head start at all, however strong gravity is.
- `ρ + p ≥ 0` along the signal is not enough by itself: a negative `m(r)` can also give a head start. It needs negative energy density somewhere.
- The weight `1/f` is more than 1 where `m(r)` is positive. Close to forming a black hole, the unweighted amount can be much smaller.
- The factor `1/2` cannot be improved for small head starts (`numerics/head_start.py`).
- For other laws of gravity in which signals follow light rays, put `R_kk / 8π` (the null curvature) in place of `ρ + p`. Then `m(r)` only stands for
  `r (1 - f) / 2` and need not be a mass.

**2. Any shape, weak gravity** (`price_any_shape`, `ring_average`). The device has radius `R` and total mass `M`, its negative parts are no closer
than `w` to the path, and the doors are far away:

`negative part  ≥  (A + 4M log(2√(D₁D₂) / R)) / (4 log(R / w))`

Distances here are in isotropic coordinates; with circumference over `2π`, put `A - 2M` for `A`. Averaged over its edge, a signal of radius `w` gains
nothing from negative energy closer to the path than `w`.

**What makes it cheaper is negative energy close to the path with positive energy further out,** and only by a logarithm. A thin thread does this. So does
a round device with a small negative core, where `m(r)` is negative; the ledger then gives nearly the same logarithmic price.

| `R = 100 m`, total mass zero, head start 1 m (3 billionths of a second) | at least this much negative `ρ + p` |
|---|---|
| round, mass inside every radius not negative, `f` close to 1 | 0.35 Jupiter masses |
| any shape, negative part at 1 m or more from the path | 0.04 Jupiter masses |
| the same with one atom's radius, 10⁻¹⁰ m | 0.006 Jupiter masses, 2 Earth masses |

The last row only shows how slowly the price falls: a signal that narrow over 200 m would need light of absurdly high energy.

**These are minimum costs, not recipes.** They do not say that any matter can provide this or hold it in place.

## Strong gravity, any shape

In `Warp/Static.lean`, for devices that never change and do not rotate, of any shape and at any strength of gravity.

**If energy density plus all three pressures is nowhere negative, light never covers a path in less time than its ruler length**
(`clock_le`, `time_ge_length`), with time read on far-away clocks. The reason is short. Light moves at the local clock rate, a clock can only run fast at a peak of the clock rate, and such
matter allows no peak. The same argument shows that a substance that is only used up is never more concentrated than its reservoirs (`Thermo/Steady.lean`), so
it sits in the shared trunk (`Trunk/Peak.lean`).

**What this does not close:**

- **Rotation and internal flows.** The proof leaves them out; see the next section.
- **It compares with the ruler, not with flat space.** Strong gravity also bends space, and a path's ruler length need not equal the distance in flat space. For round devices with
  no negative mass inside, the next section closes this.
- **The condition is easier to break than the others.** Energy plus all pressures is negative for a positive vacuum energy, like the dark energy that speeds up
  the expansion of the universe. That allows a local peak of the clock rate. In a round device with no negative mass inside it still does not make a clock faster than one far away: that takes tension along the radius
  greater than the energy density, which breaks the rule about light rays (on paper; other shapes not settled).
- **One ray is not enough.** `numerics/strong.py` gives a round example with a head start through the centre although the null energy along that ray adds up to a positive
  number. Any "no" based on ray totals has to use many rays.

For strong gravity with flat surroundings, `forever_route` still applies, so what is missing there is a proof that quantum matter obeys the ray rule in
curved space. For the rays that matter (fastest ones) this is conjectured (0705.3193), not proved.

## Spinning devices

In `Warp/Spin.lean`, for devices that spin or have matter flowing inside, but whose spacetime does not change with time. Spin drags space along, so light going with it gains and light going against it loses.

**Any strength of gravity**, if energy plus all pressures is nowhere negative:

- **There and back along one path never beats the ruler, however fast the device spins** (`round_trip`). What one direction gains, the other loses, or more.
- **One way, light can beat the ruler, but by less than a factor of two** (`speed_lt_two`).
- **Spin only slows these clocks further** (`clock_le`).

This does not cover a loop that goes out along one side and back along the other: that can run with the spin all the way.

**Weak gravity, against flat-space light: spin gives no head start, not even one way**, for a compact device with ordinary matter and distant doors. The ray rule already covers moving matter
(`no_head_start_weak`). Matter running along with the light counts less, down to nothing at light speed, but never below nothing (`ring_null`).

**Example** (`numerics/spin.py`): a thin ring held together by its own tension. Light following it round, with the spin, beats the ruler once the ring is thin and fast: for a thickness of 1/100 of the radius, at
half of light speed. It is still later than light in flat space. On a straight line grazing the ring, spin cuts the delay by up to 42%, and that light does not even beat the ruler. An earlier version of this page
gave a quarter of light speed as the threshold for any light along the ring; that was wrong.

**What spin is good for:** it makes positive mass near the path cost less delay. It does not replace the negative part.

**What stays open:** spinning devices in strong gravity against flat-space light, regions where the drag is so strong that nothing can stand still, and spacetimes that cannot be cut into the slices used here (Gödel's universe, for
example).

## Every implication at once

A Galois connection pairs sets of conditions with sets of devices: some conditions force another exactly when no device has the first without the second. For round,
unchanging devices in weak gravity all our conditions are linear, so a computer can settle every such statement. `numerics/implications.py` does this for 11 conditions,
with up to three assumed at a time. It is a check on a grid, not a proof. What came out:

- **No fast clocks and no negative mass inside: no head start over flat-space light.** Now proved at any strength of gravity (`no_head_start_clocks`). With the section above, for round
  devices this turns the comparison with the ruler into one with flat space.
- **The null energy condition in every direction is enough, with no condition on the mass.** Proved in weak gravity with doors at the surface (`no_head_start_null`), from an exact
  formula in which every weight is positive (`null_ledger`). Along the radius alone it is not enough. The next section proves the strong-gravity version.
- **Nothing on the list can be dropped for free.** Positive energy density alone does not force "no head start" for doors at the surface.
- **Ray totals on all parallel rays do seem to be enough.** An earlier version of this page said they were not. That was an effect of a coarse grid: the gap shrinks as the grid gets finer, and a first-order
  argument on paper says it goes to zero. The script now marks such close calls as undecided.
- **Negative energy density is not needed to beat the ruler, or to have fast clocks.** Strong enough tension does it.

What the method did not do: it found no new way to get a head start. It works here only because the problem is linear, and it covers round devices only.

## Strong gravity against flat-space light, round devices

In `Warp/StrongRound.lean`. **A round, unchanging device gives no head start over flat-space light, at any strength of gravity, if null energy is nowhere negative in any direction** (`no_head_start`). The device needs a
smooth centre, no horizon and flat surroundings. Energy density itself may be negative, and nothing is assumed about the mass.

**Why.** Light travel times in the device make up a space of their own. That space is nowhere smaller than flat space (`optical`): there is a radius `R ≥ r` that light crosses no faster than one unit per unit of
time, and going sideways is no shorter than on a flat circle of radius `R`. So for doors on opposite sides *no* route is early, not only the one through the centre. (Lean proves the radius and the central route;
the step to all other routes is in words.)

**Details.** Distance is circumference over `2π`, and time is read on far-away clocks. The two field equations are put in by hand and checked in `numerics/round_equations.py`. The result fits known theorems for general
shapes that forbid light from being early by other definitions (Penrose, Sorkin and Woolgar; Olum; Gao and Wald). We have not found this exact statement, nor searched thoroughly.

**What stays open:** other shapes, spin, and quantum matter, which has negative null energy at some points and is only expected to obey the rule on average.

## Networks of devices

In `Warp/Network.lean`. Travel times form a min-plus algebra: joining legs adds, choosing a route takes the smaller. All that is used of distance is the triangle inequality, so this holds for any law of
gravity and any kind of device with a fixed travel time.

- **A network is never faster than its best device** (`ratio`). If no device crosses its gap in less than, say, half the outside light time, no route through any number of them does either.
- **Savings add up, and only add up** (`saving`, `chain`). `N` devices in a row can save `N` times as much as one. So the limit "never more than `G`, however long the trip" holds for one device, not for
  a chain.
- **With mass, no chain reaches farther than one device placed right at a door** (`any_chain`, `one_at_door`). Every device also delays the signal on its way to all the others. In weak gravity, round devices in
  a row, spaced in any way, beat flat-space light over at most `ρ (1 + exp(G / 2M))`, and a single device at a door already manages that. So a chain can save more time, not reach farther.
- For a device midway between the doors the reach is only `2ρ exp(G / 4M)`; for an evenly spaced chain, with the doors one spacing beyond its ends, about `e ρ exp(G / 4M)` at most (`chain_limit`).
- **It does not repair the need for negative energy.** Each device needs its own.

`numerics/network.py`, for devices of one Jupiter mass, 100 m radius and 100 m head start: with the device midway, the doors can be 10 million km apart; in an evenly spaced chain, at most 13.6 million km. With one device at
a door, the formula allows about 27 light years, though what is left of the 100 m shrinks all the way. The most an evenly spaced chain can save grows as the devices are packed closer: 28 km with 5,000 of
them, 2,800 km (9 milliseconds) with 500,000.

## The best possible arrangement

In `Trunk/Fill.lean` and `Warp/Best.lean`. A thin thread of negative energy is cheap only because nothing so far limits how tightly it can be packed. Put in a cap: at most `q` per unit area of
the light front. Weak gravity, total mass zero, device radius `R`, negative part `E`.

**The best head start is exactly `4E (log(R/w) + 1/2)`, where `w` is the radius of the disc that `E` fills at the cap** (`best_le`, `best_eq`). A full disc around the path with the positive part on the
rim reaches it, and no arrangement does better. The proof is by duality: a single number, the price of one more unit of negative energy, certifies the limit for every arrangement at once.

**An example of what a cap does.** Suppose negative energy could be as dense as an atomic nucleus, all through a device of 100 m radius. The largest head start is 2 mm of light travel, or 7 picoseconds.
A useful head start therefore needs negative energy far denser than an atomic nucleus, or a much larger device.

The same theorem says that a fixed amount of a substance binds most strongly by filling the strongest surface sites first (`Thermo/Sites.lean`), as long as a site's strength does not depend on its
neighbours.

## A different law of gravity: one tested case

In `Warp/ScalarTensor.lean`. Scalar-tensor gravity adds one field `φ` that sets the local strength of gravity. It includes every `f(R)` theory, and members of the family pass current tests.

**At single points the extra field can defocus light. Along a whole ray it cannot win** (`scalar_tensor_forever`). Suppose

- gravity never becomes arbitrarily strong (`φ` stays above some positive value),
- the field is healthy (`ω ≥ -3/2`),
- matter's null energy is never negative.

Then a front along a whole ray needs zero null energy from matter everywhere on it, and for `ω > -3/2` a constant field too. This holds point by point for matter, not only on average. The proof
finds a combination of the front and the field that can only fall (`shifted`).

So this family cannot give the ray that `forever_route` calls for, unless gravity's strength runs away. That fits the known wormholes with such a field, which need values beyond the Planck scale
(gr-qc/0003025).

**Where the opening moves to.** Stable round wormholes are excluded in the wider Horndeski family (Evseev and Melichev, 1711.04152), but not "beyond Horndeski" (Franciolini and others, 1811.05481;
Mironov, Rubakov and Volkova, 1812.07022, with a partial stability check). As theories of dark energy, those same extra terms are ruled out, because gravitational waves would decay
(Creminelli and others, 1809.03484). Whether they could act only inside a device is open. A wormhole also is not a shortcut unless it is shorter than going around, which these papers do not claim.

## Moving and switched-on devices

In `Warp/Moving.lean`, weak gravity only. The device may move, change, start or stop. **It has to be compact:** everything in it, and everything it gave off or took in
during about one crossing time before the signal passes, stays in a region much smaller than the distance to either door. Doors are held at fixed
far-away positions and clocks are corrected to far-away time; without that, effects as large as the mass or the emitted energy appear.

**Then mainly the light front counts.** Call the plane that travels with the signal the light front. The quantity that counts is

`T_kk` = energy density + pressure along the path - 2 × momentum density along the path.

For zero total mass the price for any shape above carries over, with this in place of `ρ + p` and "negative part" meaning the largest on any plane the signal feels
(`price_moving`). Otherwise energy minus momentum along the path takes the place of `M`, and the logarithm shifts with the speed.
`numerics/moving.py` tests the formula on made-up devices with zero total and speeds up to 1.5 times light (right to about 0.2%), and on a moving mass.

- **After the signal has passed, the device can do anything** that energy conservation allows.
- **Positive energy that moves along with the signal at nearly light speed costs almost nothing** (`counts_between`). That removes a cost; it gives no head start.
- **No head start without a ray whose total is negative** (`no_head_start_weak`, with the step to the light front put in by hand). Add up `T_kk` along each complete ray of the front. If no
  total is negative, the signal is not early, however a compact device moves.

**The last point is a strong "no".** For quantum fields in flat space, without fixed boundaries, those totals are never negative on average. This is derived for unitary
relativistic theories in more than two dimensions, at a physicist's level of rigour (Faulkner, Leigh, Parrikar and Wang, 1605.08072; Hartman, Kundu and Tajdini, 1610.05308, for
interacting theories), and earlier for free fields. So to first order in gravity, no compact device made of such matter gives a head start on average. If a total is exactly zero, the next order decides.

**A bubble that travels from door to door is not compact in this sense,** and the signal feels only part of each ray. But let the signal carry on past both doors, to
distances much larger than the whole trip. The total delay is again not negative, and delays along the way add up. So any gain between the doors must be lost again
**beyond the doors, on the same line**, through something there that delays light by at least as much. Whether known matter can do that is not settled here; the next section limits it.

**What is left:** strong gravity, payback beyond the doors, matter outside those derivations, or a different law of gravity or kind of space.

## Payback beyond the doors

In `Warp/Payback.lean`, weak gravity. A bubble travels with the signal from door to door, gains `G`, and the loss comes later, beyond a door on the same line. How far away can the loss be?

**What sits there** has to delay light: ordinary matter with positive energy would do, crossed by the same rays at the moment the light front passes. For signals that carry on to great distance, the
loss is at least the gain.

**It has to be close.** Suppose null energy obeys the limit `∫ r g² ≥ -κ ∫ g'²`, and nothing lies on the rays within a clear distance `δ₁` before the first door and `δ₂` behind the second. Then each ray's
total between the doors is at least `-κ (1/δ₁ + 1/δ₂)` (`Limited.unpaid`; `ramp` shows no weight does better). A device of radius `R` that gives light passing outside it no gain can then gain at most

`G ≤ κ (1/δ₁ + 1/δ₂) R² / 4`   (`gain_le`),

so payback begins within `κ R² / (2G)` of one of the doors (`payback_near`). **The distance between the doors does not appear.**

| Radius `R` | Gain `G` | Payback within, for `κ = 1` |
|---|---|---|
| 100 m | 1 m (3 ns) | 5 km |
| 100 m | 100 m | 50 m |
| 1000 km | one light second | 1.7 km |

For quantum fields with gravity, such a limit is proposed with `κ = 32πB`, where `B` is at most about `1/32π` and probably much smaller (Freivogel, Kontou and Krommydas, 2012.11569). Then all the distances shrink in proportion.
It is a proposal, not a theorem, and is meant for fastest rays.

**Is the trip still useful?** Yes, if this can be done at all. Someone who gets off at the second door has arrived early; only signals that carry on past the payback lose the gain. So this way out
is narrowed, not closed: a wide device, with matter waiting just outside a door, is not excluded here. Nothing known shows how to make one.

## Solving it: contradictions

**Nobody knows a way to beat light.** What follows is a list of places to look.

Genrich Altshuller, working with Soviet patents, claimed that inventions come from finding the exact contradiction and removing it, not from a compromise. His method
is called TRIZ. It suggests candidates; it proves nothing about physics. One controlled study with engineering students found more novel and more varied
ideas, but slightly fewer (Vargas Hernandez, Schmidt and Okudan, J. Mech. Design 135, 101009, 2013).

**The contradiction:** the light front must meet a negative total along some ray, and matter as we know it does not allow that.

"Open" means only that nothing on this map rules it out. No row except the last is a known way to do anything.

| Way to separate the two demands | Idea | What the map says |
|---|---|---|
| In time | Borrow negative energy now, pay back later | Closed for a compact device, in weak gravity with known quantum matter: the payback falls on the same ray. **Not settled** if it falls beyond a door, but it has to be close to one |
| In space | Negative energy near the path, positive further out | The cheapest arrangement, but each ray is judged alone. Closed for a compact device, as above |
| By motion | Let the positive energy travel along with the signal | Removes the cost of positive mass, not the need for a negative ray |
| By direction | Tension greater than the energy density | Happens locally in quantum fields, as between Casimir plates. The ray totals are still not negative. Closed for a compact device |
| By strength | Strong gravity | **Partly open**: closed for unchanging devices against the ruler, if energy plus all pressures is not negative; with spin, only for there and back along one path. **Closed against flat-space light** for round, unchanging devices with no negative null energy at any point. Otherwise open. The ray rule for quantum matter is not proved in curved space; a self-consistent version is only conjectured (Graham and Olum, 0705.3193) |
| By other matter | A classical field coupled directly to curvature | Can break the ray rule on paper, but the wormholes found this way need field values beyond the Planck scale (Barceló and Visser, gr-qc/0003025) |
| Between part and whole | Each region obeys ordinary rules, the whole space does not: a shortcut through a sheet | **Open only for messages by gravity**, not for travellers (`ExtraDimension.lean`). Positive energy *creates* these shortcuts, but compact objects fail in our model and the saving is tiny |
| By a tunnel | Go through a wormhole | Known on paper with quantum negative energy inside, but it takes longer than going around (Maldacena, Milekhin and Popov, 1807.04726) |
| By changing the rule | A law of gravity with an extra term that pays | Closed for healthy scalar-tensor and `f(R)` gravity if matter's null energy is nowhere negative and gravity's strength stays bounded (`scalar_tensor_forever`); open there for quantum matter. **Open** beyond that (`extra_must_pay`), mainly "beyond Horndeski" |
| By changing the goal | Arrive within a lifetime, not before light | **Allowed by known physics.** See below |

**Changing the goal.** Altshuller asked for the result wanted, not the machine imagined. If the goal is that travellers arrive alive, slow clocks do it with no
new physics. Speeding up at 1 g halfway and slowing down at 1 g:

| Distance | Years for the travellers | Years at home |
|---|---|---|
| 4.25 light years, the nearest star | 3.5 | 5.9 |
| 100 light years | 9 | 102 |
| 2.5 million light years, Andromeda | 29 | 2.5 million |

**The least it can cost, with any engine** (`Warp/Trip.lean`: `mass_ratio`, `ship_time`). Assume only that energy and momentum are conserved, that the ship carries its own fuel, and
that what it throws out has at least as much energy as momentum. For a trip of `D` light years that starts and ends at rest, with `R` the starting mass
divided by the arriving mass:

`years on board  ≥  2D / (√R - 1/√R)`

| Trip | Years on board | Least `R`, any flight plan | `R` for a perfect light rocket at 1 g |
|---|---|---|---|
| 4.25 light years | 3.5 | 7.6 | 39 |
| 4.25 light years | 10 | 2.3 | slower than 1 g |
| 4.25 light years | 40 | 1.24 | slower than 1 g |
| 100 light years | 9 | about 500 | 11,000 |

The third column allows any acceleration, survivable or not, so real trips cost more. An engine whose exhaust is slower than light also costs more. The bound does not apply to a ship that is pushed from
home or gathers fuel on the way: those are the ways around it.

No law of physics is in the way, but no engine we know comes close. Even a perfect rocket that turns fuel into light would need about 7 trillion times its final mass to reach
Andromeda and stop, and at such speeds the thin gas between stars becomes deadly radiation. It does not help anyone waiting at home.

## Is string theory, M-theory or K-theory useful here?

**K-theory: yes in real physics, but not for this question.** It sorts shapes that cannot be deformed into each other.
- The whole-number steps in the quantum Hall effect can be derived with it (Bellissard and others,
  cond-mat/9411052).
- It gives the periodic table of topological insulators for electrons that do not interact (Kitaev, 0901.2686).
  Such materials are observed, for example Bi2Se3.
- It cannot set the sizes here: `κ` and `r` vary continuously, and K-theory is blind to continuous change.
- For adsorption, K-theory can say that certain surface electrons must exist. It does not predict binding. Separate
  calculations suggest those electrons matter: oxygen binds more strongly to Au, Ag, Cu, Pt and Pd clusters on
  Bi2Se3, though that does not always make a better catalyst (Xiao and others, 1509.02484).

**String theory: borrow results, do not assume it.** It has not been confirmed by experiment.
- *A test for other laws of gravity.* In weakly coupled gravity, extra short-distance terms in how gravitons interact
  let signals arrive early. Particles of spin 2 or less cannot repair this; an infinite tower of heavier, higher-spin ones can,
  as in string theory (Camanho, Edelstein, Maldacena and Zhiboedov, 1407.5597).
- *Holography.* In that setting signals through the interior should not beat signals along the edge, which is a
  shortcut theorem of the same kind (same paper, section 5). Not used here yet.
- *Extra dimensions.* The sheet model was motivated by string theory, but our theorems use only geometry.

**M-theory:** nothing we use. Our sheet theorems do not cover it: they assume one extra dimension and a flat larger space.

## Does unusual mathematics earn a place?

The test: it must prove something, or expose a hidden assumption, that the usual tools did not. We tried one.

**Path costs (min-plus algebra): yes.** `Trunk/Clock.lean` has points, steps and a number on each step, and nothing
else. One theorem about round trips gives:
- *Time machines.* Shortcuts make one exactly when some round trip arrives before it left. Otherwise clocks can be reset so that nothing
  arrives before it leaves (`no_time_machine_iff`). One shortcut is harmless if every way back takes at least as
  long as the time it saves (`one_shortcut`). Two can be enough (`two_shortcuts`). This assumes travel times that do not change,
  and that every place can be reached from every other.
- *Chemistry.* The condition for reaction rates to fit an equilibrium, due to Wegscheider, and to Kolmogorov
  for Markov chains (`Thermo/Cycles.lean`).

The mathematics is old (shortest paths with no negative cycle). Stating both as one theorem is what we add; we have not
searched properly for earlier versions.

| Other candidates | Known use nearby | Worth trying here? |
|---|---|---|
| Galois connections | "Assume more, allow less" is one. So is "everything that cannot signal to this region" (Casini, gr-qc/0205013, without that name) | Yes: which regions a shortcut merges |
| Formal concept analysis | Already used to compare more than 44 theories of spacetime and gravity (Espinosa Aldama and Casanueva López, Theoria 2023) | Yes: run it on the table at the top, to show gaps |
| Order theory (domains) | Spacetime rebuilt from cause and effect alone (Martin and Panangaden, gr-qc/0407094) | Yes: shortcuts with no geometry assumed |
| Operads, open networks | Reaction networks built from parts (Baez and Pollard, 1704.02051) | Perhaps: joining devices together |
| Lambek calculus, Bayesian hypergraphs | none looked for | No clear question for them yet |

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
