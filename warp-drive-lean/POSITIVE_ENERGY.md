# Shaping spacetime with ordinary matter

What can be done without negative energy, and what does it cost? Clocks can be slowed. By `Warp/Static.lean`, an unchanging device made of matter whose energy plus pressures is nowhere negative cannot speed
them up.

## Slowing clocks: `Warp/SlowClock.lean`

- **Weak gravity, any shape** (`price`). Around an empty room of radius `R`, mass `M` slows the clock at the centre by at most the fraction `M/R`. A round shell reaches it.
- **Round shell, any strength** (`shell`). The clock rate `c` costs exactly `M = R (1 - c²) / 2`.
- **Moving fast does the same for less** (`moving_cheaper`). A cabin with the same clock rate because it moves carries less energy than the shell, for any cabin that is not a black hole, as long as clocks are
  slowed by no more than a third.

Example: slowing clocks by 1% in a room of 10 m radius takes a shell of 22 Earth masses. Moving a 10-tonne cabin at 14% of light speed does the same with the energy of 100 kg of matter (9 × 10¹⁸ J), about 10²⁴
times less. The shell has one advantage: it stays where it is, and keeps its mass.

## Heat engines and slow clocks: `Thermo/SlowSink.lean`

Energy `Q` in a place where clocks run at rate `c` is worth `c Q` far away. From that, and entropy not falling:

- **What drives a heat engine is `clock rate × temperature`, not temperature** (`carnot_clock`). An ideal engine reaches the limit (`carnot_clock_eq`).
- **There is no work to be had exactly when `c₁ T₁ = c₂ T₂`** (`no_work_iff`). This is Tolman's law (1930): at rest, a slower place is hotter. So a height difference alone gives no perpetual motion.
- **A slow place is a better heat sink** (`slow_sink`). With both ends at the same temperature, the fraction `1 - c` of the heat can be turned into work.

On Earth that fraction is 7 × 10⁻¹⁰. At the surface of a neutron star (1.4 solar masses, 12 km) it would be 19%. It is not free energy: the sink must be kept from warming to its resting temperature, `1/c` times
the temperature far away, and the energy left in it adds to its mass.

This needs no law of gravity, only clock rates.

## Put in by hand

| Hypothesis | Evidence |
|---|---|
| Slowing = sum of mass over distance | weak gravity |
| Clock rate `√(1 - 2M/R)` in a round shell | Einstein's equation; `R` from the shell's circumference, `M` including the energy of its walls. Whether a real wall can hold it up is not checked |
| Moving cabin's energy `(1/c - 1) m` | special relativity; the cost of the drive is left out |
| Energy is worth `c Q` far away | unchanging spacetime |
| Only the heat's worth and entropy are counted | the engine itself is unchanged after a cycle |

Not treated: lenses, tides and energy storage.
