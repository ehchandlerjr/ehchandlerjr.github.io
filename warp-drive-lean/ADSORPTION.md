# Competitive adsorption, one assumption at a time

In `Thermo/Adsorb.lean`, `Thermo/Sites.lean` and `numerics/isotherm.py`. Several species (metal ions, protons, ligands) meet one surface. `μ_i` is the log of the activity of species `i`, `n_i` its uptake.

## Level 0: equilibrium, and nothing else

The surface has *some* free energy and sits at its lowest point. No sites, no charges, no hydration model, no isotherm.

**Forced:**

- Between any two equilibria, `∑ (change in μ_i) (change in n_i) ≥ 0` (`same_way`).
- Raising one ion's activity alone never lowers its own uptake (`own_uptake`).
- **A test on data.** Some free energy explains a set of measured points exactly when no round trip through them has `∑ μ_a · (n_b - n_a) > 0` (`some_model_iff`). It is the
  same theorem as "clocks can be set exactly when there are no time machines".

**Not forced:** that ions compete. A surface that binds two species only as a pair takes up more of one when the other is added (`competition_is_an_assumption`).

## Level 1: a site holds at most one ion, and sites ignore each other

**Forced:** competition. More of any other ion never raises the uptake of the first, for any mixture of site types and any binding constants (`share_falls`, `uptake_falls`). So an
uptake that *rises* when a competitor is added, at fixed activity of the first ion, breaks this level: ions sharing a site, binding as a pair, or changing each other's sites through charge or water.

## Level 2: one type of site

**Forced:** the ratio of two ions on the surface depends only on those two (`ratio_fixed`). If a third ion shifts the ratio, there is more than one type of site, or level 1 fails.

Electrostatics, hydration sheaths and particular isotherms come after this. None of them can repair data that fail level 0.

## Using the test

`numerics/isotherm.py` finds the smallest relative error in the uptakes that would make a data set consistent with some equilibrium model. On made-up data, 49 mixtures of two ions on a grid:

| Data | `ln` activity within ±3 | ±1 | ±0.3 |
|---|---|---|---|
| Two site types | 0% | 0% | 0% |
| Power law with one exponent for both ions | 0% | 0% | 0% |
| Power law with exponents 0.5 and 1 | 4.9% | 1.9% | 0.6% |
| Half the points stopped before equilibrium, 30% low | 14% | 15% | 17% |
| Two site types with 2% noise | 0% | 0.02% | 2.3% |

If the answer is well above the measurement error, no equilibrium model of any kind fits, and choosing a better isotherm cannot help. Look for points not at equilibrium, wrong activities, or a missing
species. If it is small, the data are consistent with *some* model, which is weak news: scattered points let a wrong formula pass.

**What it needs:** one temperature; activities, not concentrations; and every species whose activity changes, protons included. Uptakes are taken as positive in the script; a species that is
released needs a small change.

**Not new:** the mathematics is cyclical monotonicity (Rockafellar), closely related to Afriat's theorem in economics. We have not searched for its use on adsorption data. That different exponents for different ions break thermodynamics is known.
