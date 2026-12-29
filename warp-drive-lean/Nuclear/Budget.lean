import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What a nucleus can and cannot release

Energies in MeV.  Two laws are used: energy is conserved, and the number of nucleons minus antinucleons does not change.
A nucleus of `A` nucleons bound by `b₀` each has rest energy at most `A (mₙ - b₀)`.  Whatever comes out holds
`A + k` nucleons and `k` antinucleons, with no nucleon bound by more than `bmax`; antinucleons are counted as free.
-/

namespace Nuclear

/-- **The budget for making `k` antinucleons**, with `K` put in from outside. -/
theorem antinucleon_budget {A k mp mn b₀ bmax K start finish : ℝ}
    (hstart : start ≤ A * (mn - b₀)) (hfinish : (A + k) * (mp - bmax) + k * mp ≤ finish)
    (energy : finish ≤ start + K) : k * (2 * mp - bmax) ≤ A * (mn - mp + bmax - b₀) + K := by
  linarith

/-- **No nucleus of element 115 can make even one antiproton by itself.**  Up to 300 nucleons, each bound by at least 7 MeV; no known
nucleus is bound by more than 8.8 MeV per nucleon.  The shortfall is over 900 MeV, so a slow proton does not help. -/
theorem no_antiproton {A k K start finish : ℝ} (hA : A ≤ 300) (hk : 1 ≤ k) (hK : K ≤ 900)
    (hstart : start ≤ A * (939.566 - 7)) (hfinish : (A + k) * (938.272 - 8.8) + k * 938.272 ≤ finish) :
    ¬ finish ≤ start + K := by
  intro h
  have := antinucleon_budget hstart hfinish h
  norm_num at this
  linarith

/-- The most energy any rearrangement of that nucleus can give, as a share of its rest energy: less than 0.4%. -/
theorem release_share {A start finish : ℝ} (hA : 0 < A) (hstart : start ≤ A * (939.566 - 7))
    (hfinish : A * (938.272 - 8.8) ≤ finish) : start - finish ≤ 0.004 * (A * (938.272 - 8.8)) := by
  norm_num at *
  linarith

end Nuclear
