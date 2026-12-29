import Warp.Bound
import Warp.NegativeEnergy

/-!
# The bubble's price against what a theory allows

The allowance `q` is any limit on how negative the energy density gets.  Where it comes from is left
open.  With `negativeEnergy_bubble` it gives a condition on every bubble of the kind covered there:
flat slices, unit lapse, zero outside radius `R`.
-/

open MeasureTheory

namespace Warp

/-- **How negative the density has to get.**  If it never falls below `-q`, then
`q ≥ v² r³ / (32 π R⁵)`, whatever the shape of the bubble. -/
theorem density_needed {β : Space (Fin 3) → Fin 3 → ℝ}
    {A : Space (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {ρ : Space (Fin 3) → ℝ} {r R v q : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hq : 0 ≤ q)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hout : ∀ x, R < ‖x‖ → ∀ j, β x j = 0)
    (hin : ∀ x, ‖x‖ ≤ r → v ^ 2 ≤ bsq (β x)) (hA : HasShiftGradient β A)
    (hρ : IsEulerianDensity (8 * Real.pi) (fun _ => 0) (fun _ => 1) A ρ)
    (allowed : ∀ x, -q ≤ ρ x) : v ^ 2 * r ^ 3 ≤ 32 * Real.pi * R ^ 5 * q := by
  have hπ := Real.pi_pos
  have h := negativeEnergy_bubble hr hR hβ hout hin hA hρ
  -- outside the ball the density is zero
  have hz : ∀ x, R < ‖x‖ → ρ x = 0 := fun x hx => by
    have hA0 : A x = 0 := by
      ext i j
      rw [gradient_eq_pd hβ hA, pd]
      have : (fun y => β y j) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact hout y hy j
      rw [this.fderiv_eq]; simp
    have := hρ x
    simp [hA0, hamiltonian, extrinsicCurvature] at this
    tauto
  have hvol : (volume : Measure (Space (Fin 3))).real (Metric.closedBall 0 R)
      = 4 / 3 * Real.pi * R ^ 3 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hup : negativeEnergy ρ ≤ q * (4 / 3 * Real.pi * R ^ 3) := by
    calc negativeEnergy ρ
        ≤ ∫ x, (Metric.closedBall (0 : Space (Fin 3)) R).indicator (fun _ => q) x := by
          refine integral_mono_of_nonneg (.of_forall fun x => le_max_right _ _) ?_
            (.of_forall fun x => ?_)
          · exact (integrable_indicator_iff measurableSet_closedBall).mpr
              (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
          · by_cases hx : x ∈ Metric.closedBall (0 : Space (Fin 3)) R
            · simp only [Set.indicator_of_mem hx]
              exact max_le (by linarith [allowed x]) hq
            · simp only [Set.indicator_of_notMem hx]
              rw [hz x (by simpa using hx)]; simp
      _ = q * (4 / 3 * Real.pi * R ^ 3) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, hvol, smul_eq_mul]
          ring
  have h2 := h.trans hup
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- **How brief it has to be.**  Suppose negative energy lasting a time `τ` can be no deeper than
`C ℓ² / τ⁴`, the only form allowed by scale (`floor_scales`), with `ℓ` the Planck length.  Then
`τ⁴ ≤ 32 π C ℓ² R⁵ / (v² r³)`: for `v = 1` and `r = R`, `τ` is about `√(ℓ R)`. -/
theorem duration_allowed {β : Space (Fin 3) → Fin 3 → ℝ}
    {A : Space (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {ρ : Space (Fin 3) → ℝ} {r R v C l τ : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hout : ∀ x, R < ‖x‖ → ∀ j, β x j = 0)
    (hin : ∀ x, ‖x‖ ≤ r → v ^ 2 ≤ bsq (β x)) (hA : HasShiftGradient β A)
    (hρ : IsEulerianDensity (8 * Real.pi) (fun _ => 0) (fun _ => 1) A ρ)
    (allowed : ∀ x, -(C * l ^ 2 / τ ^ 4) ≤ ρ x) :
    v ^ 2 * r ^ 3 * τ ^ 4 ≤ 32 * Real.pi * C * l ^ 2 * R ^ 5 := by
  have h := density_needed hr hR (by positivity) hβ hout hin hA hρ allowed
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  linarith

end Warp
