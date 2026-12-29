import Warp.HeadStart
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Two implications found by listing all of them

`numerics/implications.py` decides, for round unchanging devices in weak gravity, which sets of conditions force which
others.  Two results on its list were new to this project.
-/

open MeasureTheory Set

namespace Warp.HeadStart

/-- **No fast clocks and no negative mass inside: no head start over flat-space light, at any strength of
gravity.**  The clock rate is `e^Φ √(1 - u)`; `clock_le` says when it is at most `1`. -/
theorem no_head_start_clocks {Φ u : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (cΦ : ContinuousOn Φ (Icc 0 D))
    (cu : ContinuousOn u (Icc 0 D)) (hu : ∀ r ∈ Icc 0 D, 0 ≤ u r ∧ u r < 1)
    (slow : ∀ r ∈ Icc 0 D, Real.exp (Φ r) * √(1 - u r) ≤ 1) : advance Φ u D ≤ 0 := by
  have cq : ContinuousOn (fun r => 1 - Real.exp (-Φ r) / (1 - u r)) (Icc 0 D) :=
    continuousOn_const.sub ((Real.continuous_exp.comp_continuousOn cΦ.neg).div
      (continuousOn_const.sub cu) fun r hr => (by linarith [(hu r hr).2] : 0 < 1 - u r).ne')
  have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (0 : ℝ)) hD
    (uIcc_of_le hD ▸ cq).intervalIntegrable (continuous_const.intervalIntegrable _ _) fun r hr => by
      obtain ⟨h0, h1⟩ := hu r hr
      have h2 : 0 < 1 - u r := by linarith
      have h3 : √(1 - u r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h4 : √(1 - u r) ≤ Real.exp (-Φ r) := by
        have := mul_le_mul_of_nonneg_left (slow r hr) (Real.exp_pos (-Φ r)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
      have h5 : 1 - u r ≤ √(1 - u r) := by
        nth_rewrite 1 [← Real.mul_self_sqrt h2.le]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h3
      have : 1 ≤ Real.exp (-Φ r) / (1 - u r) := (one_le_div h2).mpr (h5.trans h4)
      linarith
  unfold advance
  simp only [intervalIntegral.integral_zero] at this
  linarith

/-- **First-order ledger in terms of the two null energies only.**  `S = ρ + p` along the radius, `Q = ρ + p_side`,
`w = m / r`, doors at the surface `R`.  `balance` is the balance of forces.  Every weight on the right is
positive. -/
theorem null_ledger {S Q p w : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (cS : Continuous S) (cQ : Continuous Q)
    (cp : Continuous p) (cw : Continuous w) (surface : p R = 0)
    (mass : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => r * w r) (4 * Real.pi * r ^ 2 * (S r - p r)) r)
    (balance : ∀ r ∈ Ioo 0 R, HasDerivAt p (2 * (Q r - S r) / r) r) :
    ∫ r in (0 : ℝ)..R, (-(4 * Real.pi * r ^ 2 * S r) - 2 * w r) =
      -∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 *
        (S r * (5 / 9 + 2 / 3 * Real.log (R / r)) + Q r * (4 / 9 + 4 / 3 * Real.log (R / r))) := by
  set k : ℝ → ℝ := fun r => r * Real.log (R / r) with hk
  have ck : Continuous k := by
    have : k = fun r => R * -(r / R * Real.log (r / R)) := by
      ext r
      have : Real.log (R / r) = -Real.log (r / R) := by rw [← Real.log_inv, inv_div]
      simp only [hk, this]; field_simp
    rw [this]
    exact continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const R)).neg
  have i1 : IntervalIntegrable (fun r => -(4 * Real.pi * r ^ 2 * S r) - 2 * w r) volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e2 : (fun r => 4 * Real.pi * r ^ 2 *
      (S r * (5 / 9 + 2 / 3 * Real.log (R / r)) + Q r * (4 / 9 + 4 / 3 * Real.log (R / r)))) =
      fun r => 4 * Real.pi * r * (S r * (5 / 9 * r + 2 / 3 * k r) + Q r * (4 / 9 * r + 4 / 3 * k r)) := by
    ext r; simp only [hk]; ring
  have i2 : IntervalIntegrable (fun r => 4 * Real.pi * r ^ 2 *
      (S r * (5 / 9 + 2 / 3 * Real.log (R / r)) + Q r * (4 / 9 + 4 / 3 * Real.log (R / r)))) volume 0 R := by
    rw [e2]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  set F : ℝ → ℝ := fun r => 2 * w r * k r + 4 * Real.pi * (2 / 3 * r ^ 2 * k r + 2 / 9 * r ^ 3) * p r
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) hR.le
    (by fun_prop : Continuous F).continuousOn (fun r hr => ?_) (i1.add i2)
  · rw [intervalIntegral.integral_add i1 i2] at key
    have : F R - F 0 = 0 := by simp [F, hk, surface, hR.ne']
    linarith
  · have h0 : r ≠ 0 := hr.1.ne'
    have hl : HasDerivAt (fun r => Real.log (R / r)) (-(1 / r)) r := by
      have h := ((hasDerivAt_id r).fun_inv h0).const_mul R |>.log (by simp; exact ⟨hR.ne', h0⟩)
      refine (h.congr_of_eventuallyEq (.of_forall fun s => by simp [div_eq_mul_inv])).congr_deriv ?_
      simp only [id]; field_simp
    have h1 := ((mass r hr).fun_mul hl).const_mul 2
    have h2 := ((((hasDerivAt_pow 3 r).const_mul (2 / 3)).fun_mul hl).fun_add
      ((hasDerivAt_pow 3 r).const_mul (2 / 9))).const_mul (4 * Real.pi) |>.fun_mul (balance r hr)
    refine ((h1.fun_add h2).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [F, hk]; ring
    · push_cast; field_simp; ring

/-- **Null energy in every direction is enough in weak gravity**, with no condition on the mass. -/
theorem no_head_start_null {S Q p w : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (cS : Continuous S) (cQ : Continuous Q)
    (cp : Continuous p) (cw : Continuous w) (surface : p R = 0)
    (mass : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => r * w r) (4 * Real.pi * r ^ 2 * (S r - p r)) r)
    (balance : ∀ r ∈ Ioo 0 R, HasDerivAt p (2 * (Q r - S r) / r) r)
    (hS : ∀ r ∈ Icc 0 R, 0 ≤ S r) (hQ : ∀ r ∈ Icc 0 R, 0 ≤ Q r) :
    ∫ r in (0 : ℝ)..R, (-(4 * Real.pi * r ^ 2 * S r) - 2 * w r) ≤ 0 := by
  rw [null_ledger hR cS cQ cp cw surface mass balance, neg_nonpos]
  refine intervalIntegral.integral_nonneg hR.le fun r hr => ?_
  have hl : 0 ≤ Real.log (R / r) := by
    rcases hr.1.eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).mpr hr.2)
  have := hS r hr; have := hQ r hr; have := Real.pi_pos
  positivity

end Warp.HeadStart
