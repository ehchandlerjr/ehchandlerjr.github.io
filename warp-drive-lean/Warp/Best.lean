import Trunk.Fill
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The best arrangement when negative energy cannot be packed too tightly

Weak gravity, total mass zero, positive part on the rim `R`.  `f b` is the negative part per unit area of the light front, at
distance `b` from the path, at most `q`.  Its value for the head start is `4 log (R / b)`.
-/

open MeasureTheory Set Trunk

namespace Warp.Best

/-- The certificate at level `4 log (R / w)`. -/
theorem certificate {w R : ℝ} (hw : 0 < w) (hR : w ≤ R) :
    IntegrableOn (fun b => max (4 * Real.log (R / b) - 4 * Real.log (R / w)) 0 * (2 * Real.pi * b))
      (Ioc 0 R) ∧
    ∫ b in Ioc 0 R, max (4 * Real.log (R / b) - 4 * Real.log (R / w)) 0 * (2 * Real.pi * b) =
      2 * Real.pi * w ^ 2 := by
  have hR0 := hw.trans_le hR
  set g : ℝ → ℝ := fun b => max (4 * Real.log (R / b) - 4 * Real.log (R / w)) 0 * (2 * Real.pi * b)
  set G : ℝ → ℝ := fun b => 8 * Real.pi * (b * (Real.log w - Real.log b))
  have cG : Continuous G := by
    have : G = fun b => 8 * Real.pi * (b * Real.log w - b * Real.log b) := by ext b; simp only [G]; ring
    rw [this]
    exact continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
  have e1 : EqOn g G (Ioc 0 w) := fun b hb => by
    have : Real.log b ≤ Real.log w := Real.log_le_log hb.1 hb.2
    simp only [g, G]
    rw [Real.log_div hR0.ne' hb.1.ne', Real.log_div hR0.ne' hw.ne', max_eq_left (by linarith)]; ring
  have e2 : EqOn g (fun _ => 0) (Ioc w R) := fun b hb => by
    have h0 := hw.trans hb.1
    have : Real.log w ≤ Real.log b := Real.log_le_log hw hb.1.le
    simp only [g]
    rw [Real.log_div hR0.ne' h0.ne', Real.log_div hR0.ne' hw.ne', max_eq_right (by linarith), zero_mul]
  have i1 : IntegrableOn g (Ioc 0 w) := (cG.integrableOn_Ioc).congr_fun e1.symm measurableSet_Ioc
  have i2 : IntegrableOn g (Ioc w R) := (integrableOn_zero).congr_fun e2.symm measurableSet_Ioc
  have un := Ioc_union_Ioc_eq_Ioc hw.le hR
  refine ⟨un ▸ i1.union i2, ?_⟩
  rw [← un, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1 i2,
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioc e2,
    integral_zero, add_zero, ← intervalIntegral.integral_of_le hw.le]
  -- antiderivative: 4π b² (log w - log b) + 2π b²
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun b => b / 2 * G b + 2 * Real.pi * b ^ 2) hw.le (by fun_prop) (fun b hb => ?_)
    (cG.intervalIntegrable 0 w)
  · rw [key]; simp [G]
  · have h0 : b ≠ 0 := hb.1.ne'
    have h1 := ((hasDerivAt_pow 2 b).const_mul (4 * Real.pi)).fun_mul
      ((Real.hasDerivAt_log h0).const_sub (Real.log w))
    have h2 := h1.fun_add ((hasDerivAt_pow 2 b).const_mul (2 * Real.pi))
    refine (h2.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [G]; ring
    · simp only [G]; push_cast; field_simp; ring

/-- **No arrangement beats this.**  Negative part `E`, never denser than `q`, and `w` the radius of the disc that `E` fills at
that density.  The head start is at most `4 E (log (R / w) + 1/2)`. -/
theorem best_le {f : ℝ → ℝ} {q E w R : ℝ} (hw : 0 < w) (hR : w ≤ R)
    (hf : ∀ b ∈ Ioc 0 R, 0 ≤ f b ∧ f b ≤ q)
    (i1 : IntegrableOn (fun b => 4 * Real.log (R / b) * f b * (2 * Real.pi * b)) (Ioc 0 R))
    (i2 : IntegrableOn (fun b => f b * (2 * Real.pi * b)) (Ioc 0 R))
    (total : ∫ b in Ioc 0 R, f b * (2 * Real.pi * b) = E) (disc : Real.pi * w ^ 2 * q = E) :
    ∫ b in Ioc 0 R, 4 * Real.log (R / b) * f b * (2 * Real.pi * b) ≤
      4 * E * (Real.log (R / w) + 1 / 2) := by
  obtain ⟨i3, c⟩ := certificate hw hR
  have h := fill_le (4 * Real.log (R / w)) (ae_restrict_of_forall_mem measurableSet_Ioc fun b hb => by
      have := hb.1; have := Real.pi_pos; positivity)
    (ae_restrict_of_forall_mem measurableSet_Ioc hf) i1 i2 i3
  rw [total, c] at h
  linarith

/-- **And a full disc around the path reaches it.** -/
theorem best_eq {q E w R : ℝ} (hw : 0 < w) (hR : w ≤ R) (disc : Real.pi * w ^ 2 * q = E)
    (i2 : IntegrableOn (fun b => (if b < w then q else 0) * (2 * Real.pi * b)) (Ioc 0 R))
    (total : ∫ b in Ioc 0 R, (if b < w then q else 0) * (2 * Real.pi * b) = E) :
    ∫ b in Ioc 0 R, 4 * Real.log (R / b) * (if b < w then q else 0) * (2 * Real.pi * b) =
      4 * E * (Real.log (R / w) + 1 / 2) := by
  obtain ⟨i3, c⟩ := certificate hw hR
  have hR0 := hw.trans_le hR
  have h := fill_eq (k := fun b => 4 * Real.log (R / b)) (q := q)
    (f := fun b => if b < w then q else 0) (4 * Real.log (R / w))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun b hb => ⟨fun hk => ite_eq_left (by
      by_contra hc
      have : Real.log (R / b) ≤ Real.log (R / w) := by
        have := hb.1; have := not_lt.mp hc
        exact Real.log_le_log (by positivity) (by gcongr)
      linarith), fun hk => ite_eq_right fun hc => by
      have : Real.log (R / w) ≤ Real.log (R / b) := by
        have := hb.1
        exact Real.log_le_log (by positivity) (by gcongr)
      linarith⟩) i2 i3
  rw [total, c] at h
  rw [h]; linarith

end Warp.Best
