import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Filling the best places first

Places carry a value `k` and a size `a`.  Something is spread over them with density `f`, at most `q` anywhere.  How
much value can a fixed amount collect?  Any level `l` gives a limit, and filling every place worth more than `l`
to the cap reaches it.  This is a pair of dual problems: `l` is the price of one more unit.
-/

open MeasureTheory

namespace Trunk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {k a f : X → ℝ} {q : ℝ}

/-- **Any level is a limit.** -/
theorem fill_le (l : ℝ) (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ q)
    (i1 : Integrable (fun x => k x * f x * a x) μ) (i2 : Integrable (fun x => f x * a x) μ)
    (i3 : Integrable (fun x => max (k x - l) 0 * a x) μ) :
    ∫ x, k x * f x * a x ∂μ ≤ l * ∫ x, f x * a x ∂μ + q * ∫ x, max (k x - l) 0 * a x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul l) (i3.const_mul q)]
  refine integral_mono_ae i1 ((i2.const_mul l).add (i3.const_mul q)) ?_
  filter_upwards [ha, hf] with x h0 ⟨h1, h2⟩
  have : (k x - l) * f x ≤ q * max (k x - l) 0 := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (k x - l) 0) h1
    have h4 := mul_le_mul_of_nonneg_left h2 (le_max_right (k x - l) 0)
    linarith
  have := mul_le_mul_of_nonneg_right this h0
  linarith

/-- **Filling the best places first reaches it.** -/
theorem fill_eq (l : ℝ) (hf : ∀ᵐ x ∂μ, (l < k x → f x = q) ∧ (k x < l → f x = 0))
    (i2 : Integrable (fun x => f x * a x) μ) (i3 : Integrable (fun x => max (k x - l) 0 * a x) μ) :
    ∫ x, k x * f x * a x ∂μ = l * ∫ x, f x * a x ∂μ + q * ∫ x, max (k x - l) 0 * a x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul l) (i3.const_mul q)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x ⟨h1, h2⟩
  rcases lt_trichotomy (k x) l with h | h | h
  · rw [h2 h, max_eq_right (by linarith)]; ring
  · rw [h]; simp; ring
  · rw [h1 h, max_eq_left (by linarith)]; ring

end Trunk
