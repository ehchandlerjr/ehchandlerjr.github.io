import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The slow-clock trip: the least it costs with any engine

No engine is assumed.  A ship carries its own fuel, starts at rest, and ends at rest.  Whatever it throws out has energy at
least as large as its momentum (`c = 1`).  Energy and momentum are conserved.  Flat space.
-/

open MeasureTheory Set

namespace Warp.Trip

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One phase: from `(E, p)` to `(E', p')`, throwing out the difference. -/
def Burn (E : ℝ) (p : V) (E' : ℝ) (p' : V) : Prop := ‖p - p'‖ ≤ E - E'

omit [InnerProductSpace ℝ V] in
/-- Many burns in a row count as one. -/
theorem Burn.trans {E E' E'' : ℝ} {p p' p'' : V} (h : Burn E p E' p') (h' : Burn E' p' E'' p'') :
    Burn E p E'' p'' := by
  have := norm_add_le (p - p') (p' - p'')
  rw [sub_add_sub_cancel] at this
  unfold Burn at *; linarith

/-- **Any engine.**  Start at rest with mass `m₀`, reach speed `tanh η` in direction `n` with mass `m₁`, stop with mass
`m₂`.  Then `m₂ e^(2η) ≤ m₀`. -/
theorem mass_ratio {m₀ m₁ m₂ η : ℝ} {n : V} (hn : ‖n‖ = 1)
    (up : Burn m₀ (0 : V) (m₁ * Real.cosh η) ((m₁ * Real.sinh η) • n))
    (down : Burn (m₁ * Real.cosh η) ((m₁ * Real.sinh η) • n) m₂ (0 : V)) :
    m₂ * Real.exp (2 * η) ≤ m₀ := by
  unfold Burn at up down
  rw [zero_sub, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs] at up
  rw [sub_zero, norm_smul, hn, mul_one, Real.norm_eq_abs] at down
  have h1 : m₁ * Real.exp η ≤ m₀ := by
    have := le_abs_self (m₁ * Real.sinh η)
    rw [← Real.cosh_add_sinh]; linarith
  have h2 : m₂ ≤ m₁ * Real.exp (-η) := by
    have := le_abs_self (m₁ * Real.sinh η)
    rw [← Real.cosh_sub_sinh]; linarith
  have e : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [← Real.exp_add]; ring_nf
  have e' : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  calc m₂ * Real.exp (2 * η) ≤ m₁ * Real.exp (-η) * Real.exp (2 * η) := by gcongr
    _ = m₁ * Real.exp η * (Real.exp (-η) * Real.exp η) := by rw [e]; ring
    _ ≤ m₀ := by rw [e', mul_one]; exact h1

/-- **The least time on board.**  `y` is the ship's rapidity against its own time.  A trip of length `D` with mass ratio at
most `R` takes at least `2 D / (√R - 1/√R)` on board, whatever the flight plan. -/
theorem ship_time {y : ℝ → ℝ} (cy : Continuous y) {T D R : ℝ} (hT : 0 ≤ T) (hR : 1 < R)
    (dist : D ≤ ∫ s in (0 : ℝ)..T, Real.sinh (y s))
    (fuel : ∀ s ∈ Icc 0 T, Real.exp (2 * y s) ≤ R) : 2 * D / (√R - 1 / √R) ≤ T := by
  have hq : 1 < √R := by rw [Real.lt_sqrt zero_le_one]; simpa
  have h0 : 0 < √R := by linarith
  have hpos : 0 < √R - 1 / √R := by
    have : 1 / √R < 1 := (div_lt_one h0).mpr hq
    linarith
  have bound : ∀ s ∈ Icc 0 T, Real.sinh (y s) ≤ (√R - 1 / √R) / 2 := fun s hs => by
    have h1 : Real.exp (y s) ≤ √R := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_natCast_mul]; exact_mod_cast fuel s hs
    have h2 : 1 / √R ≤ Real.exp (-y s) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) h1
    rw [Real.sinh_eq]; linarith
  have := intervalIntegral.integral_mono_on (μ := volume) hT ((Real.continuous_sinh.comp cy).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have h : D ≤ T * ((√R - 1 / √R) / 2) := dist.trans this
  rw [div_le_iff₀ hpos]
  linarith

end Warp.Trip
