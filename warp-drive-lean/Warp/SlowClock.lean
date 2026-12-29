import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Slowing clocks with ordinary matter, and what it costs

Lengths and masses in the same unit (`G = c = 1`).  `s` is the fraction by which a clock is slowed.
-/

open MeasureTheory

namespace Warp.SlowClock

/-- **Weak gravity, matter in any shape.**  Clocks at a point are slowed by the total of mass over distance.  If all of the
matter is at least `R` away (the room is empty), mass `M` slows them by at most `M / R`; a round shell reaches it. -/
theorem price {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {d : X → ℝ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ x, R ≤ d x) (i : Integrable (fun x => 1 / d x) m) :
    (∫ x, 1 / d x ∂m) * R ≤ m.real Set.univ := by
  have h := integral_mono i (integrable_const (1 / R)) fun x => one_div_le_one_div_of_le hR (hd x)
  rw [integral_const, smul_eq_mul] at h
  have := mul_le_mul_of_nonneg_right h hR.le
  rwa [mul_assoc, one_div_mul_cancel hR.ne', mul_one] at this

/-- **Any strength, round shell.**  Inside a shell of mass `M` and radius `R` clocks run at rate `c = √(1 - 2M/R)`, so the rate `c`
costs exactly `M = R (1 - c²) / 2`. -/
theorem shell {M R c : ℝ} (hR : 0 < R) (hM : 2 * M ≤ R) (hc : c = √(1 - 2 * M / R)) :
    M = R * (1 - c ^ 2) / 2 := by
  rw [hc, Real.sq_sqrt (by rw [sub_nonneg, div_le_one hR]; exact hM)]
  field_simp; ring

/-- **Moving does the same more cheaply.**  A cabin of mass `m` moving so that its clocks run at rate `c` carries energy
`(1/c - 1) m`.  That is less than the shell's mass exactly when `2 m < R c (1 + c)`. -/
theorem moving_cheaper_iff {m R c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    (1 / c - 1) * m < R * (1 - c ^ 2) / 2 ↔ 2 * m < R * (c * (1 + c)) := by
  have e : R * (1 - c ^ 2) / 2 - (1 / c - 1) * m = (1 - c) / (2 * c) * (R * (c * (1 + c)) - 2 * m) := by
    field_simp; ring
  have p : 0 < (1 - c) / (2 * c) := div_pos (by linarith) (by linarith)
  rw [← sub_pos, e, mul_pos_iff_of_pos_left p, sub_pos]

/-- A cabin that is not a black hole has `2 m < R`.  So moving always wins as long as clocks are slowed by no more than a
third. -/
theorem moving_cheaper {m R c : ℝ} (hc : 2 / 3 ≤ c) (h1 : c < 1) (hR : 0 < R) (cabin : 2 * m < R) :
    (1 / c - 1) * m < R * (1 - c ^ 2) / 2 := by
  rw [moving_cheaper_iff (by linarith) h1]
  nlinarith [mul_pos hR (show (0 : ℝ) < c * (1 + c) - 1 by nlinarith)]

end Warp.SlowClock
