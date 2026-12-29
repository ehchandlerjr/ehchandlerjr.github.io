import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Heat engines between places with different clock rates

Energy `Q` measured on the spot, where clocks run at rate `c`, is worth `c Q` far away.  An engine takes heat `Q₁` at
temperature `T₁` and rate `c₁`, and gives off `Q₂` at `T₂` and rate `c₂`.  The only law used is that entropy
does not fall.  No law of gravity enters.
-/

namespace Thermo

variable {c₁ c₂ T₁ T₂ Q₁ Q₂ : ℝ}

/-- **The Carnot limit with clocks.**  What counts is `clock rate × temperature`. -/
theorem carnot_clock (h2 : 0 ≤ c₂) (t2 : 0 < T₂) (t1 : 0 < T₁) (entropy : Q₁ / T₁ ≤ Q₂ / T₂) :
    c₁ * Q₁ - c₂ * Q₂ ≤ Q₁ / T₁ * (c₁ * T₁ - c₂ * T₂) := by
  have h := mul_le_mul_of_nonneg_left entropy (mul_nonneg h2 t2.le)
  have e1 : c₂ * T₂ * (Q₂ / T₂) = c₂ * Q₂ := by field_simp
  have e2 : Q₁ / T₁ * (c₁ * T₁ - c₂ * T₂) = c₁ * Q₁ - c₂ * T₂ * (Q₁ / T₁) := by field_simp
  rw [e1] at h; rw [e2]; linarith

/-- An ideal engine reaches it. -/
theorem carnot_clock_eq (t2 : T₂ ≠ 0) (t1 : T₁ ≠ 0) (entropy : Q₁ / T₁ = Q₂ / T₂) :
    c₁ * Q₁ - c₂ * Q₂ = Q₁ / T₁ * (c₁ * T₁ - c₂ * T₂) := by
  have e : Q₂ = Q₁ / T₁ * T₂ := by rw [entropy]; field_simp
  rw [e]; field_simp

/-- **When there is no work to be had** (Tolman).  An ideal engine gives nothing exactly when `c₁ T₁ = c₂ T₂`: heat at rest is
hotter where clocks are slower. -/
theorem no_work_iff (hQ : 0 < Q₁) (t2 : T₂ ≠ 0) (t1 : 0 < T₁) (entropy : Q₁ / T₁ = Q₂ / T₂) :
    c₁ * Q₁ - c₂ * Q₂ = 0 ↔ c₁ * T₁ = c₂ * T₂ := by
  rw [carnot_clock_eq t2 t1.ne' entropy, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

/-- **A slow place is a better heat sink.**  With both ends at the same temperature and the hot end far away (`c₁ = 1`), an ideal
engine turns the fraction `1 - c₂` of the heat into work. -/
theorem slow_sink (t : T₁ ≠ 0) (entropy : Q₁ / T₁ = Q₂ / T₁) : 1 * Q₁ - c₂ * Q₂ = (1 - c₂) * Q₁ := by
  rw [carnot_clock_eq t t entropy]; field_simp

end Thermo
