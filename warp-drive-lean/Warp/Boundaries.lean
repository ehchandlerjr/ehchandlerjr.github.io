import Warp.AnyGravity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Where the boundary lies in two families of modified gravity

Each theorem is about one point of spacetime and one light ray `k`.  The numbers are contractions
with `k`: `matter` is `κ T(k,k)`, `slope` is `k·∇φ`, `hess` is `(∇∇φ)(k,k)`, `ricci` is `Ric(k,k)`.
The field equations are hypotheses.
-/

namespace Warp

/-! ## Gravity with one extra field `φ` (scalar-tensor; `f(R)` is `ω = 0`) -/

/-- What light rays see after rescaling the metric to `φ g`: `Ric(k,k)` of the rescaled metric.
Rescaling does not move light cones (`futureCone_rescale`), so a shortcut for light in one metric
is a shortcut in the other.  The formula is checked symbolically in four dimensions. -/
noncomputable def rescaledRicci (φ ricci hess slope : ℝ) : ℝ :=
  ricci - hess / φ + 3 / 2 * (slope / φ) ^ 2

/-- With the scalar-tensor field equation, the second derivatives of `φ` cancel. -/
theorem rescaledRicci_eq {φ ω matter ricci hess slope : ℝ} (hφ : φ ≠ 0)
    (field : φ * ricci = matter + ω / φ * slope ^ 2 + hess) :
    rescaledRicci φ ricci hess slope = matter / φ + (ω + 3 / 2) * (slope / φ) ^ 2 := by
  have : ricci = (matter + ω / φ * slope ^ 2 + hess) / φ := by
    rw [← field]; field_simp
  rw [rescaledRicci, this]; field_simp; ring

/-- **The boundary is exactly `ω = -3/2`.**  Every light ray is focused, whatever the ordinary
matter and however `φ` varies, if and only if `-3/2 ≤ ω`. -/
theorem scalarTensor_boundary (ω : ℝ) :
    (∀ φ matter ricci hess slope : ℝ, 0 < φ → 0 ≤ matter →
      φ * ricci = matter + ω / φ * slope ^ 2 + hess → 0 ≤ rescaledRicci φ ricci hess slope)
    ↔ -(3 / 2) ≤ ω := by
  constructor
  · intro h
    have := h 1 0 ω 0 1 one_pos le_rfl (by ring)
    norm_num [rescaledRicci] at this
    linarith
  · intro hω φ matter ricci hess slope hφ hm field
    rw [rescaledRicci_eq hφ.ne' field]
    have : 0 ≤ ω + 3 / 2 := by linarith
    positivity

/-- In the original metric the sign is not fixed, whatever `ω` is: the test that decides is the
rescaled one. -/
theorem original_metric_undecided (ω : ℝ) : ∃ φ matter ricci hess slope : ℝ, 0 < φ ∧ 0 ≤ matter ∧
    φ * ricci = matter + ω / φ * slope ^ 2 + hess ∧ ricci < 0 :=
  ⟨1, 0, -1, -1, 0, one_pos, le_rfl, by norm_num, by norm_num⟩

/-! ## Gravity with twist (Einstein–Cartan) -/

/-- **Spin against energy.**  For `n` unpolarised spinning particles per volume, twist subtracts
`α n²` from energy density and from pressure, so a light ray sees `(ε + p) - 2 α n²`.  Hot, dense
matter has `ε + p = c n^(4/3)`.  Light rays see negative energy exactly above the density where
`n^(2/3) = c / (2α)`. -/
theorem torsion_boundary {α c n : ℝ} (hα : 0 < α) (hn : 0 < n) :
    c * n ^ (4 / 3 : ℝ) - 2 * α * n ^ 2 < 0 ↔ c / (2 * α) < n ^ (2 / 3 : ℝ) := by
  have h1 : n ^ 2 = n ^ (4 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn, ← Real.rpow_natCast]; norm_num
  have h2 : 0 < n ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  rw [h1, div_lt_iff₀ (by positivity)]
  constructor <;> intro h
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) h2.le]
  · nlinarith [mul_lt_mul_of_pos_left h h2]

end Warp
