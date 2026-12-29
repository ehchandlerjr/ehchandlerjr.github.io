import Trunk.Fill
import Mathlib.MeasureTheory.Measure.Count

/-!
# Sites on a surface, coldest limit

Each site `i` holds up to `q` and binds with strength `k i`.  A fixed amount `n` is shared out.  No binding model is
assumed: only a cap per site and strengths that do not depend on what the neighbours hold.
-/

open MeasureTheory

namespace Thermo

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **The strongest total binding fills the strongest sites first.**  For any level `l`, no sharing-out binds more than
`l n + q ∑ (k - l)⁺`. -/
theorem strongest_first (k f : ι → ℝ) (q l : ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ q) :
    ∑ i, k i * f i ≤ l * ∑ i, f i + q * ∑ i, max (k i - l) 0 := by
  have := Trunk.fill_le (μ := Measure.count) (k := k) (a := fun _ => 1) (f := f) (q := q) l
    (.of_forall fun _ => zero_le_one) (.of_forall hf) .of_finite .of_finite .of_finite
  simpa [integral_count] using this

end Thermo
