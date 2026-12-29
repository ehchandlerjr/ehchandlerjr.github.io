import Trunk.Peak
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Steady diffusion through linked compartments

`u i` is the concentration (or temperature) in compartment `i`; `w i j ≥ 0` is the exchange rate between `i` and
`j`.  In a steady state what flows in equals what is used up.
-/

namespace Thermo

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

/-- Net inflow to a compartment. -/
def inflow (w : ι → ι → ℝ) : (⊤ : Submodule ℝ C(ι, ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun u i := ∑ j, w i j * (u.1 j - u.1 i)
  map_add' u v := by
    ext i; simp only [Submodule.coe_add, _root_.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c u := by
    ext i; simp only [Submodule.coe_smul, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

omit [DiscreteTopology ι] in
/-- **Where a substance is only used up, it is never more concentrated than in the reservoirs `B`.** -/
theorem steady_le (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (B : Set ι)
    (φ : (⊤ : Submodule ℝ C(ι, ℝ))) (tied : ∀ i ∉ B, 0 < inflow w φ i)
    (u : (⊤ : Submodule ℝ C(ι, ℝ))) (used : ∀ i ∉ B, 0 ≤ inflow w u i) {c : ℝ}
    (reservoirs : ∀ i ∈ B, u.1 i ≤ c) (i : ι) : u.1 i ≤ c :=
  Trunk.no_peak ⊤ (inflow w) B (fun v x _ h => Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw x j) (by linarith [h j])) φ tied u used reservoirs i

/-- The test function exists: two reservoirs with one compartment between them. -/
example : ∃ φ : (⊤ : Submodule ℝ C(Fin 3, ℝ)), ∀ i ∉ ({0, 2} : Set (Fin 3)),
    0 < inflow (fun _ _ => 1) φ i := by
  refine ⟨⟨⟨![1, 0, 1], continuous_of_discreteTopology⟩, trivial⟩, fun i hi => ?_⟩
  fin_cases i <;> simp_all [inflow, Fin.sum_univ_three]

end Thermo
