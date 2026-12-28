import Warp.Algebra
import Warp.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layers 5 and 6: geometry and physics, and Theorem 1
-/

open Matrix

namespace Warp

section Pointwise

variable {n : Type*} [Fintype n]

/-- The sign convention for `K` does not matter. -/
theorem hamiltonian_neg (R : ℝ) (K : Matrix n n ℝ) : hamiltonian R (-K) = hamiltonian R K := by
  simp [hamiltonian]

/-- Second formulation: `K_ij K^ij` as the explicit sum over components. -/
theorem hamiltonian_eq_sum (R : ℝ) (K : Matrix n n ℝ) :
    hamiltonian R K = R + (∑ i, K i i) ^ 2 - ∑ i, ∑ j, K i j ^ 2 := by
  rw [hamiltonian, trace_mul_transpose_self]
  simp only [trace, diag_apply, sq]

theorem curlSq_nonneg (A : Matrix n n ℝ) : 0 ≤ curlSq A :=
  mul_nonneg (by norm_num) (trace_mul_transpose_self_nonneg _)

/-- General lapse `N` and spatial curvature `R`.  Of the three terms, only the last has a sign:
`R` is free, and `(tr A)² - tr(A²)` is a divergence that `1 / N²` stops from integrating to zero
unless `N` is constant.  `N ≠ 0` is not needed to prove this, only for it to mean anything. -/
theorem hamiltonian_extrinsicCurvature (R N : ℝ) (A : Matrix n n ℝ) :
    hamiltonian R (extrinsicCurvature N A)
      = R + (1 / N ^ 2) * ((trace A) ^ 2 - trace (A * A)) - (1 / (2 * N ^ 2)) * curlSq A := by
  have h := warp_core A
  have hs : (A + Aᵀ)ᵀ = A + Aᵀ := by rw [transpose_add, transpose_transpose, add_comm]
  have ht : trace (A + Aᵀ) = 2 * trace A := by rw [trace_add, trace_transpose]; ring
  simp only [hamiltonian, extrinsicCurvature, curlSq, transpose_smul, hs, smul_mul_smul_comm,
    trace_smul, smul_eq_mul, ht]
  have e : trace ((A - Aᵀ) * (A - Aᵀ)ᵀ) = 4 * ((trace A) ^ 2 - trace (A * A))
      - (4 * (trace A) ^ 2 - trace ((A + Aᵀ) * (A + Aᵀ))) := by linarith
  rw [e]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp
    ring

/-- What flat slices and unit lapse buy: a pure divergence minus a square. -/
theorem hamiltonian_flat_unit (A : Matrix n n ℝ) :
    hamiltonian 0 (extrinsicCurvature 1 A)
      = ((trace A) ^ 2 - trace (A * A)) - (1 / 2) * curlSq A := by
  rw [hamiltonian_extrinsicCurvature]; norm_num

/-- On flat slices the lapse only rescales the energy density by the positive factor `1 / N²`.
It cannot change its sign at any point. -/
theorem hamiltonian_flat_lapse (N : ℝ) (A : Matrix n n ℝ) :
    hamiltonian 0 (extrinsicCurvature N A)
      = (1 / N ^ 2) * hamiltonian 0 (extrinsicCurvature 1 A) := by
  rw [hamiltonian_flat_unit, hamiltonian_extrinsicCurvature]
  ring

/-- In three dimensions `curlSq` is the squared length of the usual curl. -/
theorem curlSq_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    curlSq A = (A 1 2 - A 2 1) ^ 2 + (A 2 0 - A 0 2) ^ 2 + (A 0 1 - A 1 0) ^ 2 := by
  rw [curlSq, trace_mul_transpose_self]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.transpose_apply]
  ring

/-- Theorem 1 as pure algebra: only column `a` of the gradient is nonzero. -/
theorem hamiltonian_single_column (a : n) [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ i j, j ≠ a → A i j = 0) :
    hamiltonian 0 (extrinsicCurvature 1 A)
      = -(1 / 2) * ∑ i ∈ Finset.univ.erase a, (A i a) ^ 2 := by
  have col : ∀ f : n → ℝ, (∀ j, j ≠ a → f j = 0) → ∑ j, f j = f a := fun f hf =>
    Finset.sum_eq_single a (fun j _ hj => hf j hj) (fun h => absurd (Finset.mem_univ a) h)
  have h1 : trace A = A a a := col _ fun j hj => hA j j hj
  have h2 : trace (A * A) = A a a ^ 2 := by
    have : trace (A * A) = ∑ i, ∑ j, A i j * A j i := rfl
    rw [this, col _ fun i hi => Finset.sum_eq_zero fun j _ => by rw [hA j i hi, mul_zero],
      col _ fun j hj => by rw [hA a j hj, zero_mul], sq]
  have h3 : trace (A * Aᵀ) = ∑ i, A i a ^ 2 := by
    rw [trace_mul_transpose_self]
    exact Finset.sum_congr rfl fun i _ => by
      rw [col _ fun j hj => by rw [hA i j hj, zero_mul], sq]
  have h4 : trace (Aᵀ * A) = ∑ i, A i a ^ 2 := by rw [trace_mul_comm, h3]
  have h5 : trace (Aᵀ * Aᵀ) = A a a ^ 2 := by rw [trace_transpose_mul, h2]
  rw [hamiltonian_flat_unit, curlSq, h1, h2]
  simp only [transpose_sub, transpose_transpose, sub_mul, mul_sub, trace_sub, h2, h3, h4, h5]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  ring

end Pointwise

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem hasLineDerivAt_const' (c : ℝ) (x v : Space n) :
    HasLineDerivAt ℝ (fun _ : Space n => c) 0 x v := by
  simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) c

/-- **Theorem 1**, proved. -/
theorem theorem1 : Theorem1 n := by
  intro κ a b A ρ hA hρ x
  rw [hρ x]
  refine hamiltonian_single_column a (A x) fun i j hj => ?_
  have h := hA x i j
  simp only [shiftAlong, ite_eq_right hj] at h
  exact h.unique (hasLineDerivAt_const' ..)

/-- Theorem 1 with the sign: `κ > 0` forces `ρ ≤ 0` at every point. -/
theorem theorem1_nonpos {κ : ℝ} (hκ : 0 < κ) (a : n) (b : Space n → ℝ)
    (A : Space n → Matrix n n ℝ) (ρ : Space n → ℝ)
    (hA : HasShiftGradient (shiftAlong a b) A)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ) (x : Space n) : ρ x ≤ 0 := by
  have h := theorem1 κ a b A ρ hA hρ x
  have hs : 0 ≤ ∑ i ∈ Finset.univ.erase a, (A x i a) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra hc
  have := mul_pos (mul_pos two_pos hκ) (not_le.mp hc)
  linarith

/-- For differentiable shifts the gradient exists, and is the one Mathlib's `fderiv` gives. -/
theorem hasShiftGradient_fderiv (β : Space n → n → ℝ)
    (hβ : ∀ j, Differentiable ℝ fun x => β x j) :
    HasShiftGradient β
      fun x => Matrix.of fun i j => fderiv ℝ (fun y => β y j) x (EuclideanSpace.single i 1) :=
  fun x _ j => ((hβ j) x).hasFDerivAt.hasLineDerivAt _

end Warp
