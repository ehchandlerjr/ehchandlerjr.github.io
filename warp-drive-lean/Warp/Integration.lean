import Warp.Bound

/-!
# Theorem 2 and its consequences

`theorem2` is the master identity (`Master.lean`) with weight `1`.
-/

open Matrix MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 2**, proved. -/
theorem theorem2 : Theorem2 n := by
  intro κ β A ρ hβ hs hA hρ
  have hAc := continuous_gradient hβ hA
  have hAs := gradient_hasCompactSupport hβ hs hA
  have hJi : Integrable fun x => J (A x) :=
    (by unfold J; fun_prop : Continuous fun x => J (A x)).integrable_of_hasCompactSupport
      (hAs.comp_left (g := J) (by simp [J]))
  have hCi : Integrable fun x => curlSq (A x) :=
    (by unfold curlSq; fun_prop : Continuous fun x => curlSq (A x)).integrable_of_hasCompactSupport
      (hAs.comp_left (g := curlSq) (by simp [curlSq]))
  have hρ' : (fun x => 2 * κ * ρ x) = fun x => J (A x) - 1 / 2 * curlSq (A x) := by
    funext x; rw [hρ x, hamiltonian_flat_unit, J]
  refine ⟨by rw [hρ']; exact hJi.sub (hCi.const_mul _), hCi, ?_⟩
  rw [← integral_const_mul, hρ', integral_sub hJi (hCi.const_mul _),
    integral_J_eq_zero hβ hs hA, integral_const_mul]
  ring

/-- The energy density of a `C²` shift is continuous. -/
theorem continuous_density {κ : ℝ} (hκ : κ ≠ 0) {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    {ρ : Space n → ℝ} (hβ : ∀ j, ContDiff ℝ 1 fun x => β x j) (hA : HasShiftGradient β A)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ) : Continuous ρ := by
  have hAc : Continuous A := by
    refine continuous_matrix fun i j => ?_
    have : (fun x => A x i j)
        = fun x => fderiv ℝ (fun y => β y j) x (EuclideanSpace.single i 1) := by
      funext x
      exact (hA x i j).unique
        ((((hβ j).differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt _)
    rw [this]
    exact ((hβ j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have : ρ = fun x => hamiltonian 0 (extrinsicCurvature 1 (A x)) / (2 * κ) := by
    funext x
    rw [← hρ x]
    field_simp
  rw [this]
  unfold hamiltonian extrinsicCurvature
  fun_prop

/-- The physical consequence of Theorem 2. -/
theorem theorem2Consequence_of_theorem2 (h : Theorem2 n) : Theorem2Consequence n := by
  intro κ β A ρ hκ hβ hs hA hρ
  obtain ⟨hi, -, he⟩ := h κ β A ρ hβ hs hA hρ
  have hκ' : 0 < 2 * κ := by positivity
  have hcurl : 0 ≤ ∫ x, curlSq (A x) := integral_nonneg fun x => curlSq_nonneg _
  have hle : ∫ x, ρ x ≤ 0 := by
    by_contra hc
    have := mul_pos hκ' (not_le.mp hc)
    linarith
  refine ⟨hle, fun hpos => ?_⟩
  have hiρ : Integrable ρ := by
    have := hi.const_mul (2 * κ)⁻¹
    simpa [← mul_assoc, hκ.ne'] using this
  have hz : ∫ x, ρ x = 0 := le_antisymm hle (integral_nonneg hpos)
  have hae := (integral_eq_zero_iff_of_nonneg hpos hiρ).mp hz
  have hc := continuous_density hκ.ne' (fun j => (hβ j).of_le one_le_two) hA hρ
  exact congrFun ((hc.ae_eq_iff_eq volume continuous_zero).mp hae)

/-- **Changing the lapse does not help on flat slices.**  For any lapse that is
never zero, a compactly supported `C²` shift with `ρ ≥ 0` everywhere has `ρ = 0` everywhere.
Nothing is assumed about the smoothness of `N`.  (The bound on *total* energy does not carry
over: see `HYPOTHESES.md`.) -/
theorem density_zero_any_lapse_of_theorem2 (h : Theorem2 n)
    {κ : ℝ} (hκ : 0 < κ) {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    {N ρ : Space n → ℝ} (hN : ∀ x, N x ≠ 0)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hs : ∀ j, HasCompactSupport fun x => β x j)
    (hA : HasShiftGradient β A) (hρ : IsEulerianDensity κ (fun _ => 0) N A ρ)
    (hpos : ∀ x, 0 ≤ ρ x) (x : Space n) : ρ x = 0 := by
  have hρ' : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A fun x => N x ^ 2 * ρ x := by
    intro x
    have e := hρ x
    rw [hamiltonian_flat_lapse] at e
    have := hN x
    calc 2 * κ * (N x ^ 2 * ρ x) = N x ^ 2 * (2 * κ * ρ x) := by ring
      _ = _ := by rw [e]; field_simp
  have hz := (theorem2Consequence_of_theorem2 h κ β A _ hκ hβ hs hA hρ').2
    (fun x => mul_nonneg (sq_nonneg _) (hpos x)) x
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 (hN x))

theorem theorem2Consequence : Theorem2Consequence n :=
  theorem2Consequence_of_theorem2 theorem2

end Warp
