import Warp.Geometry
import Warp.Localized
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests: flat space and Alcubierre

These are checks on the definitions and theorems.  Nothing else imports this file.
-/

open Matrix

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Flat space -/

omit [Fintype n] in
theorem flat_hasShiftGradient : HasShiftGradient (fun (_ : Space n) (_ : n) => 0) fun _ => 0 :=
  fun _ _ _ => hasLineDerivAt_const' ..

theorem flat_density {κ : ℝ} (hκ : κ ≠ 0) (ρ : Space n → ℝ)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) (fun _ => 0) ρ) (x : Space n) :
    ρ x = 0 := by
  have h := hρ x
  simp [hamiltonian, extrinsicCurvature] at h
  tauto

/-! ## Alcubierre -/

/-- `β = v f(r)` along direction `a`, centred at the origin. -/
noncomputable def alcubierre (a : n) (v : ℝ) (f : ℝ → ℝ) : Space n → n → ℝ :=
  shiftAlong a fun x => v * f ‖x‖

/-- Its gradient: `∂ᵢ β_a = v f'(r) xᵢ / r`.  At `r = 0` Lean reads the division as `0`; that is
the right value there because `f` is constant near `0`, and `alcubierre_hasShiftGradient`
proves it. -/
noncomputable def alcubierreGrad (a : n) (v : ℝ) (f' : ℝ → ℝ) : Space n → Matrix n n ℝ :=
  fun x => Matrix.of fun i j => if j = a then v * (f' ‖x‖ * (x i / ‖x‖)) else 0

theorem hasLineDerivAt_norm {x : Space n} (hx : x ≠ 0) (i : n) :
    HasLineDerivAt ℝ (fun y : Space n => ‖y‖) (x i / ‖x‖) x (EuclideanSpace.single i 1) := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have h2 := h1.hasLineDerivAt (EuclideanSpace.single i 1)
  have hf : (fun y : Space n => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hf] at h2
  convert h2 using 1
  simp [Real.sqrt_sq (norm_nonneg x), EuclideanSpace.inner_single_right]
  field_simp

theorem alcubierre_hasShiftGradient (a : n) (v : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ r, 0 < r → HasDerivAt f (f' r) r)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ r, 0 ≤ r → r < ε → f r = f 0) :
    HasShiftGradient (alcubierre a v f) (alcubierreGrad a v f') := by
  intro x i j
  by_cases hj : j = a
  · simp only [alcubierre, shiftAlong, alcubierreGrad, Matrix.of_apply, ite_eq_left hj]
    by_cases hx : x = 0
    · subst hx
      have hc : HasLineDerivAt ℝ (fun _ : Space n => v * f 0) 0 0 (EuclideanSpace.single i 1) :=
        hasLineDerivAt_const' ..
      have := hc.congr_of_eventuallyEq (f₁ := fun y : Space n => v * f ‖y‖) (by
        filter_upwards [Metric.ball_mem_nhds (0 : Space n) hε] with y hy
        rw [h0 ‖y‖ (norm_nonneg y) (by simpa using hy)])
      simpa using this
    · have hr := norm_pos_iff.mpr hx
      have h1 := hasLineDerivAt_norm hx i
      have h2 : HasDerivAt f (f' ‖x‖) ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ := by
        simpa using hf _ hr
      exact (HasDerivAt.comp (0 : ℝ) h2 h1).const_mul v
  · simp only [alcubierre, shiftAlong, alcubierreGrad, Matrix.of_apply, ite_eq_right hj]
    exact hasLineDerivAt_const' ..

/-- The Alcubierre energy density in any dimension, with `κ` symbolic. -/
theorem alcubierre_density (κ : ℝ) (a : n) (v : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ r, 0 < r → HasDerivAt f (f' r) r)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ r, 0 ≤ r → r < ε → f r = f 0) (ρ : Space n → ℝ)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) (alcubierreGrad a v f') ρ)
    (x : Space n) :
    2 * κ * ρ x
      = -(1 / 2) * (v ^ 2 * f' ‖x‖ ^ 2 * (∑ i ∈ Finset.univ.erase a, x i ^ 2) / ‖x‖ ^ 2) := by
  rw [theorem1 κ a _ _ ρ (alcubierre_hasShiftGradient a v hf hε h0) hρ x]
  simp only [alcubierreGrad, Matrix.of_apply, ite_true, mul_pow, div_pow]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The formula in the handoff: three dimensions, `κ = 8π`. -/
theorem alcubierre_density_fin_three (v : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ r, 0 < r → HasDerivAt f (f' r) r)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ r, 0 ≤ r → r < ε → f r = f 0) (ρ : Space (Fin 3) → ℝ)
    (hρ : IsEulerianDensity (8 * Real.pi) (fun _ => 0) (fun _ => 1) (alcubierreGrad 0 v f') ρ)
    (x : Space (Fin 3)) :
    ρ x = -(1 / (32 * Real.pi)) * v ^ 2 * f' ‖x‖ ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2 := by
  have h := alcubierre_density _ 0 v hf hε h0 ρ hρ x
  have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [he, Finset.sum_pair (by decide)] at h
  have hπ := Real.pi_ne_zero
  have : ρ x = (2 * (8 * Real.pi) * ρ x) / (16 * Real.pi) := by field_simp; ring
  rw [this, h]
  ring

/-! ## The hypotheses are not vacuous

One explicit bubble satisfies the hypotheses of Theorems 1 and 2, and has negative energy
density somewhere. -/

/-- A smooth bubble profile: `1` for `r ≤ 1`, `0` for `r ≥ 2`. -/
noncomputable def profile (r : ℝ) : ℝ := Real.smoothTransition (2 - r)

theorem profile_contDiff : ContDiff ℝ 2 profile :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)

theorem profile_hasDerivAt (r : ℝ) : HasDerivAt profile (deriv profile r) r :=
  (profile_contDiff.differentiable two_ne_zero r).hasDerivAt

theorem profile_eq_one {r : ℝ} (h : r ≤ 1) : profile r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem profile_eq_zero {r : ℝ} (h : 2 ≤ r) : profile r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile_flat (r : ℝ) (_ : 0 ≤ r) (h : r < 1) : profile r = profile 0 := by
  rw [profile_eq_one h.le, profile_eq_one zero_le_one]

theorem bubble_hasShiftGradient (a : n) (v : ℝ) :
    HasShiftGradient (alcubierre a v profile) (alcubierreGrad a v (deriv profile)) :=
  alcubierre_hasShiftGradient a v (fun r _ => profile_hasDerivAt r) one_pos profile_flat

theorem bubble_contDiff (a : n) (v : ℝ) (j : n) :
    ContDiff ℝ 2 fun x => alcubierre a v profile x j := by
  by_cases hj : j = a
  · simp only [alcubierre, shiftAlong, ite_eq_left hj]
    refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun x => ?_)
    by_cases hx : x = 0
    · subst hx
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Space n) one_pos] with y hy
      exact profile_eq_one (by simpa using (Metric.mem_ball.mp hy).le)
    · exact profile_contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  · simp only [alcubierre, shiftAlong, ite_eq_right hj]
    exact contDiff_const

theorem bubble_hasCompactSupport (a : n) (v : ℝ) (j : n) :
    HasCompactSupport fun x => alcubierre a v profile x j := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 2) fun x hx => ?_
  have : 2 ≤ ‖x‖ := by simpa using (not_le.mp (by simpa using hx)).le
  simp [alcubierre, shiftAlong, profile_eq_zero this]

/-- If there are at least two directions and `v ≠ 0`, the bubble has negative energy density
somewhere.  (With one direction the density is identically zero.) -/
theorem bubble_exists_negative [Nontrivial n] {κ : ℝ} (hκ : 0 < κ) (a : n) {v : ℝ} (hv : v ≠ 0)
    (ρ : Space n → ℝ)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) (alcubierreGrad a v (deriv profile)) ρ) :
    ∃ x, ρ x < 0 := by
  obtain ⟨r, ⟨hr1, -⟩, hr⟩ := exists_hasDerivAt_eq_slope profile (deriv profile) one_lt_two
    profile_contDiff.continuous.continuousOn fun r _ => profile_hasDerivAt r
  rw [profile_eq_one le_rfl, profile_eq_zero le_rfl] at hr
  obtain ⟨i, hi⟩ := exists_ne a
  have hr0 : 0 < r := by linarith
  refine ⟨EuclideanSpace.single i r, ?_⟩
  have h := alcubierre_density κ a v (fun r _ => profile_hasDerivAt r) one_pos profile_flat ρ hρ
    (EuclideanSpace.single i r)
  have hn : ‖(EuclideanSpace.single i r : Space n)‖ = r := by simp [abs_of_pos hr0]
  have hs : ∑ k ∈ Finset.univ.erase a, (EuclideanSpace.single i r : Space n) k ^ 2 = r ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
  rw [hn, hs, hr] at h
  have hv2 : 0 < v ^ 2 := by positivity
  have h' : 2 * κ * ρ (EuclideanSpace.single i r) = -(1 / 2) * v ^ 2 := by
    rw [h]; field_simp; norm_num
  by_contra hc
  have := mul_nonneg (mul_pos two_pos hκ).le (not_lt.mp hc)
  linarith

/-! ## Counterexample: some falloff is necessary

The shift `β = x` (uniform expansion) has flat slices, unit lapse, no curl, and *positive*
energy density everywhere.  It violates only the falloff hypothesis of Theorem 2, and the
single-direction hypothesis of Theorem 1. -/

theorem expansion_hasShiftGradient : HasShiftGradient (fun (x : Space n) j => x j) fun _ => 1 := by
  intro x i j
  have h : HasFDerivAt (fun y : Space n => y j) (EuclideanSpace.proj j : Space n →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Space n →L[ℝ] ℝ).hasFDerivAt
  convert h.hasLineDerivAt (EuclideanSpace.single i 1) using 1
  simp [Matrix.one_apply, eq_comm]

theorem expansion_positive {κ : ℝ} (hκ : 0 < κ) (ρ : Space (Fin 3) → ℝ)
    (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) (fun _ => 1) ρ) (x : Space (Fin 3)) :
    0 < ρ x := by
  have h := hρ x
  have e : hamiltonian 0 (extrinsicCurvature 1 (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 6 := by
    rw [hamiltonian_flat_unit]
    norm_num [curlSq]
  rw [e] at h
  by_contra hc
  have := mul_nonneg (mul_pos two_pos hκ).le (neg_nonneg.mpr (not_lt.mp hc))
  linarith

/-! ## Localized devices exist if both signs of source are allowed -/

/-- There is a smooth effect that is `1` at the centre and zero outside radius `2`.  By
`localized_eq_zero` its source must be negative somewhere. -/
theorem localized_device_exists [Nonempty n] :
    ∃ u : Space n → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ u 0 = 1 ∧ ∃ x, lap u x < 0 := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have hc := bubble_contDiff a 1 a
  have hs := bubble_hasCompactSupport a 1 a
  have h1 : (fun x : Space n => alcubierre a 1 profile x a) 0 = 1 := by
    simp [alcubierre, shiftAlong, profile_eq_one]
  refine ⟨_, hc, hs, h1, ?_⟩
  by_contra hne
  have : Nonempty n := ⟨a⟩
  have h0 := localized_eq_zero hc hs fun x => not_lt.mp fun h => hne ⟨x, h⟩
  rw [h0] at h1
  simp at h1

end Warp
