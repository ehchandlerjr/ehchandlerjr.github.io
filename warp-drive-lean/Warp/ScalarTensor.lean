import Warp.FastestRay

/-!
# Gravity with an extra field: the ray that is fastest for ever

Along a light ray, scalar-tensor gravity in four dimensions gives

  `φ r = T + (ω / φ) φ'² + φ''`,

where `φ` sets the local strength of gravity (large `φ`: weak), `ω` may depend on place, and `T` is the null energy of
matter.  A potential for the field drops out.  `f(R)` gravity is `ω = 0`, `φ = f'(R)`.  The term `φ''` has either sign, so point by
point the field can defocus light.
-/

open MeasureTheory Set

namespace Warp.Ray

variable {φ θ T ω : ℝ → ℝ} {c : ℝ}

/-- The combination that never grows: the front's spreading rate as seen by the rescaled metric `φ g`. -/
noncomputable def shifted (φ θ : ℝ → ℝ) (s : ℝ) : ℝ := (θ s + deriv φ s / φ s) / φ s

theorem shifted_rule (cφ : ContDiff ℝ 2 φ) (cθ : ContDiff ℝ 1 θ) (pos : ∀ s, 0 < φ s)
    (rule : ∀ s, deriv θ s ≤ -(θ s ^ 2 / 2) -
      (T s + ω s / φ s * deriv φ s ^ 2 + deriv (deriv φ) s) / φ s) (s : ℝ) :
    deriv (shifted φ θ) s ≤ -(φ s * shifted φ θ s ^ 2 / 2) -
      ((ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s) / φ s := by
  have hp := pos s
  have h1 : HasDerivAt φ (deriv φ s) s := (cφ.differentiable two_ne_zero s).hasDerivAt
  have cd : ContDiff ℝ 1 (deriv φ) := cφ.deriv'
  have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) s) s := (cd.differentiable one_ne_zero s).hasDerivAt
  have h3 : HasDerivAt θ (deriv θ s) s := (cθ.differentiable one_ne_zero s).hasDerivAt
  have h := (h3.fun_add (h2.fun_div h1 hp.ne')).fun_div h1 hp.ne'
  have e : deriv (shifted φ θ) s = _ := h.deriv
  rw [e]
  have r1 := rule s
  have : ((deriv θ s + (deriv (deriv φ) s * φ s - deriv φ s * deriv φ s) / φ s ^ 2) * φ s -
      (θ s + deriv φ s / φ s) * deriv φ s) / φ s ^ 2 =
      (deriv θ s + (deriv (deriv φ) s / φ s - (deriv φ s / φ s) ^ 2)
        - (θ s + deriv φ s / φ s) * (deriv φ s / φ s)) / φ s := by field_simp
  rw [this, shifted]
  have : -(φ s * ((θ s + deriv φ s / φ s) / φ s) ^ 2 / 2) -
      ((ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s) / φ s =
      (-((θ s + deriv φ s / φ s) ^ 2 / 2) - ((ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s)) / φ s := by
    field_simp
  rw [this]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have : (T s + ω s / φ s * deriv φ s ^ 2 + deriv (deriv φ) s) / φ s =
      T s / φ s + ω s * (deriv φ s / φ s) ^ 2 + deriv (deriv φ) s / φ s := by field_simp
  rw [this] at r1
  nlinarith

/-- **The extra field does not help.**  If gravity never becomes arbitrarily strong (`φ ≥ c > 0`), the field is healthy
(`ω ≥ -3/2`) and matter's null energy is never negative, then a front along a whole ray forces `T = 0`
everywhere on it, and `(ω + 3/2) φ'² = 0`. -/
theorem scalar_tensor_forever (cφ : ContDiff ℝ 2 φ) (cθ : ContDiff ℝ 1 θ) (hc : 0 < c)
    (low : ∀ s, c ≤ φ s) (healthy : ∀ s, -(3 / 2) ≤ ω s) (hT : ∀ s, 0 ≤ T s)
    (rule : ∀ s, deriv θ s ≤ -(θ s ^ 2 / 2) -
      (T s + ω s / φ s * deriv φ s ^ 2 + deriv (deriv φ) s) / φ s) :
    ∀ s, T s = 0 ∧ (ω s + 3 / 2) * deriv φ s ^ 2 = 0 := by
  have pos : ∀ s, 0 < φ s := fun s => hc.trans_le (low s)
  have hr := shifted_rule cφ cθ pos rule
  have good : ∀ s, 0 ≤ (ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s := fun s => by
    have := healthy s; have := hT s; have := pos s
    have : 0 ≤ ω s + 3 / 2 := by linarith
    positivity
  have cd : ContDiff ℝ 1 (deriv φ) := cφ.deriv'
  have c1 : ContDiff ℝ 1 φ := cφ.of_le one_le_two
  have smooth : ContDiff ℝ 1 (shifted φ θ) :=
    (cθ.add (cd.div c1 fun s => (pos s).ne')).div c1 fun s => (pos s).ne'
  have F : Front (2 / c) (fun _ => 0) (shifted φ θ) univ := ⟨by positivity, smooth, fun s _ => by
    have h1 := hr s
    have h2 := div_nonneg (good s) (pos s).le
    have h3 := mul_le_mul_of_nonneg_right (low s) (sq_nonneg (shifted φ θ s))
    have : shifted φ θ s ^ 2 / (2 / c) = c * shifted φ θ s ^ 2 / 2 := by field_simp
    rw [this]; linarith⟩
  have zero : ∀ s, shifted φ θ s = 0 := by
    have := forever_rigid continuous_const (integrable_zero ℝ ℝ volume) F
      (integral_nonneg fun _ => le_rfl)
    exact fun s => congrFun this.1 s
  intro s
  have h1 := hr s
  have : shifted φ θ = fun _ => 0 := funext zero
  rw [this] at h1
  simp only [deriv_const] at h1
  have h2 : ((ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s) / φ s ≤ 0 := by nlinarith
  have h3 : (ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 + T s / φ s = 0 := by
    refine le_antisymm ?_ (good s)
    by_contra hc'
    exact absurd h2 (not_le.mpr (div_pos (not_le.mp hc') (pos s)))
  have h4 : 0 ≤ (ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 :=
    mul_nonneg (by linarith [healthy s]) (sq_nonneg _)
  have h5 : 0 ≤ T s / φ s := div_nonneg (hT s) (pos s).le
  have h6 : T s / φ s = 0 := by linarith
  have h7 : (ω s + 3 / 2) * (deriv φ s / φ s) ^ 2 = 0 := by linarith
  refine ⟨by simpa [(pos s).ne'] using h6, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_eq_zero_iff] at h7
  exact h7.resolve_right (pow_ne_zero 2 (pos s).ne')

end Warp.Ray
