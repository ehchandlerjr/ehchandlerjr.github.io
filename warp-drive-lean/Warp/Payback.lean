import Warp.FastestRay
import Trunk.Peak

/-!
# How far away can the payback be?

A travelling device may gain time between two doors and lose it again beyond them, on the same line.  Suppose
null energy obeys a limit `∫ r g² ≥ -κ ∫ g'²`.  Then the payback must be near a door.
-/

open MeasureTheory Set

namespace Warp.Ray

variable {κ : ℝ} {r g : ℝ → ℝ}

/-- **What can be left unpaid.**  If `r` vanishes wherever the weight `g` is still at work outside the doors, the total
between them is at least `-κ ∫ g'²`. -/
theorem Limited.unpaid {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (h : Limited κ r) (hg : Test g)
    (one : ∀ s ∈ Icc 0 L, g s = 1) (clear : ∀ s ∉ Icc 0 L, g s ≠ 0 → r s = 0) :
    -κ * ∫ s, deriv g s ^ 2 ≤ ∫ s in (0 : ℝ)..L, r s := by
  have h1 := h g hg
  rw [← integral_add_compl measurableSet_Icc (hg.sq_int hr)] at h1
  have h2 : ∫ s in (Icc 0 L)ᶜ, r s * g s ^ 2 = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · by_cases h0 : g s = 0
      · simp [h0]
      · simp [clear s hs h0]
  have h3 : ∫ s in Icc 0 L, r s * g s ^ 2 = ∫ s in (0 : ℝ)..L, r s := by
    rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => by simp [one s hs]
  rw [h2, h3] at h1
  linarith

/-- No weight does better than a straight ramp: a weight that falls from `1` to `0` over a length `δ` has
`∫ g'² ≥ 1/δ` there. -/
theorem ramp {δ a : ℝ} (hδ : 0 < δ) (hg : Test g) (h1 : g a = 1) (h0 : g (a + δ) = 0) :
    1 / δ ≤ ∫ s in a..a + δ, deriv g s ^ 2 := by
  have cd := hg.1.continuous_deriv le_rfl
  have ftc : ∫ s in a..a + δ, deriv g s = -1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => hg.1.differentiable one_ne_zero s)
      (cd.intervalIntegrable _ _), h0, h1]; ring
  have key : 0 ≤ ∫ s in a..a + δ, (deriv g s + 1 / δ) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have e : ∫ s in a..a + δ, (deriv g s + 1 / δ) ^ 2 =
      (∫ s in a..a + δ, deriv g s ^ 2) + 2 / δ * (∫ s in a..a + δ, deriv g s) + 1 / δ := by
    have : (fun s => (deriv g s + 1 / δ) ^ 2) =
        fun s => (deriv g s ^ 2 + 2 / δ * deriv g s) + 1 / δ ^ 2 := by ext s; ring
    rw [this, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  rw [e, ftc] at key
  have : 2 / δ * -1 + 1 / δ = -(1 / δ) := by ring
  linarith

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- **The most a device of radius `R` can gain.**  `gain` is the head start of light passing at each place of the
cross-section, not positive on the rim `B`.  In weak gravity its Laplacian is the total of `r` between the doors.  If
that is nowhere below `-t`, the gain at the centre is at most `t R² / 4`.  `sq` is the squared distance from the centre. -/
theorem gain_le (V : Submodule ℝ C(X, ℝ)) (Lap : V →ₗ[ℝ] (X → ℝ)) (B : Set X)
    (peak : ∀ u : V, ∀ x ∉ B, (∀ y, u.1 y ≤ u.1 x) → Lap u x ≤ 0)
    (sq : V) (lap_sq : ∀ x, Lap sq x = 4) {R t : ℝ} (ht : 0 ≤ t) (rim : ∀ x ∈ B, sq.1 x ≤ R ^ 2)
    (gain : V) (edge : ∀ x ∈ B, gain.1 x ≤ 0) (rays : ∀ x ∉ B, -t ≤ Lap gain x)
    {o : X} (centre : sq.1 o = 0) : gain.1 o ≤ t * R ^ 2 / 4 := by
  have h := Trunk.no_peak V Lap B peak sq (fun x _ => by rw [lap_sq]; norm_num) (gain + (t / 4) • sq)
    (fun x hx => by
      rw [map_add, map_smul]
      have := rays x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lap_sq]; linarith)
    (c := t * R ^ 2 / 4) (fun x hx => by
      have h1 := edge x hx
      have h2 := mul_le_mul_of_nonneg_left (rim x hx) (by positivity : 0 ≤ t / 4)
      change gain.1 x + t / 4 * sq.1 x ≤ _
      linarith) o
  change gain.1 o + t / 4 * sq.1 o ≤ _ at h
  rw [centre] at h; linarith

/-- Read backwards, with `t = κ (1/δ₁ + 1/δ₂)`: payback must begin within `κ R² / (2 G)` of one of the doors. -/
theorem payback_near {κ R G δ₁ δ₂ : ℝ} (hκ : 0 ≤ κ) (hG : 0 < G) (h1 : 0 < δ₁) (h2 : 0 < δ₂)
    (gain : G ≤ κ * (1 / δ₁ + 1 / δ₂) * R ^ 2 / 4) : min δ₁ δ₂ ≤ κ * R ^ 2 / (2 * G) := by
  have hm : 0 < min δ₁ δ₂ := lt_min h1 h2
  have e1 := one_div_le_one_div_of_le hm (min_le_left δ₁ δ₂)
  have e2 := one_div_le_one_div_of_le hm (min_le_right δ₁ δ₂)
  have h3 : κ * (1 / δ₁ + 1 / δ₂) * R ^ 2 / 4 ≤ κ * R ^ 2 / (2 * min δ₁ δ₂) := by
    have : κ * (1 / δ₁ + 1 / δ₂) * R ^ 2 / 4 ≤ κ * (1 / min δ₁ δ₂ + 1 / min δ₁ δ₂) * R ^ 2 / 4 := by gcongr
    refine this.trans (le_of_eq ?_); field_simp; ring
  have h4 := gain.trans h3
  rw [le_div_iff₀ (by positivity)] at h4 ⊢
  linarith

end Warp.Ray
