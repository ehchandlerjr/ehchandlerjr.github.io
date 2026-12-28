import Warp.Bound

/-!
# One theorem for every device whose effect stays inside a box

`Δu` is the sum of the second derivatives of `u`.  In many laws a field `u` is tied to its source
by `Δu`:

* Newtonian gravity: `u` is the potential, `Δu` is `4πG` times mass density;
* the rate of time, static with flat slices: `u = N - 1`, `Δu` is `½ κ N (ρ + S)`, with `S` the sum
  of the pressures;
* electrostatics: `u` is minus the potential, `Δu` is proportional to charge density;
* steady heat flow: `u` is minus the temperature change, `Δu` is proportional to heating.

The theorems below are about `u` only.  Which law it belongs to is chosen afterwards.
-/

open MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the second derivatives. -/
noncomputable def lap (u : Space n → ℝ) (x : Space n) : ℝ := ∑ i, pd i (pd i u) x

theorem continuous_lap {u : Space n → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (lap u) := by
  have := fun i : n => continuous_pd (contDiff_pd hu i) i
  unfold lap; fun_prop

theorem integrable_pd_pd {u : Space n → ℝ} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (i : n) : Integrable (pd i (pd i u)) :=
  (continuous_pd (contDiff_pd hu i) i).integrable_of_hasCompactSupport
    (hasCompactSupport_pd (hasCompactSupport_pd hs i) i)

/-- **Every weight at once**, for this family of laws: `∫ φ Δu = ∫ u Δφ`. -/
theorem integral_weight_lap {u φ : Space n → ℝ} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hφ : ContDiff ℝ 2 φ) : ∫ x, lap u x * φ x = ∫ x, u x * lap φ x := by
  have h1 : ∀ i, ∫ x, pd i (pd i u) x * φ x = ∫ x, u x * pd i (pd i φ) x := fun i => by
    rw [integral_mul_pd (contDiff_pd hu i) (hasCompactSupport_pd hs i) (hφ.of_le one_le_two) i,
      integral_mul_pd (hu.of_le one_le_two) hs (contDiff_pd hφ i) i, neg_neg]
  have i1 : ∀ i ∈ Finset.univ, Integrable fun x => pd i (pd i u) x * φ x := fun i _ =>
    ((continuous_pd (contDiff_pd hu i) i).mul hφ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hasCompactSupport_pd hs i) i).mul_right
  have i2 : ∀ i ∈ Finset.univ, Integrable fun x => u x * pd i (pd i φ) x := fun i _ =>
    (hu.continuous.mul (continuous_pd (contDiff_pd hφ i) i)).integrable_of_hasCompactSupport
      hs.mul_right
  simp only [lap, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2]
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- The sources of a localized effect always add up to zero. -/
theorem integral_lap_eq_zero {u : Space n → ℝ} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    ∫ x, lap u x = 0 := by
  have h := integral_weight_lap hu hs (φ := fun _ => 1) contDiff_const
  have h0 : ∀ (i : n) (c : ℝ), pd i (fun _ : Space n => c) = fun _ => 0 := by
    intro i c; funext x; simp [pd]
  simpa [lap, h0] using h

/-- **A localized effect needs sources of both signs.**  If `u` vanishes outside a bounded region
and its source is nowhere negative, then `u` is zero everywhere: the device does nothing. -/
theorem localized_eq_zero [Nonempty n] {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hs : HasCompactSupport u) (h : ∀ x, 0 ≤ lap u x) : u = 0 := by
  have hc := continuous_lap hu
  have hi : Integrable (lap u) := by
    unfold lap
    exact integrable_finsetSum _ fun i _ => integrable_pd_pd hu hs i
  have hae := (integral_eq_zero_iff_of_nonneg h hi).mp (integral_lap_eq_zero hu hs)
  have h0 := (hc.ae_eq_iff_eq volume continuous_zero).mp hae
  -- the weight `φ = u` gives `∫ |∇u|² = 0`
  have hg : ∀ i, ∫ x, pd i u x * pd i u x = -∫ x, u x * pd i (pd i u) x := fun i =>
    integral_mul_pd (hu.of_le one_le_two) hs (contDiff_pd hu i) i
  have hgi : ∀ i, Integrable fun x => pd i u x * pd i u x := fun i =>
    ((contDiff_pd hu i).continuous.mul (contDiff_pd hu i).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_pd hs i).mul_right
  have hui : ∀ i ∈ Finset.univ, Integrable fun x => u x * pd i (pd i u) x := fun i _ =>
    (hu.continuous.mul (continuous_pd (contDiff_pd hu i) i)).integrable_of_hasCompactSupport
      hs.mul_right
  have hsum : ∑ i, ∫ x, pd i u x * pd i u x = 0 := by
    simp only [hg, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ hui]
    simp only [← Finset.mul_sum]
    have : ∀ x, ∑ i, pd i (pd i u) x = 0 := fun x => congrFun h0 x
    simp [this]
  have hz : ∀ i x, pd i u x = 0 := by
    intro i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      integral_nonneg fun x => mul_self_nonneg (pd i u x)).mp hsum i (Finset.mem_univ i)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (pd i u x)) (hgi i)).mp h1
    have h3 := (((contDiff_pd hu i).continuous.mul (contDiff_pd hu i).continuous).ae_eq_iff_eq
      volume continuous_zero).mp h2
    exact fun x => mul_self_eq_zero.mp (congrFun h3 x)
  -- no slope anywhere, and zero far away
  have hf : ∀ x, fderiv ℝ u x = 0 := by
    intro x
    refine ContinuousLinearMap.coe_injective ?_
    refine (EuclideanSpace.basisFun n ℝ).toBasis.ext fun i => ?_
    simpa [pd] using hz i x
  have hconst := is_const_of_fderiv_eq_zero (hu.differentiable two_ne_zero) hf
  obtain ⟨y, hy⟩ : ∃ y, u y = 0 := by
    by_contra hne
    have hne' : Function.support u = Set.univ :=
      Set.eq_univ_of_forall fun y hy => hne ⟨y, hy⟩
    have : tsupport u = Set.univ := by rw [tsupport, hne', closure_univ]
    exact noncompact_univ (Space n) (this ▸ hs)
  funext x
  rw [hconst x y, hy]; rfl

/-- **Time chamber.**  Static, flat slices, no shift; `N` is the local rate of time, equal to `1`
outside a bounded region.  If energy density plus the sum of pressures is nowhere negative, then
time runs at the normal rate everywhere inside too.  The field equation is a hypothesis. -/
theorem timeChamber_trivial [Nonempty n] {κ : ℝ} (hκ : 0 ≤ κ) {N ρ S : Space n → ℝ}
    (hN : ContDiff ℝ 2 fun x => N x - 1) (hs : HasCompactSupport fun x => N x - 1)
    (hNpos : ∀ x, 0 ≤ N x)
    (field : ∀ x, lap (fun y => N y - 1) x = κ / 2 * N x * (ρ x + S x))
    (sec : ∀ x, 0 ≤ ρ x + S x) (x : Space n) : N x = 1 := by
  have h := localized_eq_zero hN hs fun x => by
    rw [field x]; exact mul_nonneg (mul_nonneg (by linarith) (hNpos x)) (sec x)
  have := congrFun h x
  simp only [Pi.zero_apply] at this
  linarith

end Warp
