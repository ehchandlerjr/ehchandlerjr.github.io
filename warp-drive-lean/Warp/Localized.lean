import Warp.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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

/-- **Time chamber, tested only with light rays.**  The weakest standard energy condition asks that
no light ray see negative energy.  Along direction `i` that says `0 ≤ ΔN - ∂ᵢ∂ᵢN` here.  Asking it
for the coordinate directions alone already forces normal time everywhere. -/
theorem timeChamber_null (hn : 2 ≤ Fintype.card n) {N : Space n → ℝ}
    (hN : ContDiff ℝ 2 fun x => N x - 1) (hs : HasCompactSupport fun x => N x - 1)
    (null : ∀ i x, 0 ≤ lap (fun y => N y - 1) x - pd i (pd i fun y => N y - 1) x)
    (x : Space n) : N x = 1 := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have h := localized_eq_zero hN hs fun x => by
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => null i x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    change 0 ≤ _ - lap (fun y => N y - 1) x at hsum
    have hn' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have := congrFun h x
  simp only [Pi.zero_apply] at this
  linarith

/-! ## Curved space -/

/-- **Curved space, still boxed in.**  Space is stretched by the factor `ψ²` in every direction,
not moving, in three dimensions.  Einstein's equation then says `κ ρ ψ⁵ = -4 Δψ`.  If the stretching
stops outside a bounded region and energy is nowhere negative, there is no stretching at all.
A special case of the positive mass theorem, by the same argument as every other device here. -/
theorem curved_box_trivial [Nonempty n] {κ : ℝ} (hκ : 0 ≤ κ) {ψ ρ : Space n → ℝ}
    (hψ : ContDiff ℝ 2 fun x => ψ x - 1) (hs : HasCompactSupport fun x => ψ x - 1)
    (hpos : ∀ x, 0 ≤ ψ x)
    (field : ∀ x, κ * ρ x * ψ x ^ 5 = -4 * lap (fun y => ψ y - 1) x)
    (energy : ∀ x, 0 ≤ ρ x) (x : Space n) : ψ x = 1 := by
  have hl : ∀ (u : Space n → ℝ), ContDiff ℝ 2 u → ∀ x, lap (fun y => -1 * u y) x = -lap u x := by
    intro u hu x
    have h1 : ∀ i, pd i (fun y => -1 * u y) = fun y => -1 * pd i u y := fun i => by
      funext y
      rw [pd_mul contDiff_const (hu.of_le one_le_two)]
      simp [pd]
    have h2 : ∀ i, pd i (fun y => -1 * pd i u y) x = -1 * pd i (pd i u) x := fun i => by
      rw [pd_mul contDiff_const (contDiff_pd hu i)]
      simp [pd]
    simp only [lap, h1, h2]
    rw [← Finset.mul_sum, neg_one_mul]
  have h := localized_eq_zero (u := fun x => -1 * (ψ x - 1)) (contDiff_const.mul hψ) hs.mul_left
    fun x => by
      rw [hl _ hψ]
      have := field x
      have h3 : 0 ≤ κ * ρ x * ψ x ^ 5 :=
        mul_nonneg (mul_nonneg hκ (energy x)) (pow_nonneg (hpos x) 5)
      linarith
  have := congrFun h x
  simp only [Pi.zero_apply] at this
  linarith

/-! ## Taking the box away -/

/-- A gentle well that fades out but never quite stops: `(1 + r²)^(-1/2)`. -/
noncomputable def well (x : Space (Fin 3)) : ℝ := (1 + rsq x) ^ (-(1 / 2) : ℝ)

/-- **Without the box, positive sources are enough.**  This effect is strongest at the centre and
its source has one sign everywhere: `-Δu = 3 (1 + r²)^(-5/2) > 0`.  So the box, not the amount of
energy, is what blocks such devices. -/
theorem well_source (x : Space (Fin 3)) :
    lap well x = -3 * (1 + rsq x) ^ (-(5 / 2) : ℝ) := by
  have hpos : ∀ y : Space (Fin 3), 0 < 1 + rsq y := fun y => by
    have : 0 ≤ rsq y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  have hd : ∀ (a : ℝ) (i : Fin 3) (y : Space (Fin 3)),
      pd i (fun z => (1 + rsq z) ^ a) y = 2 * a * y i * (1 + rsq y) ^ (a - 1) := by
    intro a i y
    have h1 : HasFDerivAt (fun z : Space (Fin 3) => 1 + rsq z) (fderiv ℝ rsq y) y :=
      ((contDiff_rsq.differentiable two_ne_zero) y).hasFDerivAt.const_add 1
    have h2 := h1.rpow_const (p := a) (Or.inl (hpos y).ne')
    have h3 : fderiv ℝ rsq y (EuclideanSpace.single i 1) = 2 * y i := congrFun (pd_rsq i) y
    rw [pd, h2.fderiv]
    simp [h3]; ring
  have hc : ∀ a : ℝ, ContDiff ℝ 1 fun z : Space (Fin 3) => (1 + rsq z) ^ a := fun a =>
    (contDiff_const.add (contDiff_rsq.of_le one_le_two)).rpow_const_of_ne fun y => (hpos y).ne'
  have h1 : ∀ i, pd i well = fun y => (-1 * y i) * (1 + rsq y) ^ (-(3 / 2) : ℝ) := fun i => by
    funext y
    change pd i (fun z => (1 + rsq z) ^ (-(1 / 2) : ℝ)) y = _
    rw [hd]; norm_num
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 fun y : Space (Fin 3) => -1 * y i := fun i =>
    contDiff_const.mul (EuclideanSpace.proj i : Space (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ∀ i, pd i (pd i well) x = 3 * (x i * x i) * (1 + rsq x) ^ (-(5 / 2) : ℝ)
      - (1 + rsq x) ^ (-(3 / 2) : ℝ) := fun i => by
    have h4 : pd i (fun y : Space (Fin 3) => -1 * y i) x = -1 := by
      have hp : ContDiff ℝ 1 fun y : Space (Fin 3) => y i :=
        (EuclideanSpace.proj i : Space (Fin 3) →L[ℝ] ℝ).contDiff
      rw [pd_mul contDiff_const hp, pd_coord]
      simp [pd]
    rw [h1, pd_mul (hcoord i) (hc _), hd, h4]
    norm_num; ring
  have h5 : (1 + rsq x) ^ (-(3 / 2) : ℝ) = (1 + rsq x) * (1 + rsq x) ^ (-(5 / 2) : ℝ) := by
    nth_rw 2 [← Real.rpow_one (1 + rsq x)]
    rw [← Real.rpow_add (hpos x)]; norm_num
  simp only [lap, h2, Fin.sum_univ_three, h5]
  have h6 : rsq x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by simp [rsq, Fin.sum_univ_three]
  rw [h6]; ring

end Warp
