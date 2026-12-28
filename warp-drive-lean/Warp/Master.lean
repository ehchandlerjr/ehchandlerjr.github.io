import Warp.Calculus

/-!
# The master identity: every weight at once

For a field `b` that vanishes outside a bounded region, and ANY `C²` weight `φ`,

  `∫ φ ((div b)² - ∂ᵢbⱼ ∂ⱼbᵢ) = ∫ [ -Δφ |b|² + ∂ᵢ∂ⱼφ bᵢ bⱼ + 2 ∂ᵢφ bⱼ (∂ⱼbᵢ - ∂ᵢbⱼ) ]`.

The unweighted statement is `φ = 1`.  Choosing `φ` is left to whoever uses this.
-/

open MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem integral_sum_sum {F : n → n → EuclideanSpace ℝ n → ℝ} (h : ∀ i j, Integrable (F i j)) :
    ∫ x, ∑ i, ∑ j, F i j x = ∑ i, ∑ j, ∫ x, F i j x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

/-- The part of the identity belonging to one pair of directions, for components `p = bᵢ`,
`q = bⱼ`.  What is left over is antisymmetric, so it cancels in the sum over pairs. -/
theorem master_pair {φ p q : EuclideanSpace ℝ n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (sp : HasCompactSupport p)
    (sq : HasCompactSupport q) (i j : n) :
    ∫ x, (φ x * (pd i p x * pd j q x - pd j p x * pd i q x)
        + pd i (pd i φ) x * (q x * q x) - pd j (pd i φ) x * (p x * q x)
        - 2 * (pd i φ x * q x * (pd j p x - pd i q x)))
      = (∫ x, pd j φ x * p x * pd i q x) - ∫ x, pd i φ x * q x * pd j p x := by
  have h1 : ∀ {f : EuclideanSpace ℝ n → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 1 f :=
    fun h => h.of_le one_le_two
  have cφ := hφ.continuous
  have cp := hp.continuous
  have cq := hq.continuous
  have cdφ : ∀ a, Continuous (pd a φ) := fun a => (contDiff_pd hφ a).continuous
  have cdp : ∀ a, Continuous (pd a p) := fun a => (contDiff_pd hp a).continuous
  have cdq : ∀ a, Continuous (pd a q) := fun a => (contDiff_pd hq a).continuous
  have cddφ : ∀ a b, Continuous (pd a (pd b φ)) := fun a b => continuous_pd (contDiff_pd hφ b) a
  have int : ∀ {F : EuclideanSpace ℝ n → ℝ}, Continuous F → HasCompactSupport F → Integrable F :=
    fun c s => c.integrable_of_hasCompactSupport s
  -- the weighted Jacobian
  have e1 := integral_weighted_jacobian (h1 hφ) (h1 hp) sp hq i j
  -- `∫ ∂ᵢφ q ∂ᵢq = -½ ∫ ∂ᵢ∂ᵢφ q²`
  have e2 : ∫ x, pd i q x * (pd i φ x * q x)
      = -∫ x, q x * (pd i φ x * pd i q x + pd i (pd i φ) x * q x) := by
    rw [integral_mul_pd (h1 hq) sq ((contDiff_pd hφ i).mul (h1 hq)) i]
    congr 1
    exact integral_congr_ae (.of_forall fun x => by
      simp only [pd_mul (contDiff_pd hφ i) (h1 hq) i x])
  have e3 : ∫ x, pd j q x * (pd i φ x * p x)
      = -∫ x, q x * (pd i φ x * pd j p x + pd j (pd i φ) x * p x) := by
    rw [integral_mul_pd (h1 hq) sq ((contDiff_pd hφ i).mul (h1 hp)) j]
    congr 1
    exact integral_congr_ae (.of_forall fun x => by
      simp only [pd_mul (contDiff_pd hφ i) (h1 hp) j x])
  -- integrability of each piece
  have i1 : Integrable fun x => φ x * (pd i p x * pd j q x - pd j p x * pd i q x) :=
    int (by fun_prop) (.mul_left (.sub (hasCompactSupport_pd sp i).mul_right
      (hasCompactSupport_pd sp j).mul_right))
  have i2 : Integrable fun x => pd i (pd i φ) x * (q x * q x) :=
    int (by fun_prop) (.mul_left sq.mul_right)
  have i3 : Integrable fun x => pd j (pd i φ) x * (p x * q x) :=
    int (by fun_prop) (.mul_left sp.mul_right)
  have i4 : Integrable fun x => pd i φ x * q x * pd j p x :=
    int (by fun_prop) (.mul_left (hasCompactSupport_pd sp j))
  have i5 : Integrable fun x => pd i φ x * q x * pd i q x :=
    int (by fun_prop) (.mul_left (hasCompactSupport_pd sq i))
  have i6 : Integrable fun x => pd i φ x * p x * pd j q x :=
    int (by fun_prop) (.mul_left (hasCompactSupport_pd sq j))
  have i7 : Integrable fun x => pd j φ x * p x * pd i q x :=
    int (by fun_prop) (.mul_left (hasCompactSupport_pd sq i))
  have r1 : ∫ x, p x * (pd i φ x * pd j q x - pd j φ x * pd i q x)
      = (∫ x, pd i φ x * p x * pd j q x) - ∫ x, pd j φ x * p x * pd i q x := by
    rw [← integral_sub i6 i7]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have r2 : ∫ x, pd i q x * (pd i φ x * q x) = ∫ x, pd i φ x * q x * pd i q x :=
    integral_congr_ae (.of_forall fun x => by ring)
  have r2' : ∫ x, q x * (pd i φ x * pd i q x + pd i (pd i φ) x * q x)
      = (∫ x, pd i φ x * q x * pd i q x) + ∫ x, pd i (pd i φ) x * (q x * q x) := by
    rw [← integral_add i5 i2]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have r3 : ∫ x, pd j q x * (pd i φ x * p x) = ∫ x, pd i φ x * p x * pd j q x :=
    integral_congr_ae (.of_forall fun x => by ring)
  have r3' : ∫ x, q x * (pd i φ x * pd j p x + pd j (pd i φ) x * p x)
      = (∫ x, pd i φ x * q x * pd j p x) + ∫ x, pd j (pd i φ) x * (p x * q x) := by
    rw [← integral_add i4 i3]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have split : ∫ x, (φ x * (pd i p x * pd j q x - pd j p x * pd i q x)
        + pd i (pd i φ) x * (q x * q x) - pd j (pd i φ) x * (p x * q x)
        - 2 * (pd i φ x * q x * (pd j p x - pd i q x)))
      = (∫ x, φ x * (pd i p x * pd j q x - pd j p x * pd i q x))
        + (∫ x, pd i (pd i φ) x * (q x * q x)) - (∫ x, pd j (pd i φ) x * (p x * q x))
        - 2 * ((∫ x, pd i φ x * q x * pd j p x) - ∫ x, pd i φ x * q x * pd i q x) := by
    have i12 : Integrable fun x => φ x * (pd i p x * pd j q x - pd j p x * pd i q x)
        + pd i (pd i φ) x * (q x * q x) := i1.add i2
    have i123 : Integrable fun x => φ x * (pd i p x * pd j q x - pd j p x * pd i q x)
        + pd i (pd i φ) x * (q x * q x) - pd j (pd i φ) x * (p x * q x) := i12.sub i3
    have i45 : Integrable fun x => 2 * (pd i φ x * q x * pd j p x - pd i φ x * q x * pd i q x) :=
      (i4.sub i5).const_mul 2
    rw [← integral_sub i4 i5, ← integral_const_mul, ← integral_add i1 i2,
      ← integral_sub i12 i3, ← integral_sub i123 i45]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [r1] at e1
  rw [r2, r2'] at e2
  rw [r3, r3'] at e3
  rw [split, e1]
  linarith

/-- **The master identity**, for every weight `φ`. -/
theorem master_identity {φ : EuclideanSpace ℝ n → ℝ} {b : EuclideanSpace ℝ n → n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hb : ∀ i, ContDiff ℝ 2 fun x => b x i)
    (sb : ∀ i, HasCompactSupport fun x => b x i) :
    ∫ x, ∑ i, ∑ j, (φ x * (pd i (fun y => b y i) x * pd j (fun y => b y j) x
          - pd j (fun y => b y i) x * pd i (fun y => b y j) x)
        + pd i (pd i φ) x * (b x j * b x j) - pd j (pd i φ) x * (b x i * b x j)
        - 2 * (pd i φ x * b x j * (pd j (fun y => b y i) x - pd i (fun y => b y j) x))) = 0 := by
  have cb := fun i => (hb i).continuous
  have cφ := hφ.continuous
  have cdφ : ∀ a, Continuous (pd a φ) := fun a => (contDiff_pd hφ a).continuous
  have cdb : ∀ a i, Continuous (pd a fun y => b y i) := fun a i => (contDiff_pd (hb i) a).continuous
  have cddφ : ∀ a c, Continuous (pd a (pd c φ)) := fun a c => continuous_pd (contDiff_pd hφ c) a
  rw [integral_sum_sum]
  · simp_rw [master_pair hφ (hb _) (hb _) (sb _) (sb _), Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Finset.sum_comm
  · intro i j
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := cb i; have := cb j
      have := cdb i i; have := cdb j j; have := cdb j i; have := cdb i j
      fun_prop
    · exact ((HasCompactSupport.mul_left (.sub (hasCompactSupport_pd (sb i) i).mul_right
        (hasCompactSupport_pd (sb i) j).mul_right)).add (.mul_left (sb j).mul_right)
        |>.sub (.mul_left (sb i).mul_right)).sub
        (.mul_left (.mul_right (.mul_left (sb j))))

end Warp
