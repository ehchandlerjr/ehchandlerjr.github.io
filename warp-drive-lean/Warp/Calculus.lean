import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Layers 3 and 4: the calculus tools

Integration by parts for functions that vanish outside a bounded region.  No geometry or physics.
-/

open MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The partial derivative `∂ᵢ f`. -/
noncomputable def pd (i : n) (f : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

variable {f g φ : EuclideanSpace ℝ n → ℝ}

theorem continuous_pd (hf : ContDiff ℝ 1 f) (i : n) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem contDiff_pd (hf : ContDiff ℝ 2 f) (i : n) : ContDiff ℝ 1 (pd i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

omit [Fintype n] in
theorem hasCompactSupport_pd (hf : HasCompactSupport f) (i : n) : HasCompactSupport (pd i f) :=
  hf.fderiv_apply ℝ _

theorem pd_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : n) (x : EuclideanSpace ℝ n) :
    pd i (fun y => f y * g y) x = f x * pd i g x + pd i f x * g x := by
  have := fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  simp [pd, this, mul_comm]

/-- Second partial derivatives commute. -/
theorem pd_comm (hf : ContDiff ℝ 2 f) (i j : n) (x : EuclideanSpace ℝ n) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have key : ∀ a b : n, pd a (pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The integral of a partial derivative vanishes. -/
theorem integral_pd (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (i : n) :
    ∫ x, pd i f x = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : EuclideanSpace ℝ n => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i 1)
    (by simp)
    (by simp only [one_mul]
        exact (continuous_pd hf i).integrable_of_hasCompactSupport (hasCompactSupport_pd hs i))
    (by simp only [one_mul]; exact hf.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [pd] using h

/-- Integration by parts. -/
theorem integral_mul_pd (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hg : ContDiff ℝ 1 g)
    (i : n) : ∫ x, pd i f x * g x = -∫ x, f x * pd i g x := by
  have h := integral_pd (hf.mul hg) (hs.mul_right (f' := g)) i
  have hi1 : Integrable fun x => f x * pd i g x :=
    (hf.continuous.mul (continuous_pd hg i)).integrable_of_hasCompactSupport hs.mul_right
  have hi2 : Integrable fun x => pd i f x * g x :=
    ((continuous_pd hf i).mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hs i).mul_right
  have e : ∫ x, pd i (fun y => f y * g y) x
      = (∫ x, f x * pd i g x) + ∫ x, pd i f x * g x := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (.of_forall fun x => pd_mul hf hg i x)
  linarith

/-- The key step, with a weight `φ`: the second derivatives of `g` cancel. -/
theorem integral_weighted_jacobian (hφ : ContDiff ℝ 1 φ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (i j : n) :
    ∫ x, φ x * (pd i f x * pd j g x - pd j f x * pd i g x)
      = -∫ x, f x * (pd i φ x * pd j g x - pd j φ x * pd i g x) := by
  have step : ∀ a b : n, ∫ x, pd a f x * (φ x * pd b g x)
      = -∫ x, f x * (φ x * pd a (pd b g) x + pd a φ x * pd b g x) := by
    intro a b
    rw [integral_mul_pd hf hs (hφ.mul (contDiff_pd hg b)) a]
    congr 1
    exact integral_congr_ae (.of_forall fun x => by
      simp only [pd_mul hφ (contDiff_pd hg b) a x])
  have hi : ∀ a b : n, Integrable fun x => pd a f x * (φ x * pd b g x) := fun a b =>
    ((continuous_pd hf a).mul (hφ.continuous.mul (contDiff_pd hg b).continuous))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_pd hs a).mul_right
  have hk : ∀ a b : n, Integrable fun x => f x * (φ x * pd a (pd b g) x + pd a φ x * pd b g x) :=
    fun a b => (hf.continuous.mul ((hφ.continuous.mul (continuous_pd (contDiff_pd hg b) a)).add
      ((continuous_pd hφ a).mul (contDiff_pd hg b).continuous)))
      |>.integrable_of_hasCompactSupport hs.mul_right
  calc ∫ x, φ x * (pd i f x * pd j g x - pd j f x * pd i g x)
      = (∫ x, pd i f x * (φ x * pd j g x)) - ∫ x, pd j f x * (φ x * pd i g x) := by
        rw [← integral_sub (hi i j) (hi j i)]
        exact integral_congr_ae (.of_forall fun x => by ring)
    _ = -((∫ x, f x * (φ x * pd i (pd j g) x + pd i φ x * pd j g x))
          - ∫ x, f x * (φ x * pd j (pd i g) x + pd j φ x * pd i g x)) := by
        rw [step, step]; ring
    _ = _ := by
        rw [← integral_sub (hk i j) (hk j i)]
        congr 1
        exact integral_congr_ae (.of_forall fun x => by
          simp only [pd_comm hg j i x]; ring)

end Warp
