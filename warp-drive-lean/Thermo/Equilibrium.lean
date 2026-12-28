import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Chemical equilibrium with open extra terms

`ι` is any finite list of species: dissolved ions, water, surface sites, surface complexes.

* `ν i`: how many of `i` the reaction makes (negative if it uses them up).
* `μ₀ i`: standard chemical potential.  `a i`: activity.  `RT`: gas constant times temperature.
* `w i`: **any other work** of putting `i` where it is.  Surface charge, loss of a hydration
  sheath, strain and so on all enter here.  It stays unspecified.

Known mathematics (the surface form is the usual electrostatic correction), with each input named.
-/

namespace Thermo

variable {ι : Type*} [Fintype ι]

/-- Chemical potential with an open extra term. -/
noncomputable def potential (RT : ℝ) (μ₀ a w : ι → ℝ) (i : ι) : ℝ :=
  μ₀ i + RT * Real.log (a i) + w i

/-- **Where the equilibrium condition comes from.**  If a free energy `G` along the reaction has a
minimum at `ξ`, and its slope there is `∑ ν μ`, then `∑ ν μ = 0`.  The minimum must not be at the
end of the reaction: a used-up species breaks this. -/
theorem equilibrium_of_min {G : ℝ → ℝ} {ξ : ℝ} {ν μ : ι → ℝ} (hmin : IsLocalMin G ξ)
    (slope : HasDerivAt G (∑ i, ν i * μ i) ξ) : ∑ i, ν i * μ i = 0 :=
  hmin.hasDerivAt_eq_zero slope

/-- **Mass action with extra work.**  The condition `∑ ν μ = 0` says exactly that
`∏ aᵢ^νᵢ = exp(-(ΔG₀ + ΔW) / RT)`, for any `w`. -/
theorem massAction_iff {RT : ℝ} (hRT : 0 < RT) (ν μ₀ a w : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ i, ν i * potential RT μ₀ a w i = 0 ↔
      ∏ i, a i ^ ν i = Real.exp (-(∑ i, ν i * μ₀ i + ∑ i, ν i * w i) / RT) := by
  have hprod : ∏ i, a i ^ ν i = Real.exp (∑ i, ν i * Real.log (a i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (ha i), mul_comm]
  have hsum : ∑ i, ν i * potential RT μ₀ a w i
      = (∑ i, ν i * μ₀ i + ∑ i, ν i * w i) + RT * ∑ i, ν i * Real.log (a i) := by
    simp only [potential, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hprod, Real.exp_eq_exp, hsum, eq_div_iff hRT.ne']
  constructor <;> intro h <;> linarith

/-- The equilibrium constant with no extra work. -/
noncomputable def intrinsicK (RT : ℝ) (ν μ₀ : ι → ℝ) : ℝ := Real.exp (-(∑ i, ν i * μ₀ i) / RT)

/-- **Separate effects multiply.**  If the extra work is a sum of independent kinds `w k`
(charge, hydration, ...), the measured constant is the intrinsic one times one factor for each. -/
theorem massAction_factors {κ : Type*} [Fintype κ] {RT : ℝ} (hRT : 0 < RT) (ν μ₀ a : ι → ℝ)
    (w : κ → ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ i, ν i * potential RT μ₀ a (fun i => ∑ k, w k i) i = 0 ↔
      ∏ i, a i ^ ν i = intrinsicK RT ν μ₀ * ∏ k, Real.exp (-(∑ i, ν i * w k i) / RT) := by
  rw [massAction_iff hRT ν μ₀ a _ ha, intrinsicK, ← Real.exp_sum, ← Real.exp_add]
  have : ∑ i, ν i * ∑ k, w k i = ∑ k, ∑ i, ν i * w k i := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  have e : ∑ k, -(∑ i, ν i * w k i) / RT = -(∑ k, ∑ i, ν i * w k i) / RT := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [this, e, ← add_div, neg_add]

/-- **Charged surface.**  With `w i = zᵢ F ψᵢ`, where `ψᵢ` is the potential at the plane where
species `i` sits.  Different species may sit at different planes; one shared `ψ` is a special
case. -/
theorem massAction_surface {RT : ℝ} (hRT : 0 < RT) (ν μ₀ a z ψ : ι → ℝ) (F : ℝ)
    (ha : ∀ i, 0 < a i) :
    ∑ i, ν i * potential RT μ₀ a (fun i => z i * F * ψ i) i = 0 ↔
      ∏ i, a i ^ ν i = intrinsicK RT ν μ₀ * Real.exp (-F * (∑ i, ν i * z i * ψ i) / RT) := by
  rw [massAction_iff hRT ν μ₀ a _ ha, intrinsicK, ← Real.exp_add]
  have : ∑ i, ν i * (z i * F * ψ i) = F * ∑ i, ν i * z i * ψ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← add_div]
  congr! 3; ring

end Thermo
