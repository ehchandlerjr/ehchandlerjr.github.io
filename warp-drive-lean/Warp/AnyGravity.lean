import Warp.Localized

/-!
# Bubbles without choosing a law of gravity

`demand` is what a flat-slice bubble's shape requires, computed from the shape alone.  No constant,
no matter and no law of gravity appears in it.

A law of gravity says how the demand is met.  Here it is only assumed to have the form
`matter + extra = demand`, where `matter` is the energy density of ordinary matter (in units that
absorb the constants) and `extra` is everything else the law contributes.  Einstein is `extra = 0`.
-/

open Matrix MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- What the bubble's shape requires. -/
noncomputable def demand (A : Space n → Matrix n n ℝ) (x : Space n) : ℝ :=
  hamiltonian 0 (extrinsicCurvature 1 (A x))

/-- **The price of a bubble is pure geometry.** -/
theorem demand_bound {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ} {r ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 4) (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j)
    (hout : ∀ x, r < ‖x‖ → ∀ j, β x j = 0) (hA : HasShiftGradient β A) :
    ε * (Fintype.card n - 1 - ε) * ∫ x, bsq (β x) ≤ 2 * r ^ 2 * negativeEnergy (demand A) := by
  have h := negativeEnergy_bound (κ := 1 / 2) (by norm_num) hε hε4 hβ hout hA
    (ρ := demand A) (fun x => by simp [demand])
  linarith

/-- **Any law of gravity.**  If matter is nowhere negative, the whole price of the bubble has to be
paid by the `extra` part of the law.  The law can do so; ordinary matter cannot. -/
theorem extra_pays {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    {matter extra : Space n → ℝ} {r ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 4) (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j)
    (hout : ∀ x, r < ‖x‖ → ∀ j, β x j = 0) (hA : HasShiftGradient β A)
    (law : ∀ x, matter x + extra x = demand A x) (hm : ∀ x, 0 ≤ matter x)
    (hint : Integrable fun x => max (-extra x) 0) :
    ε * (Fintype.card n - 1 - ε) * ∫ x, bsq (β x) ≤ 2 * r ^ 2 * negativeEnergy extra := by
  refine (demand_bound hε hε4 hβ hout hA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (.of_forall fun x => le_max_right _ _) hint
    (.of_forall fun x => ?_)
  have h1 := law x
  have h2 := hm x
  exact max_le_max (by linarith) le_rfl

/-- **Localized devices under any law.**  If matter is nowhere negative and the effect is not
zero, the `extra` part must be negative somewhere. -/
theorem localized_extra_negative [Nonempty n] {u matter extra : Space n → ℝ}
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) (hne : u ≠ 0)
    (law : ∀ x, matter x + extra x = lap u x) (hm : ∀ x, 0 ≤ matter x) : ∃ x, extra x < 0 := by
  by_contra h
  refine hne (localized_eq_zero hu hs fun x => ?_)
  have h1 := law x
  have h2 := hm x
  have h3 : 0 ≤ extra x := not_lt.mp fun hx => h ⟨x, hx⟩
  linarith

omit [DecidableEq n] in
/-- **Any slicing, lapse, shift and curvature.**  `K` is an arbitrary extrinsic curvature and `R`
the curvature of space, in an orthonormal frame.  Energy density is nonnegative exactly when the
curvature of space covers what the motion costs.  This is the equation rearranged, so it holds at
one point at a time and does not say that a suitable curved space exists. -/
theorem curvature_covers_iff {κ ρ R : ℝ} (hκ : 0 < κ) (K : Matrix n n ℝ)
    (law : 2 * κ * ρ = hamiltonian R K) :
    0 ≤ ρ ↔ trace (K * Kᵀ) - (trace K) ^ 2 ≤ R := by
  have h2 : 0 < 2 * κ := by positivity
  rw [← mul_nonneg_iff_of_pos_left h2, law, hamiltonian]
  constructor <;> intro h <;> linarith

end Warp
