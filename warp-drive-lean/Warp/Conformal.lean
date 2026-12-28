import Warp.Cones
import Mathlib.Algebra.Order.Field.Basic

/-!
# The edge of level 2: light cones do not know about scale

A metric enters only through the function `g x d`, "the squared length of the direction `d`".
Nothing is assumed about it: not quadratic, not nondegenerate, no signature.
-/

namespace Warp.Cones

variable {E R : Type*} {T : E → Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Directions of `g` that are not spacelike: BOTH halves of the light cone, and the zero
direction.  **Do not use this as the `C` of `Reach`:** with ordinary paths one could then move
into the past, and everything would reach everything.  Use `futureCone`. -/
def cone (g : ∀ x, T x → R) : ∀ x, T x → Prop := fun x d => g x d ≤ 0

/-- **Rescaling by any positive factor, varying arbitrarily from event to event, leaves every
light cone unchanged.** -/
theorem cone_rescale (g : ∀ x, T x → R) (Ω : E → R) (hΩ : ∀ x, 0 < Ω x) :
    cone (fun x d => Ω x * g x d) = cone g := by
  funext x d
  refine propext ⟨fun h => ?_, fun h => mul_nonpos_of_nonneg_of_nonpos (hΩ x).le h⟩
  exact not_lt.mp fun hg => (mul_pos (hΩ x) hg).not_ge h

/-- The future half of the light cone.  `τ` is the time orientation, an extra input that `g`
does not supply: `0 < τ x d` says that `d` points to the future. -/
def futureCone (g τ : ∀ x, T x → R) : ∀ x, T x → Prop := fun x d => g x d ≤ 0 ∧ 0 < τ x d

/-- Future cones are unchanged by rescaling too. -/
theorem futureCone_rescale (g τ : ∀ x, T x → R) (Ω : E → R) (hΩ : ∀ x, 0 < Ω x) :
    futureCone (fun x d => Ω x * g x d) τ = futureCone g τ := by
  have h := cone_rescale g Ω hΩ
  funext x d
  exact congrArg (· ∧ 0 < τ x d) (congrFun (congrFun h x) d)

/-- So nothing built from light cones, including every level 1 question, can tell `g` from its
rescalings. -/
theorem level2_blind_to_scale {α : Sort*} (F : (∀ x, T x → Prop) → α) (g : ∀ x, T x → R)
    (Ω : E → R) (hΩ : ∀ x, 0 < Ω x) : F (cone fun x d => Ω x * g x d) = F (cone g) :=
  congrArg F (cone_rescale g Ω hΩ)

end Warp.Cones
