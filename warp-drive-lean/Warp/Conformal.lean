import Warp.Cones
import Mathlib.Algebra.Order.Field.Basic

/-!
# The edge of level 2: light cones do not know about scale

A metric enters only through the function `g x d`, "the squared length of the direction `d`".
Nothing is assumed about it: not quadratic, not nondegenerate, no signature.
-/

namespace Warp.Cones

variable {E R : Type*} {T : E → Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The light cone of `g`: directions that are not spacelike.  (Time orientation is not
included; it would be an additional input.) -/
def cone (g : ∀ x, T x → R) : ∀ x, T x → Prop := fun x d => g x d ≤ 0

/-- **Rescaling by any positive factor, varying arbitrarily from event to event, leaves every
light cone unchanged.** -/
theorem cone_rescale (g : ∀ x, T x → R) (Ω : E → R) (hΩ : ∀ x, 0 < Ω x) :
    cone (fun x d => Ω x * g x d) = cone g := by
  funext x d
  refine propext ⟨fun h => ?_, fun h => mul_nonpos_of_nonneg_of_nonpos (hΩ x).le h⟩
  exact not_lt.mp fun hg => (mul_pos (hΩ x) hg).not_ge h

/-- So nothing built from light cones, including every level 1 question, can tell `g` from its
rescalings. -/
theorem level2_blind_to_scale {α : Sort*} (F : (∀ x, T x → Prop) → α) (g : ∀ x, T x → R)
    (Ω : E → R) (hΩ : ∀ x, 0 < Ω x) : F (cone fun x d => Ω x * g x d) = F (cone g) :=
  congrArg F (cone_rescale g Ω hΩ)

end Warp.Cones
