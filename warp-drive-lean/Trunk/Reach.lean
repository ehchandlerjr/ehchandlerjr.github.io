/-!
# Trunk: "this can lead to that"

No imports, no axioms, no subject matter: a type and a relation.
Used by `Warp/Causal.lean` (influence between events) and `Thermo/Entropy.lean` (processes
between states).  Rule for this folder: nothing goes in until two branches use it.
-/

namespace Trunk

universe u v

variable {X : Sort u}

/-- A finite sequence of steps. -/
inductive Chain (s : X → X → Prop) : X → X → Prop
  | step {p q} : s p q → Chain s p q
  | cons {p q t} : s p q → Chain s q t → Chain s p t

/-- If `f` never goes down in one step, nothing with a value not at least `f p` can be reached
from `p`.  `le` need only be transitive. -/
theorem unreachable {V : Sort v} {s : X → X → Prop} {le : V → V → Prop}
    (trans : ∀ a b c, le a b → le b c → le a c) (f : X → V)
    (h : ∀ p q, s p q → le (f p) (f q)) {p q : X} (hlow : ¬ le (f p) (f q)) :
    ¬ Chain s p q := by
  intro hc; apply hlow; clear hlow
  induction hc with
  | step h' => exact h _ _ h'
  | cons h' _ ih => exact trans _ _ _ (h _ _ h') ih

end Trunk
