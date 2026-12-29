/-!
# The bottom layer: situations and statements

No imports and no axioms.  `Holds m s` says statement `s` is true of situation `m`.  What situations and
statements are is left open: spacetimes, reactions, data sets, or the models and sentences of any branch
of mathematics.  Nothing here says what "true" means, or that every statement is true or false.
-/

namespace Trunk

universe u v u' v'

variable {M : Sort u} {S : Sort v} (Holds : M → S → Prop)

/-- The situations that satisfy every assumption in `A`. -/
def allowed (A : S → Prop) (m : M) : Prop := ∀ s, A s → Holds m s

/-- The statements true in every situation in `K`. -/
def common (K : M → Prop) (s : S) : Prop := ∀ m, K m → Holds m s

/-- What the assumptions force. -/
def forced (A : S → Prop) (s : S) : Prop := common Holds (allowed Holds A) s

/-- **Assumptions and possibilities are two sides of one relation** (a Galois connection). -/
theorem assume_iff (A : S → Prop) (K : M → Prop) :
    (∀ m, K m → allowed Holds A m) ↔ ∀ s, A s → common Holds K s :=
  ⟨fun h s hs m hm => h m hm s hs, fun h m hm s hs => h s hs m hm⟩

/-- Assuming more allows less. -/
theorem allowed_anti {A B : S → Prop} (h : ∀ s, A s → B s) (m : M) (hm : allowed Holds B m) :
    allowed Holds A m := fun s hs => hm s (h s hs)

/-- Adding what was already forced changes nothing. -/
theorem forced_adds_nothing (A : S → Prop) (m : M) :
    allowed Holds (forced Holds A) m ↔ allowed Holds A m :=
  ⟨fun h s hs => h s fun _ hm => hm s hs, fun h _ hs => hs m h⟩

/-- **What the assumptions cannot settle.**  One allowed situation has `s` and another lacks it, so neither
`s` nor its failure is forced. -/
theorem unsettled {A : S → Prop} {s : S} {m k : M} (hm : allowed Holds A m) (yes : Holds m s)
    (hk : allowed Holds A k) (no : ¬ Holds k s) :
    ¬ forced Holds A s ∧ ¬ ∀ j, allowed Holds A j → ¬ Holds j s :=
  ⟨fun h => no (h k hk), fun h => h m hm yes⟩

/-- A translation between two fields: situations go one way, statements the other, and truth is kept. -/
structure Translation {M' : Sort u'} {S' : Sort v'} (Holds : M → S → Prop)
    (Holds' : M' → S' → Prop) where
  sit : M' → M
  say : S → S'
  keeps : ∀ m s, Holds (sit m) s ↔ Holds' m (say s)

/-- **A result proved in one field can be used in the other.** -/
theorem Translation.carry {M' : Sort u'} {S' : Sort v'} {Holds : M → S → Prop}
    {Holds' : M' → S' → Prop} (t : Translation Holds Holds') {A : S → Prop} {s : S}
    (h : forced Holds A s) (m : M') (hm : ∀ a, A a → Holds' m (t.say a)) : Holds' m (t.say s) :=
  (t.keeps m s).mp (h _ fun a ha => (t.keeps m a).mpr (hm a ha))

/-- **When one answer cannot give another.**  If two situations give the same answer to question `p` and
different answers to question `q`, no rule turns answers to `p` into answers to `q`. -/
theorem no_rule {P : Sort u'} {Q : Sort v'} (p : M → P) (q : M → Q) {m k : M} (same : p m = p k)
    (differ : q m ≠ q k) : ¬ ∃ f : P → Q, ∀ j, q j = f (p j) := fun ⟨f, hf⟩ =>
  differ (by rw [hf, hf, same])

end Trunk
