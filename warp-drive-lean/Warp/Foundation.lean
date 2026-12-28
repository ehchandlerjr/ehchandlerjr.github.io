/-!
# Layer 0: before geometry

No imports, not even Mathlib.  There is no space, time, metric, dimension or number here.

* `Geo`: the candidate geometries, of any type whatsoever.
* `Src`: the candidate contents (matter, energy, anything).
* `Law g s`: the content `s` is compatible with the geometry `g`.  It is a relation, so a
  geometry may allow no content, one, or many.
* `Goal g`: the geometry does what we want.
* `Phys s`: the content is acceptable.
-/

namespace Warp.Foundation

universe u v w

variable {Geo : Sort u} {Src : Sort v}

/-- The engineering question: does some geometry reach the goal with acceptable content? -/
def Engineerable (Law : Geo → Src → Prop) (Goal : Geo → Prop) (Phys : Src → Prop) : Prop :=
  ∃ g s, Law g s ∧ Goal g ∧ Phys s

/-- A no-go theorem: reaching the goal rules out acceptable content. -/
def NoGo (Law : Geo → Src → Prop) (Goal : Geo → Prop) (Phys : Src → Prop) : Prop :=
  ∀ g s, Law g s → Goal g → ¬ Phys s

variable {Law Law' : Geo → Src → Prop} {Goal Goal' : Geo → Prop} {Phys Phys' : Src → Prop}

/-- A no-go theorem says exactly that the engineering question has the answer "no". -/
theorem noGo_iff : NoGo Law Goal Phys ↔ ¬ Engineerable Law Goal Phys :=
  ⟨fun h ⟨g, s, l, a, p⟩ => h g s l a p, fun h g s l a p => h ⟨g, s, l, a, p⟩⟩

/-- A no-go theorem survives any strengthening of the law, the goal or the standard of matter. -/
theorem NoGo.mono (h : NoGo Law Goal Phys) (hl : ∀ g s, Law' g s → Law g s)
    (hg : ∀ g, Goal' g → Goal g) (hp : ∀ s, Phys' s → Phys s) : NoGo Law' Goal' Phys' :=
  fun g s l a p => h g s (hl g s l) (hg g a) (hp s p)

/-- **Why the hypothesis log is a map.**  If the no-go theorem needs an extra hypothesis `H`,
every design that works must violate `H`. -/
theorem escape {H : Geo → Prop} (h : NoGo Law (fun g => Goal g ∧ H g) Phys)
    {g : Geo} {s : Src} (l : Law g s) (a : Goal g) (p : Phys s) : ¬ H g :=
  fun hH => h g s l ⟨a, hH⟩ p

/-- Moving down to a special class of geometries along any map `f` keeps a no-go theorem. -/
theorem NoGo.comap {Geo' : Sort w} (f : Geo' → Geo) (h : NoGo Law Goal Phys) :
    NoGo (fun g => Law (f g)) (fun g => Goal (f g)) Phys :=
  fun g s l a p => h (f g) s l a p

/-! ## "Faster than light" needs only "can influence", not a metric -/

section Causal

variable {Event : Sort w}

/-- `reach` beats `base` if some event can influence another that it could not under `base`.
No axioms (not even transitivity) are assumed of either relation. -/
def Beats (reach base : Event → Event → Prop) : Prop :=
  ∃ p q, reach p q ∧ ¬ base p q

/-- Nothing beats itself: "faster than light" always needs a second causal structure to
compare with. -/
theorem not_beats_self (r : Event → Event → Prop) : ¬ Beats r r :=
  fun ⟨_, _, h, h'⟩ => h' h

/-- If the influence relation is contained in the comparison one, there is no speed-up. -/
theorem not_beats_of_le {r b : Event → Event → Prop} (h : ∀ p q, r p q → b p q) : ¬ Beats r b :=
  fun ⟨p, q, hr, hb⟩ => hb (h p q hr)

end Causal

end Warp.Foundation
