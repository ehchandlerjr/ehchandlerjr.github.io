/-!
# Level 0: before anything

No imports.  `D` is any type at all: its elements are "designs".  `Goal d` and `Phys d` are the
evidence that a design does what we want and that it is acceptable.  They are arbitrary types,
not yes/no propositions, and either may depend on every part of the design.

A split into geometry and contents is NOT assumed.  It is the special case where `D` is a
dependent pair `(g : Geo) ×' Src g`.
-/

namespace Warp.Foundation

universe u v w x

variable {D : Sort u} {Goal : D → Sort v} {Phys : D → Sort w}

/-- A solution: a design, evidence that it reaches the goal, evidence that it is acceptable. -/
structure Solution (Goal : D → Sort v) (Phys : D → Sort w) where
  design : D
  goal : Goal design
  phys : Phys design

/-- A no-go theorem: no design has both. -/
def NoGo (Goal : D → Sort v) (Phys : D → Sort w) : Prop :=
  ∀ d, Goal d → Phys d → False

theorem noGo_iff : NoGo Goal Phys ↔ (Solution Goal Phys → False) :=
  ⟨fun h s => h s.design s.goal s.phys, fun h d a p => h ⟨d, a, p⟩⟩

/-- A no-go theorem survives any strengthening of the goal or of the standard of acceptability. -/
theorem NoGo.mono {Goal' : D → Sort v} {Phys' : D → Sort w} (h : NoGo Goal Phys)
    (hg : ∀ d, Goal' d → Goal d) (hp : ∀ d, Phys' d → Phys d) : NoGo Goal' Phys' :=
  fun d a p => h d (hg d a) (hp d p)

/-- **Why the hypothesis log is a map.**  If a no-go theorem needs the extra hypothesis `H`,
every solution violates `H`. -/
theorem escape {H : D → Sort x} (h : ∀ d, H d → Goal d → Phys d → False)
    (s : Solution Goal Phys) : H s.design → False :=
  fun hH => h s.design hH s.goal s.phys

/-- A no-go theorem passes down to any more special class of designs. -/
theorem NoGo.comap {D' : Sort x} (f : D' → D) (h : NoGo Goal Phys) :
    NoGo (fun d => Goal (f d)) (fun d => Phys (f d)) :=
  fun d a p => h (f d) a p

end Warp.Foundation
