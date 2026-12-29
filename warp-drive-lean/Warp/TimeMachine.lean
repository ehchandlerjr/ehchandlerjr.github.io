import Trunk.Clock

/-!
# When do shortcuts make a time machine?

Places with clocks, and steps between them.  `w a b` is the reading at `b` on arrival minus the reading at
`a` on leaving; it may be negative.  The readings are assumed not to depend on when the trip starts.
A round trip with negative total returns before it left.
-/

namespace Warp

open Trunk

variable {α : Type*} {step : α → α → Prop} {w : α → α → ℝ}

/-- **No time machine exactly when clocks can be reset so every arrival comes no earlier than its
departure.** -/
theorem no_time_machine_iff (conn : ∀ a b, ∃ t, Trip step w a b t) :
    (∀ a t, Trip step w a a t → 0 ≤ t) ↔
      ∃ T : α → ℝ, ∀ a b, step a b → 0 ≤ w a b + T b - T a :=
  (clocks_iff conn).symm

/-- **Two shortcuts can do it.**  Out by one shortcut (`-c`), over to a second (`s`), back by that one
(`-d`), over to the start (`t`).  If the walks between them are short, `s + t < c + d`, no clock
setting saves the order of events. -/
theorem two_shortcuts {p q q' p' : α} {c d s t : ℝ} (h1 : step p q) (w1 : w p q = -c)
    (h2 : Trip step w q q' s) (h3 : step q' p') (w3 : w q' p' = -d) (h4 : Trip step w p' p t)
    (short : s + t < c + d) : ¬ ∃ T : α → ℝ, ∀ a b, step a b → 0 ≤ w a b + T b - T a := by
  rintro ⟨T, hT⟩
  have k : ∀ a b, step a b → T a ≤ T b + w a b := fun a b hs => by linarith [hT a b hs]
  have a1 := k _ _ h1
  have a2 := h2.clock k
  have a3 := k _ _ h3
  have a4 := h4.clock k
  linarith

end Warp
