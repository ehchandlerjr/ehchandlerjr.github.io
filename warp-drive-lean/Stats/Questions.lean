import Trunk.Speak
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two questions that sound alike

`Trunk/Speak.lean` read for data.  A situation is how two subjects respond to a change.  No probability is
assumed.
-/

namespace Stats

/-- **The average effect does not tell you the effect on each subject.**  Both can be unaffected, or one
can gain what the other loses, with the same average.  No rule recovers the second answer from the first. -/
theorem average_not_individual :
    ¬ ∃ f : ℝ → Prop, ∀ d : ℝ × ℝ, (d.1 = 0 ∧ d.2 = 0) = f ((d.1 + d.2) / 2) :=
  Trunk.no_rule (fun d : ℝ × ℝ => (d.1 + d.2) / 2) (fun d => d.1 = 0 ∧ d.2 = 0)
    (m := (0, 0)) (k := (1, -1)) (by norm_num) (by simp)

end Stats
