import Trunk.Clock
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rates that fit an equilibrium

The same round-trip theorem as `Warp/TimeMachine.lean`, read for reaction rates.  States, reversible
steps with positive rates `k a b`.  No temperature, no energy, no mass action beyond first order.
-/

namespace Thermo

open Trunk

variable {α : Type*} {step : α → α → Prop} {k : α → α → ℝ}

/-- **Wegscheider's and Kolmogorov's condition.**  Positive amounts `c` that balance every step on its own
exist exactly when, round every closed route, the logs of backward over forward rate sum to zero. -/
theorem detailed_balance_iff (pos : ∀ a b, step a b → 0 < k a b) (back : ∀ a b, step a b → step b a)
    (conn : ∀ a b, ∃ t, Trip step (fun a b => Real.log (k b a) - Real.log (k a b)) a b t) :
    (∃ c : α → ℝ, (∀ a, 0 < c a) ∧ ∀ a b, step a b → k a b * c a = k b a * c b) ↔
      ∀ a t, Trip step (fun a b => Real.log (k b a) - Real.log (k a b)) a a t → t = 0 := by
  rw [← levels_iff conn back fun a b _ => by ring]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨fun a => Real.log (c a), fun a b hs => ?_⟩
    have := congrArg Real.log (h a b hs)
    rw [Real.log_mul (pos a b hs).ne' (hc a).ne',
      Real.log_mul (pos b a (back a b hs)).ne' (hc b).ne'] at this
    linarith
  · rintro ⟨T, hT⟩
    refine ⟨fun a => Real.exp (T a), fun a => Real.exp_pos _, fun a b hs => ?_⟩
    have p1 := pos a b hs
    have p2 := pos b a (back a b hs)
    have := hT a b hs
    rw [← Real.exp_log p1, ← Real.exp_log p2, ← Real.exp_add, ← Real.exp_add]
    congr 1; linarith

end Thermo
