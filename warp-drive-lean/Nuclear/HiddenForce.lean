import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A hidden force cannot be strong for one substance only

A new force is carried by some number of fields `i`.  Substance `a` has charge `a i` for each of them.  The strength between two
substances is the sum of products of charges, over fields that all attract like charges (or all repel them).
-/

open Finset

namespace Nuclear

variable {ι : Type*} [Fintype ι]

/-- Strength of the force between two substances. -/
def strength (a b : ι → ℝ) : ℝ := ∑ i, a i * b i

/-- **The price of a special substance.**  If ordinary matter `o` feels the force from itself by at most `q`, and the special substance
`s` acts on ordinary matter with strength `p`, then `s` acts on itself with strength at least `p² / q`. -/
theorem special_substance (s o : ι → ℝ) {p q : ℝ} (hq : 0 < q) (ordinary : strength o o ≤ q)
    (hp : 0 ≤ p) (push : p ≤ strength s o) : p ^ 2 / q ≤ strength s s := by
  have cs : strength s o ^ 2 ≤ strength s s * strength o o := by
    have := sum_mul_sq_le_sq_mul_sq univ s o
    simpa only [strength, sq] using this
  have h0 : 0 ≤ strength s s := sum_nonneg fun i _ => mul_self_nonneg _
  rw [div_le_iff₀ hq]
  calc p ^ 2 ≤ strength s o ^ 2 := pow_le_pow_left₀ hp push 2
    _ ≤ strength s s * strength o o := cs
    _ ≤ strength s s * q := mul_le_mul_of_nonneg_left ordinary h0

/-- **The way out.**  With one field that attracts and one that repels, ordinary matter can feel nothing from itself while a special
substance acts on it and not on itself.  So the theorem needs all fields to be of the same kind. -/
theorem way_out : ∃ s o : ℝ × ℝ, o.1 * o.1 - o.2 * o.2 = 0 ∧ s.1 * s.1 - s.2 * s.2 = 0 ∧
    0 < s.1 * o.1 - s.2 * o.2 := ⟨(1, -1), (1, 1), by norm_num, by norm_num, by norm_num⟩

end Nuclear
