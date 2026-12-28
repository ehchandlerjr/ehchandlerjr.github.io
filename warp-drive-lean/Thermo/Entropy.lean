import Trunk.Reach
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Module

/-!
# Entropy from "can be turned into"

After Lieb and Yngvason (1999); a formalization of known mathematics, not a new result.

* `M`: amounts of stuff in given states.  They can be combined (`+`) and scaled (`t • x`).
* `le x y`: `x` can be turned into `y` with no lasting change elsewhere except a weight moved.

There is no temperature, heat, energy, volume, molecule or probability here.  Every property of
`le` is a named hypothesis of the theorem that uses it.
-/

open scoped NNReal

namespace Thermo

variable {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]

/-- Doing two things side by side. -/
def Consistent (le : M → M → Prop) : Prop :=
  ∀ x x' y y', le x y → le x' y' → le (x + x') (y + y')

/-- What can be done can be done at any size. -/
def Scales (le : M → M → Prop) : Prop := ∀ (t : ℝ≥0), 0 < t → ∀ x y, le x y → le (t • x) (t • y)

/-- What can be done with the help of an arbitrarily small extra can be done without it. -/
def Stable (le : M → M → Prop) : Prop :=
  ∀ x y a b, (∀ ε : ℝ≥0, 0 < ε → le (x + ε • a) (y + ε • b)) → le x y

variable {le : M → M → Prop}

/-- **Cancellation.**  A bystander that comes back unchanged was never needed. -/
theorem cancel (rfl' : ∀ x, le x x) (tr : ∀ x y z, le x y → le y z → le x z)
    (co : Consistent le) (sc : Scales le) (st : Stable le) {x y c : M}
    (h : le (x + c) (y + c)) : le x y := by
  -- do the job in `k` equal parts, reusing a bystander `k` times smaller
  have parts : ∀ (δ : ℝ≥0), 0 < δ → ∀ k : ℕ,
      le ((k * δ) • x + δ • c) ((k * δ) • y + δ • c) := by
    intro δ hδ k
    induction k with
    | zero => simpa using rfl' _
    | succ k ih =>
      have h1 := sc δ hδ _ _ h
      have h2 := co _ _ _ _ ih (rfl' (δ • x))
      have h3 := co _ _ _ _ (rfl' ((k * δ) • y)) h1
      refine tr _ _ _ ?_ (tr _ _ _ h2 ?_)
      · convert rfl' _ using 1; push_cast; module
      · convert h3 using 1
        · module
        · push_cast; module
  have unit : ∀ k : ℕ, 0 < k → le (x + (k : ℝ≥0)⁻¹ • c) (y + (k : ℝ≥0)⁻¹ • c) := by
    intro k hk
    have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    have := parts (k : ℝ≥0)⁻¹ (by positivity) k
    simpa [mul_inv_cancel₀ hk'] using this
  refine st x y c c fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk0 : 0 < k := by
    have : (0 : ℝ≥0) < k := lt_of_le_of_lt zero_le hk
    exact_mod_cast this
  have hle : (k : ℝ≥0)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ (by exact_mod_cast hk0) hε]; exact hk.le
  have h4 := co _ _ _ _ (unit k hk0) (rfl' ((ε - (k : ℝ≥0)⁻¹) • c))
  convert h4 using 1 <;> rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hle]

/-- Interconvertible: each can be turned into the other. -/
def Equiv (le : M → M → Prop) (x y : M) : Prop := le x y ∧ le y x

/-- **The entropy principle.**  Suppose two things of the same total amount are each
interconvertible with a mixture of a low reference state `x₀` and a high one `x₁`.  Then one can
be turned into the other exactly when it holds no more of `x₁`.  That amount is the entropy.
Adding systems adds these amounts, so entropy is additive. -/
theorem entropy_principle (rfl' : ∀ x, le x x) (tr : ∀ x y z, le x y → le y z → le x z)
    (co : Consistent le) (sc : Scales le) (st : Stable le) {x₀ x₁ : M}
    (h01 : le x₀ x₁) (h10 : ¬ le x₁ x₀) {A B : M} {a₀ a₁ b₀ b₁ : ℝ≥0}
    (hA : Equiv le A (a₀ • x₀ + a₁ • x₁)) (hB : Equiv le B (b₀ • x₀ + b₁ • x₁))
    (amount : a₀ + a₁ = b₀ + b₁) : le A B ↔ a₁ ≤ b₁ := by
  have scale0 : ∀ t : ℝ≥0, le (t • x₀) (t • x₁) := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using rfl' _
    · exact sc t (pos_iff_ne_zero.mpr ht) _ _ h01
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨d, rfl⟩ := exists_add_of_le hlt.le
    have hd : 0 < d := by simpa using hlt
    have hb : b₀ = a₀ + d := by
      have : a₀ + d + b₁ = b₀ + b₁ := by rw [← amount]; ring
      exact (add_right_cancel this).symm
    subst hb
    have h' := tr _ _ _ hA.2 (tr _ _ _ h hB.1)
    have h2 : le (d • x₁) (d • x₀) := by
      refine cancel rfl' tr co sc st (c := a₀ • x₀ + b₁ • x₁) ?_
      convert h' using 1 <;> module
    have h3 := sc d⁻¹ (by positivity) _ _ h2
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, one_smul] at h3
    exact h10 h3
  · intro h
    obtain ⟨d, rfl⟩ := exists_add_of_le h
    have ha : a₀ = b₀ + d := by
      have : a₀ + a₁ = b₀ + d + a₁ := by rw [amount]; ring
      exact add_right_cancel this
    subst ha
    refine tr _ _ _ hA.1 (tr _ _ _ ?_ hB.2)
    have h2 := co _ _ _ _ (rfl' (b₀ • x₀ + a₁ • x₁)) (scale0 d)
    convert h2 using 1 <;> module

/-- **Entropy exists.**  If `x` lies between the references and can be compared with every mixture
of them, some mixture is interconvertible with it.  `s` is its entropy.  Transitivity of `le` is
not needed here; it is needed in `entropy_principle`. -/
theorem entropy_exists (rfl' : ∀ x, le x x)
    (co : Consistent le) (sc : Scales le) (st : Stable le) {x₀ x₁ x : M} (h01 : le x₀ x₁)
    (h0 : le x₀ x) (h1 : le x x₁)
    (comparable : ∀ a b : ℝ≥0, a + b = 1 →
      le (a • x₀ + b • x₁) x ∨ le x (a • x₀ + b • x₁)) :
    ∃ a s : ℝ≥0, a + s = 1 ∧ Equiv le x (a • x₀ + s • x₁) := by
  set L : Set ℝ≥0 := {s | s ≤ 1 ∧ le ((1 - s) • x₀ + s • x₁) x} with hL
  have hne : L.Nonempty := ⟨0, zero_le, by simpa using h0⟩
  have hbd : BddAbove L := ⟨1, fun s hs => hs.1⟩
  set s := sSup L
  have hs1 : s ≤ 1 := csSup_le hne fun t ht => ht.1
  have hsum : (1 - s) + s = 1 := tsub_add_cancel_of_le hs1
  refine ⟨1 - s, s, hsum, ?_, ?_⟩
  · -- slightly above `s`, the mixture is no longer below `x`, so it is above
    refine st _ _ x₀ x₁ fun ε hε => ?_
    rcases le_or_gt (s + ε) 1 with hle | hgt
    · have hn : ¬ le ((1 - (s + ε)) • x₀ + (s + ε) • x₁) x := fun h => by
        have := le_csSup hbd (show s + ε ∈ L from ⟨hle, h⟩)
        exact absurd this (not_le.mpr (lt_add_of_pos_right s hε))
      have hc := (comparable (1 - (s + ε)) (s + ε) (tsub_add_cancel_of_le hle)).resolve_left hn
      have e : 1 - s = (1 - (s + ε)) + ε := by
        apply add_right_cancel (b := s)
        rw [hsum, add_assoc, add_comm ε s, tsub_add_cancel_of_le hle]
      have := co _ _ _ _ hc (rfl' (ε • x₀))
      rw [e]
      convert this using 1; module
    · -- `s + ε > 1`: use `x ≤ x₁`
      have hd : 1 - s ≤ ε := by rw [tsub_le_iff_left]; exact hgt.le
      obtain ⟨d, hd'⟩ := exists_add_of_le hd
      have hx : ∀ t : ℝ≥0, le (t • x₀) (t • x₁) := fun t => by
        rcases eq_or_ne t 0 with rfl | ht
        · simpa using rfl' _
        · exact sc t (pos_iff_ne_zero.mpr ht) _ _ h01
      have h2 := co _ _ _ _ (co _ _ _ _ h1 (rfl' ((1 - s) • x₀))) (hx d)
      have e1 : x + ε • x₀ = x + (1 - s) • x₀ + d • x₀ := by rw [hd']; module
      have e2 : (1 - s) • x₀ + s • x₁ + ε • x₁ = x₁ + (1 - s) • x₀ + d • x₁ := by
        have : x₁ = ((1 - s) + s) • x₁ := by rw [hsum, one_smul]
        rw [hd']; nth_rw 3 [this]; module
      rw [e1, e2]; exact h2
  · -- slightly below `s`, the mixture is below `x`
    refine st _ _ x₀ x₁ fun ε hε => ?_
    rcases eq_or_ne s 0 with h | h
    · have hx : le (ε • x₀) (ε • x₁) := sc ε hε _ _ h01
      have := co _ _ _ _ h0 hx
      rw [h]; simpa using this
    · obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hne
        (tsub_lt_self (pos_iff_ne_zero.mpr h) hε)
      have hts : t ≤ s := le_csSup hbd ht
      obtain ⟨d, hd⟩ := exists_add_of_le hts
      have hdε : d ≤ ε := by
        have : s ≤ t + ε := tsub_le_iff_right.mp hst.le
        rw [hd] at this
        exact le_of_add_le_add_left this
      obtain ⟨u, hu⟩ := exists_add_of_le hdε
      have e : 1 - t = (1 - s) + d := by
        apply add_right_cancel (b := t)
        rw [tsub_add_cancel_of_le ht.1, add_assoc, add_comm d t, ← hd, hsum]
      have hx : ∀ t : ℝ≥0, le (t • x₀) (t • x₁) := fun t => by
        rcases eq_or_ne t 0 with rfl | ht
        · simpa using rfl' _
        · exact sc t (pos_iff_ne_zero.mpr ht) _ _ h01
      have h2 := co _ _ _ _ (co _ _ _ _ ht.2 (rfl' (d • x₁))) (hx u)
      rw [e] at h2
      have e1 : (1 - s) • x₀ + s • x₁ + ε • x₀
          = ((1 - s) + d) • x₀ + t • x₁ + d • x₁ + u • x₀ := by
        rw [hu]; nth_rw 2 [hd]; module
      have e2 : x + ε • x₁ = x + d • x₁ + u • x₁ := by rw [hu]; module
      rw [e1, e2]; exact h2

/-- **Second law for chains of processes**: the trunk theorem read for states of matter. -/
theorem second_law {State V : Type*} [Preorder V] {process : State → State → Prop}
    (entropy : State → V) (h : ∀ p q, process p q → entropy p ≤ entropy q) {p q : State}
    (hq : ¬ entropy p ≤ entropy q) : ¬ Trunk.Chain process p q :=
  Trunk.unreachable (le := (· ≤ ·)) (fun _ _ _ => le_trans) entropy h hq

/-- The hypotheses of the entropy theorems can all hold at once: the simplest model. -/
theorem entropy_hypotheses_satisfiable :
    (∀ x : ℝ≥0, x ≤ x) ∧ (∀ x y z : ℝ≥0, x ≤ y → y ≤ z → x ≤ z) ∧
      Consistent (fun x y : ℝ≥0 => x ≤ y) ∧ Scales (fun x y : ℝ≥0 => x ≤ y) ∧
      Stable (fun x y : ℝ≥0 => x ≤ y) ∧ (0 : ℝ≥0) ≤ 1 ∧ ¬ (1 : ℝ≥0) ≤ 0 := by
  refine ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ _ _ => add_le_add,
    fun t _ x y h => ?_, fun x y a b h => ?_, zero_le_one, by simp⟩
  · simpa using mul_le_mul_of_nonneg_left h t.2
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hb : 0 < b + 1 := by positivity
    have h1 := h (δ / (b + 1)) (by positivity)
    calc x ≤ x + (δ / (b + 1)) • a := le_self_add
      _ ≤ y + (δ / (b + 1)) • b := h1
      _ ≤ y + δ := by
        refine add_le_add le_rfl ?_
        rw [smul_eq_mul, div_mul_eq_mul_div, div_le_iff₀ hb]
        exact mul_le_mul_of_nonneg_left le_self_add δ.2

end Thermo
