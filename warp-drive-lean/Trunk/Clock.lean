import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Round trips and clocks

Points, one-way steps between some of them, and a number `w a b` for each step.  Nothing else: no space,
no speed, no chemistry, no probability.  One theorem about round trips then has several readings.
-/

namespace Trunk

variable {α : Type*} {step : α → α → Prop} {w : α → α → ℝ}

/-- `Trip step w a b t`: some chain of steps leads from `a` to `b` with total `t`. -/
inductive Trip (step : α → α → Prop) (w : α → α → ℝ) : α → α → ℝ → Prop
  | rest (a : α) : Trip step w a a 0
  | next {a b c : α} {t : ℝ} : Trip step w a b t → step b c → Trip step w a c (t + w b c)

theorem Trip.join {a b c : α} {s t : ℝ} (h : Trip step w a b s) (k : Trip step w b c t) :
    Trip step w a c (s + t) := by
  induction k with
  | rest => simpa using h
  | next _ hs ih => rw [← add_assoc]; exact ih.next hs

/-- Along any trip, a function that drops by at most `w` on each step drops by at most the total. -/
theorem Trip.clock {T : α → ℝ} (hT : ∀ a b, step a b → T a ≤ T b + w a b) {a b : α} {t : ℝ}
    (h : Trip step w a b t) : T a ≤ T b + t := by
  induction h with
  | rest => simp
  | next _ hs ih => have := hT _ _ hs; linarith

/-- **Clocks exist exactly when no round trip comes out negative.**  Suppose every point can be reached
from every other.  Then some setting `T` makes every corrected step `w a b + T b - T a` nonnegative
if and only if no chain that returns to its start has a negative total. -/
theorem clocks_iff (conn : ∀ a b, ∃ t, Trip step w a b t) :
    (∃ T : α → ℝ, ∀ a b, step a b → 0 ≤ w a b + T b - T a) ↔
      ∀ a t, Trip step w a a t → 0 ≤ t := by
  constructor
  · rintro ⟨T, hT⟩ a t h
    have := h.clock (T := T) fun a b hs => by linarith [hT a b hs]
    linarith
  · intro h
    rcases isEmpty_or_nonempty α with he | ⟨⟨o⟩⟩
    · exact ⟨fun _ => 0, fun a => he.elim a⟩
    -- the least total from `a` to a fixed point `o`
    have bdd : ∀ a, BddBelow {t | Trip step w o a t} := fun a => by
      obtain ⟨s, hs⟩ := conn a o
      exact ⟨-s, fun t ht => by linarith [h o _ (ht.join hs)]⟩
    refine ⟨fun a => -sInf {t | Trip step w o a t}, fun a b hs => ?_⟩
    have : sInf {t | Trip step w o b t} - w a b ≤ sInf {t | Trip step w o a t} :=
      le_csInf (conn o a) fun t ht => by
        have := csInf_le (bdd b) (ht.next hs)
        linarith
    linarith

/-- **The two-way case.**  If every step can be reversed and reversing it changes the sign, then `w` is a
difference of levels exactly when every round trip totals zero.  With `w = log (k⁺ / k⁻)` this is
Wegscheider's condition for reaction rates and Kolmogorov's condition for Markov chains. -/
theorem levels_iff (conn : ∀ a b, ∃ t, Trip step w a b t) (back : ∀ a b, step a b → step b a)
    (anti : ∀ a b, step a b → w b a = -w a b) :
    (∃ T : α → ℝ, ∀ a b, step a b → w a b = T a - T b) ↔ ∀ a t, Trip step w a a t → t = 0 := by
  constructor
  · rintro ⟨T, hT⟩ a t h
    have key : ∀ {a b t}, Trip step w a b t → t = T a - T b := fun h => by
      induction h with
      | rest => simp
      | next _ hs ih => rw [ih, hT _ _ hs]; ring
    simpa using key h
  · intro h
    obtain ⟨T, hT⟩ := (clocks_iff conn).mpr fun a t ht => (h a t ht).ge
    refine ⟨T, fun a b hs => ?_⟩
    have h1 := hT a b hs
    have h2 := hT b a (back a b hs)
    rw [anti a b hs] at h2
    linarith

/-- **One shortcut alone is harmless.**  Take a network where every trip needs nonnegative time and add
one step `p → q` taking time `-c`.  If every way back from `q` to `p` takes at least `c`, clocks can still
be set so that nothing arrives before it leaves. -/
theorem one_shortcut (conn : ∀ a b, ∃ t, Trip step w a b t) {p q : α} {c : ℝ}
    (hw : ∀ a t, Trip step w a a t → 0 ≤ t) (ret : ∀ t, Trip step w q p t → c ≤ t) :
    ∃ T : α → ℝ, (∀ a b, step a b → 0 ≤ w a b + T b - T a) ∧ 0 ≤ -c + T q - T p := by
  -- measure from `q`: the least total to `a`
  have bdd : ∀ a, BddBelow {t | Trip step w q a t} := fun a => by
    obtain ⟨s, hs⟩ := conn a q
    exact ⟨-s, fun t ht => by linarith [hw q _ (ht.join hs)]⟩
  refine ⟨fun a => -sInf {t | Trip step w q a t}, fun a b hs => ?_, ?_⟩
  · have : sInf {t | Trip step w q b t} - w a b ≤ sInf {t | Trip step w q a t} :=
      le_csInf (conn q a) fun t ht => by
        have := csInf_le (bdd b) (ht.next hs)
        linarith
    linarith
  · have h1 : c ≤ sInf {t | Trip step w q p t} := le_csInf (conn q p) ret
    have h2 : sInf {t | Trip step w q q t} ≤ 0 := csInf_le (bdd q) (.rest q)
    linarith

end Trunk
