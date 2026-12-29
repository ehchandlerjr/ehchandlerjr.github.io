import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Cancelling tides with ordinary masses

A tide stretches a free-falling body along some directions and squeezes it along others: along the unit vector `v`
at the rate `∑ E i j v i v j`.  A small mass `M` at distance `d` in direction `n` adds
`w (3 (n · v)² - 1)`, with `w = M / d³` (`G = 1`).  This is Newton's law; the masses need not be round if they are cut up small.
-/

open Finset

namespace Warp.Tides

variable {ι : Type*} [Fintype ι]

def dot (n v : Fin 3 → ℝ) : ℝ := ∑ i, n i * v i

/-- Stretching along `v` caused by masses of weight `w a` in directions `n a`. -/
def tide (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ a, w a * (3 * dot (n a) v ^ 2 - 1)

/-- **The price.**  If ordinary masses undo a stretch `e` along any one direction, their weights `M / d³` add up to at
least `e`. -/
theorem price {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) {n : ι → Fin 3 → ℝ} {v : Fin 3 → ℝ} {e : ℝ}
    (undo : e + tide w n v = 0) : e ≤ ∑ a, w a := by
  have : -∑ a, w a ≤ tide w n v := by
    rw [tide, ← sum_neg_distrib]
    exact sum_le_sum fun a _ => by nlinarith [mul_nonneg (hw a) (sq_nonneg (dot (n a) v))]
  linarith

/-- In mass: with every mass at least `R` away, the total is at least `e R³`. -/
theorem price_mass {M d : ι → ℝ} (hM : ∀ a, 0 ≤ M a) {R : ℝ} (hR : 0 < R) (hd : ∀ a, R ≤ d a)
    {n : ι → Fin 3 → ℝ} {v : Fin 3 → ℝ} {e : ℝ} (undo : e + tide (fun a => M a / d a ^ 3) n v = 0) :
    e * R ^ 3 ≤ ∑ a, M a := by
  have h0 : ∀ a, 0 ≤ M a / d a ^ 3 := fun a =>
    div_nonneg (hM a) (pow_nonneg (hR.le.trans (hd a)) 3)
  refine (mul_le_mul_of_nonneg_right (price h0 undo) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  have hp : 0 < d a ^ 3 := pow_pos (hR.trans_le (hd a)) 3
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (hd a) 3) (hM a)

/-- **Every tide in an empty room can be undone at a point, at exactly that price.**  `E` are the stretches along the principal
axes; in an empty room they add up to zero.  Masses on the three axes do it. -/
theorem undo_any (E : Fin 3 → ℝ) (empty : ∑ i, E i = 0) {k : Fin 3} (top : ∀ i, E i ≤ E k) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = E k ∧
      ∀ v, ∑ i, v i ^ 2 = 1 → ∑ i, E i * v i ^ 2 + tide w (fun a i => if i = a then 1 else 0) v = 0 := by
  refine ⟨fun i => (E k - E i) / 3, fun i => by linarith [top i], ?_, fun v hv => ?_⟩
  · simp only [Fin.sum_univ_three] at *; linarith
  · have hd : ∀ a : Fin 3, dot (fun i => if i = a then 1 else 0) v = v a := fun a => by simp [dot]
    simp only [tide, hd]
    simp only [Fin.sum_univ_three] at *
    linear_combination (E k) * hv + (1 / 3 : ℝ) * empty

/-- **What masses outside can never change.**  Their stretches along three perpendicular directions add up to zero.  Matter inside
the room, of density `ρ`, adds `-4π ρ` to that sum, so its own squeeze cannot be undone from outside. -/
theorem sum_zero (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (unit : ∀ a, ∑ i, n a i ^ 2 = 1) :
    ∑ k, tide w n (fun i => if i = k then 1 else 0) = 0 := by
  have hd : ∀ (a : ι) (k : Fin 3), dot (n a) (fun i => if i = k then 1 else 0) = n a k := fun a k => by
    simp [dot]
  simp only [tide, hd]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  have := unit a
  simp only [Fin.sum_univ_three] at *
  linear_combination 3 * w a * this

end Warp.Tides
