import Trunk.Clock
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Competitive adsorption, before any model

`ι` are the species (metal ions, protons, ligands).  `μ i` is the chemical potential of species `i` in solution, in
units of `R T`: the log of its activity, up to a constant.  `n i` is the amount held by the surface.
-/

open Finset

namespace Thermo

variable {ι : Type*} [Fintype ι]

/-- `μ · n`. -/
def pay (μ n : ι → ℝ) : ℝ := ∑ i, μ i * n i

theorem pay_sub (μ n n' : ι → ℝ) : pay μ (n - n') = pay μ n - pay μ n' := by
  simp [pay, mul_sub, sum_sub_distrib]

/-- **Level 0.**  The surface has some free energy `F` over some set `S` of possible loadings, and at equilibrium it holds
the loading with the least `F n - μ · n`.  No sites, no charges, no shape for `F`. -/
def Equilibrium (S : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (μ n : ι → ℝ) : Prop :=
  n ∈ S ∧ ∀ m ∈ S, F n - pay μ n ≤ F m - pay μ m

/-- **Forced by level 0.**  Between any two equilibria the changes in potential and loading point the same
way overall. -/
theorem same_way {S : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ} {μ μ' n n' : ι → ℝ} (h : Equilibrium S F μ n)
    (h' : Equilibrium S F μ' n') : 0 ≤ ∑ i, (μ i - μ' i) * (n i - n' i) := by
  have h1 := h.2 n' h'.1
  have h2 := h'.2 n h.1
  have : ∑ i, (μ i - μ' i) * (n i - n' i) = pay μ n - pay μ n' - pay μ' n + pay μ' n' := by
    simp only [pay, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- So raising the activity of one species alone never lowers its own uptake. -/
theorem own_uptake [DecidableEq ι] {S : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ} {μ μ' n n' : ι → ℝ}
    (h : Equilibrium S F μ n) (h' : Equilibrium S F μ' n') {i : ι} (up : μ' i < μ i)
    (rest : ∀ j ≠ i, μ j = μ' j) : n' i ≤ n i := by
  have := same_way h h'
  rw [sum_eq_single i (fun j _ hj => by rw [rest j hj, sub_self, zero_mul]) (by simp)] at this
  by_contra hc
  nlinarith

/-- **A test on data, with no model.**  Given measured pairs `(μ a, n a)`, some free energy explains them all as
equilibria exactly when no round trip through the data has `∑ μ a · (n b - n a) > 0`. -/
theorem some_model_iff {α : Type*} (μ n : α → ι → ℝ) (one : ∀ a b, n a = n b → a = b) :
    (∃ F : (ι → ℝ) → ℝ, ∀ a, Equilibrium (Set.range n) F (μ a) (n a)) ↔
      ∀ a t, Trunk.Trip (fun _ _ => True) (fun a b => -pay (μ a) (n b - n a)) a a t → 0 ≤ t := by
  rw [← Trunk.clocks_iff fun a b => ⟨_, (Trunk.Trip.rest a).next trivial⟩]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun a => F (n a), fun a b _ => ?_⟩
    have := (hF a).2 (n b) ⟨b, rfl⟩
    rw [pay_sub]; linarith
  · rintro ⟨T, hT⟩
    classical
    have hF : ∀ a, (if h : ∃ b, n b = n a then T h.choose else 0) = T a := fun a => by
      have h : ∃ b, n b = n a := ⟨a, rfl⟩
      rw [dite_eq_left h, one _ _ h.choose_spec]
    refine ⟨fun m => if h : ∃ b, n b = m then T h.choose else 0, fun a => ⟨⟨a, rfl⟩, ?_⟩⟩
    rintro _ ⟨b, rfl⟩
    have := hT a b trivial
    rw [pay_sub] at this
    simp only [hF]; linarith

/-- **Not forced by level 0: that species compete.**  Here raising species `1` alone raises the uptake of species
`0`: they bind only as a pair. -/
theorem competition_is_an_assumption : ∃ (S : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ)
    (μ μ' n n' : Fin 2 → ℝ), Equilibrium S F μ n ∧ Equilibrium S F μ' n' ∧ μ 0 = μ' 0 ∧ μ 1 < μ' 1 ∧
      n 0 < n' 0 := by
  refine ⟨{![0, 0], ![1, 1]}, fun _ => 0, ![1, -2], ![1, 0], ![0, 0], ![1, 1], ⟨by simp, ?_⟩,
    ⟨by simp, ?_⟩, by simp, by simp, by simp⟩ <;>
  · rintro m (rfl | rfl) <;> norm_num [pay, Fin.sum_univ_two]

/-- **Level 1: a site holds at most one ion, and sites ignore each other.**  `x i` is activity times binding constant.
This is the share of time a site holds `i`. -/
noncomputable def share (x : ι → ℝ) (i : ι) : ℝ := x i / (1 + ∑ j, x j)

/-- Now competition is forced: more of the others, less of `i`. -/
theorem share_falls {x y : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (le : ∀ j, x j ≤ y j) {i : ι} (same : x i = y i) :
    share y i ≤ share x i := by
  unfold share
  rw [← same]
  have h0 : 0 ≤ ∑ j, x j := sum_nonneg fun j _ => hx j
  have h1 : ∑ j, x j ≤ ∑ j, y j := sum_le_sum fun j _ => le j
  have := hx i
  gcongr

/-- It holds for any mixture of site types `s`, with amounts `q s` and any constants `K s i`. -/
theorem uptake_falls {σ : Type*} [Fintype σ] {q : σ → ℝ} {K : σ → ι → ℝ} (hq : ∀ s, 0 ≤ q s)
    (hK : ∀ s i, 0 ≤ K s i) {c c' : ι → ℝ} (hc : ∀ j, 0 ≤ c j) (le : ∀ j, c j ≤ c' j) {i : ι}
    (same : c i = c' i) : ∑ s, q s * share (fun j => K s j * c' j) i ≤
      ∑ s, q s * share (fun j => K s j * c j) i :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (share_falls (fun j => mul_nonneg (hK s j) (hc j)) (fun j => mul_le_mul_of_nonneg_left (le j) (hK s j))
      (by simp only [same])) (hq s)

/-- **Level 2: only one type of site.**  Then the ratio of two species on the surface depends only on those two. -/
theorem ratio_fixed (x : ι → ℝ) (i k : ι) : share x i * x k = share x k * x i := by
  unfold share; ring

end Thermo
