import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# No peak without a source

Nothing here is about space, heat or gravity.  `L` is any linear rule that is never positive at a peak: "how much
the surroundings exceed this point".  If `L u` is never negative away from the edge `B`, then `u` is nowhere
larger than on the edge.

`φ` is one test function with `L φ > 0`.  It says that every point away from the edge is really tied to
the rest.
-/

namespace Trunk

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem no_peak (V : Submodule ℝ C(X, ℝ)) (L : V →ₗ[ℝ] (X → ℝ)) (B : Set X)
    (peak : ∀ u : V, ∀ x ∉ B, (∀ y, u.1 y ≤ u.1 x) → L u x ≤ 0)
    (φ : V) (hφ : ∀ x ∉ B, 0 < L φ x) (u : V) (hu : ∀ x ∉ B, 0 ≤ L u x) {c : ℝ}
    (edge : ∀ x ∈ B, u.1 x ≤ c) (y : X) : u.1 y ≤ c := by
  have : Nonempty X := ⟨y⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, φ.1 x ≤ K := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.1.continuous.continuousOn
    exact ⟨_, fun z => hx (Set.mem_univ z)⟩
  have key : ∀ ε > 0, u.1 y ≤ c + ε * (K - φ.1 y) := fun ε hε => by
    obtain ⟨x, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (u + ε • φ).1.continuous.continuousOn
    have hx : ∀ z, (u + ε • φ).1 z ≤ (u + ε • φ).1 x := fun z => hm (Set.mem_univ z)
    have hB : x ∈ B := by
      by_contra hB
      have h1 := peak (u + ε • φ) x hB hx
      rw [map_add, map_smul] at h1
      have h2 := mul_pos hε (hφ x hB)
      have h3 := hu x hB
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      linarith
    have h1 : u.1 y + ε * φ.1 y ≤ u.1 x + ε * φ.1 x := hx y
    have h2 := edge x hB
    have h3 := mul_le_mul_of_nonneg_left (hK x) hε.le
    linarith
  by_contra hc
  have h0 : 0 < u.1 y - c := by linarith
  have h1 : 0 ≤ K - φ.1 y := by linarith [hK y]
  have h2 := key ((u.1 y - c) / (2 * (K - φ.1 y + 1))) (by positivity)
  have h3 : (u.1 y - c) / (2 * (K - φ.1 y + 1)) * (K - φ.1 y) ≤ (u.1 y - c) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Trunk
