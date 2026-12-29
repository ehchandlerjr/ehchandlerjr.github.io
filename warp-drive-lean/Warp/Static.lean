import Trunk.Peak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unchanging, non-rotating devices of any shape, any strength of gravity

The metric is `-N² dt² + (space)`.  Light covers ruler distance `dl` in time `dl / N`, where `N` is the clock rate
at that place, `1` far away.  Einstein's equation gives `Δ N = 4π N (ρ + p₁ + p₂ + p₃)`; that is the
only place where the law of gravity enters.
-/

open MeasureTheory Set

namespace Warp.Static

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- If energy plus all pressures is nowhere negative, no clock runs faster than the fastest one on the edge.
`Lap` is the Laplacian of the (possibly strongly curved) space. -/
theorem clock_le (V : Submodule ℝ C(X, ℝ)) (Lap : V →ₗ[ℝ] (X → ℝ)) (B : Set X)
    (peak : ∀ u : V, ∀ x ∉ B, (∀ y, u.1 y ≤ u.1 x) → Lap u x ≤ 0)
    (φ : V) (hφ : ∀ x ∉ B, 0 < Lap φ x) (N : V) (pos : ∀ x, 0 < N.1 x) (S : X → ℝ)
    (einstein : ∀ x ∉ B, Lap N x = 4 * Real.pi * N.1 x * S x) (nonneg : ∀ x ∉ B, 0 ≤ S x)
    (edge : ∀ x ∈ B, N.1 x ≤ 1) (y : X) : N.1 y ≤ 1 :=
  Trunk.no_peak V Lap B peak φ hφ N (fun x hx => by
    rw [einstein x hx]
    have := pos x; have := nonneg x hx; have := Real.pi_pos; positivity) edge y

omit [CompactSpace X] in
/-- **Then light never beats the ruler.**  Along any path `x` with ruler speed `v`, the time is at least the
ruler length. -/
theorem time_ge_length {N : X → ℝ} (cN : Continuous N) (pos : ∀ x, 0 < N x) (le : ∀ x, N x ≤ 1)
    {x : ℝ → X} {v : ℝ → ℝ} (cx : Continuous x) (cv : Continuous v) (hv : ∀ s, 0 ≤ v s) {a b : ℝ}
    (hab : a ≤ b) : ∫ s in a..b, v s ≤ ∫ s in a..b, v s / N (x s) :=
  intervalIntegral.integral_mono_on hab (cv.intervalIntegrable _ _)
    ((cv.div (cN.comp cx) fun _ => (pos _).ne').intervalIntegrable _ _) fun _ _ =>
      le_div_self (hv _) (pos _) (le _)

omit [CompactSpace X] in
/-- Turned round: a path that light covers in less than its ruler length passes a place with a fast clock, so
somewhere energy plus all pressures is negative. -/
theorem fast_clock {N : X → ℝ} (cN : Continuous N) (pos : ∀ x, 0 < N x) {x : ℝ → X} {v : ℝ → ℝ}
    (cx : Continuous x) (cv : Continuous v) (hv : ∀ s, 0 ≤ v s) {a b : ℝ} (hab : a ≤ b)
    (early : ∫ s in a..b, v s / N (x s) < ∫ s in a..b, v s) : ∃ y, 1 < N y := by
  by_contra h
  push Not at h
  exact absurd (time_ge_length cN pos h cx cv hv hab) (not_le.mpr early)

end Warp.Static
