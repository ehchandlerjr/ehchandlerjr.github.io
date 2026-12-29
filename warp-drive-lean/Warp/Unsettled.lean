import Trunk.Speak
import Warp.FastestRay

/-!
# What a limit on negative energy leaves open

`Trunk/Speak.lean` read for one light ray.  Situations are pairs `(r, θ)` with a front from `0` to `1`
that starts flat.  The assumption is a limit of strength `κ`.  The question is whether the front arrives
opening, as a shortcut would need.
-/

open Set

namespace Warp.Ray

/-- **The limit does not settle it**, for any strength `κ > 0`: opening is neither forced nor ruled out. -/
theorem opening_unsettled {n κ : ℝ} (hn : 0 < n) (hκ : 0 < κ) :
    let Sit := {p : (ℝ → ℝ) × (ℝ → ℝ) // Front n p.1 p.2 (Icc 0 1) ∧ p.2 0 = 0}
    let Holds : Sit → Bool → Prop := fun m b => if b then 0 < m.1.2 1 else Limited κ m.1.1
    ¬ Trunk.forced Holds (· = false) true ∧
      ¬ ∀ m, Trunk.allowed Holds (· = false) m → ¬ Holds m true := by
  intro Sit Holds
  obtain ⟨r, θ, -, -, lim, front, h0, h1⟩ := finite_survives hκ hn
  have flat : Front n (fun _ => 0) (fun _ => 0) (Icc 0 1) :=
    ⟨hn, contDiff_const, fun s _ => by simp⟩
  refine Trunk.unsettled Holds (m := ⟨(r, θ), front, h0⟩) (k := ⟨(fun _ => 0, fun _ => 0), flat, rfl⟩)
    ?_ ?_ ?_ ?_
  · rintro _ rfl; simpa [Holds] using lim
  · simpa [Holds] using h1
  · rintro _ rfl
    have : Limited κ fun _ => (0 : ℝ) := fun g _ => by
      have : 0 ≤ ∫ s, deriv g s ^ 2 := MeasureTheory.integral_nonneg fun s => sq_nonneg _
      simp only [zero_mul, MeasureTheory.integral_zero]
      nlinarith
    simpa [Holds] using this
  · simp [Holds]

end Warp.Ray
