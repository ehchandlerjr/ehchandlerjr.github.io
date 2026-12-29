import Warp.Static
import Mathlib.Analysis.Real.Sqrt

/-!
# Spinning devices, any strength of gravity

The metric is `-α² dt² + γ (dx + β dt)(dx + β dt)`, unchanging in time.  `α` is the clock rate of observers at rest in the slices,
`β` the drag (frame dragging), `γ` the ruler.  Light moving along a path with unit direction `e` at ruler speed `v`
obeys `|v e + β| = α`.  `d = γ(e, β)` is the drag along the path and `b2 = |β|²`, so `d² ≤ b2`.
-/

open MeasureTheory Set

namespace Warp.Spin

/-- Ruler speed of light along the path, with drag `d` against it (`d < 0` helps).  Going back, the sign of `d` turns. -/
noncomputable def speed (α b2 d : ℝ) : ℝ := -d + √(d ^ 2 + (α ^ 2 - b2))

variable {α b2 d : ℝ}

/-- It is the light speed: `|v e + β|² = α²`. -/
theorem speed_null (h : b2 < α ^ 2) : speed α b2 d ^ 2 + 2 * speed α b2 d * d + b2 = α ^ 2 := by
  have := Real.sq_sqrt (show 0 ≤ d ^ 2 + (α ^ 2 - b2) by nlinarith [sq_nonneg d])
  unfold speed; nlinarith

theorem speed_pos (h : b2 < α ^ 2) : 0 < speed α b2 d := by
  have : |d| < √(d ^ 2 + (α ^ 2 - b2)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  have := (le_abs_self d).trans_lt this
  unfold speed; linarith

/-- **There and back takes at least as long as with no drag.** -/
theorem there_and_back (hα : 0 < α) (h0 : 0 ≤ b2) (h : b2 < α ^ 2) :
    2 / α ≤ 1 / speed α b2 d + 1 / speed α b2 (-d) := by
  have p1 := speed_pos (d := d) h
  have p2 := speed_pos (d := -d) h
  set q := √(d ^ 2 + (α ^ 2 - b2)) with hq
  have e1 : speed α b2 d = -d + q := rfl
  have e2 : speed α b2 (-d) = d + q := by simp [speed, hq]
  have hs : q ^ 2 = d ^ 2 + (α ^ 2 - b2) := Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hprod : (-d + q) * (d + q) = α ^ 2 - b2 := by nlinarith
  rw [e1] at p1 ⊢; rw [e2] at p2 ⊢
  have hsum : 1 / (-d + q) + 1 / (d + q) = 2 * q / (α ^ 2 - b2) := by
    rw [← hprod]; field_simp; ring
  have hq0 : 0 < q := by linarith
  rw [hsum, div_le_div_iff₀ hα (by linarith)]
  -- α² - b2 ≤ q α
  have h1 : (α ^ 2 - b2) ^ 2 ≤ (q * α) ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ α ^ 2 - b2), mul_nonneg (sq_nonneg d) (sq_nonneg α)]
  have := (sq_le_sq₀ (by linarith) (by positivity)).mp h1
  linarith

/-- **One way, light can gain, but less than a factor of two.** -/
theorem speed_lt_two (hα : 0 < α) (h1 : α ≤ 1) (hd : d ^ 2 ≤ b2) (h : b2 < α ^ 2) :
    speed α b2 d < 2 := by
  have h2 : -d < α := by
    have := (abs_lt.mp (abs_lt_of_sq_lt_sq (hd.trans_lt h) hα.le)).1
    linarith
  have h3 : √(d ^ 2 + (α ^ 2 - b2)) ≤ α := Real.sqrt_le_iff.mpr ⟨hα.le, by linarith⟩
  unfold speed; linarith

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- **Drag only slows these clocks further.**  `K2 ≥ 0` is the squared shear the drag gives the slices.  If energy plus all
pressures is nowhere negative, no clock runs faster than the fastest one on the edge. -/
theorem clock_le (V : Submodule ℝ C(X, ℝ)) (Lap : V →ₗ[ℝ] (X → ℝ)) (B : Set X)
    (peak : ∀ u : V, ∀ x ∉ B, (∀ y, u.1 y ≤ u.1 x) → Lap u x ≤ 0)
    (φ : V) (hφ : ∀ x ∉ B, 0 < Lap φ x) (α : V) (pos : ∀ x, 0 < α.1 x) (K2 S : X → ℝ)
    (einstein : ∀ x ∉ B, Lap α x = α.1 x * (K2 x + 4 * Real.pi * S x)) (shear : ∀ x, 0 ≤ K2 x)
    (nonneg : ∀ x ∉ B, 0 ≤ S x) (edge : ∀ x ∈ B, α.1 x ≤ 1) (y : X) : α.1 y ≤ 1 :=
  Trunk.no_peak V Lap B peak φ hφ α (fun x hx => by
    rw [einstein x hx]
    have := pos x; have := nonneg x hx; have := shear x; have := Real.pi_pos; positivity) edge y

omit [CompactSpace X] in
/-- **A round trip along one path never beats the ruler**, however fast the device spins.  `x` is the path, `w` its ruler speed. -/
theorem round_trip {α b2 : X → ℝ} {d : ℝ → ℝ} {x : ℝ → X} {w : ℝ → ℝ} (cα : Continuous α) (cb : Continuous b2)
    (cd : Continuous d) (cx : Continuous x) (cw : Continuous w) (hw : ∀ s, 0 ≤ w s)
    (pos : ∀ y, 0 < α y) (le : ∀ y, α y ≤ 1) (h0 : ∀ y, 0 ≤ b2 y) (h : ∀ y, b2 y < α y ^ 2) {a b : ℝ}
    (hab : a ≤ b) : 2 * ∫ s in a..b, w s ≤
      (∫ s in a..b, w s / speed (α (x s)) (b2 (x s)) (d s)) +
        ∫ s in a..b, w s / speed (α (x s)) (b2 (x s)) (-d s) := by
  have c1 : Continuous fun s => w s / speed (α (x s)) (b2 (x s)) (d s) :=
    cw.div (by unfold speed; fun_prop) fun s => (speed_pos (h _)).ne'
  have c2 : Continuous fun s => w s / speed (α (x s)) (b2 (x s)) (-d s) :=
    cw.div (by unfold speed; fun_prop) fun s => (speed_pos (h _)).ne'
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ((cw.const_mul 2).intervalIntegrable _ _)
    ((c1.add c2).intervalIntegrable _ _) fun s _ => ?_
  have h1 := there_and_back (d := d s) (pos (x s)) (h0 (x s)) (h (x s))
  have h2 : 2 ≤ 2 / α (x s) := le_div_self (by norm_num) (pos _) (le _)
  have := mul_le_mul_of_nonneg_left (h2.trans h1) (hw s)
  calc 2 * w s = w s * 2 := mul_comm _ _
    _ ≤ _ := this
    _ = _ := by ring

/-- **The spinning ring, weak gravity.**  Material speed `v`, held together by its own tension `v²` times its density.  Per unit of energy, its null
energy for light running along with it is `1 - 2v/(1 + v²)`: never negative, zero only at light speed. -/
theorem ring_null (v : ℝ) : 1 - 2 * v / (1 + v ^ 2) = (1 - v) ^ 2 / (1 + v ^ 2) := by
  field_simp; ring

end Warp.Spin
