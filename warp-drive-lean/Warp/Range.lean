import Warp.FastestRay

/-!
# How far apart can the doors be?

Two limits on a device that is fastest between two doors.

1. *Neighbouring light.*  If the device focuses the ray by a net amount `F > 0`, it acts as a lens, and the
   ray stops being fastest beyond a set distance.  No law of gravity.
2. *Light going around.*  With mass `M`, light passing at a distance from the device wins in the end.  The two
   travel times are taken as given here; they are the standard leading-order ones of Einstein's gravity.
-/

open MeasureTheory Set

namespace Warp.Ray

variable {n : ℝ} {θ r : ℝ → ℝ} {a b : ℝ}

theorem Front.antitone (h : Front n r θ (Icc a b)) (pos : ∀ s ∈ Icc a b, 0 ≤ r s) :
    AntitoneOn θ (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) h.smooth.continuous.continuousOn
    (h.smooth.differentiable one_ne_zero).differentiableOn fun s hs => by
      have hs' := interior_subset hs
      have := h.rule s hs'
      have := pos s hs'
      have : 0 ≤ θ s ^ 2 / n := div_nonneg (sq_nonneg _) h.dim.le
      linarith

/-- While nothing defocuses, `1 / θ` grows at least at rate `1 / n`, on either sign of `θ`. -/
theorem Front.inv_grows (hab : a ≤ b) (h : Front n r θ (Icc a b)) (pos : ∀ s ∈ Icc a b, 0 ≤ r s)
    (ne : ∀ s ∈ Icc a b, θ s ≠ 0) : (b - a) / n ≤ (θ b)⁻¹ - (θ a)⁻¹ := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s => (θ s)⁻¹) (-deriv θ s / θ s ^ 2) s := fun s hs =>
    ((h.smooth.differentiable one_ne_zero s).hasDerivAt).fun_inv (ne s hs)
  have := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := fun s => (θ s)⁻¹) (C := 1 / n)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' := interior_subset hs
      rw [(hd s hs').deriv, le_div_iff₀ (by have := ne s hs'; positivity)]
      have := h.rule s hs'
      have := pos s hs'
      have : 1 / n * θ s ^ 2 = θ s ^ 2 / n := by ring
      linarith) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  calc (b - a) / n = 1 / n * (b - a) := by ring
    _ ≤ _ := this

/-- After a distance `b - a` without defocusing, rays cannot be spreading faster than `n / (b - a)`: the
rate from a point source. -/
theorem Front.spread_le (hab : a < b) (h : Front n r θ (Icc a b)) (pos : ∀ s ∈ Icc a b, 0 ≤ r s) :
    θ b ≤ n / (b - a) := by
  have hL : 0 < b - a := by linarith
  rcases le_or_gt (θ b) 0 with h0 | h0
  · exact h0.trans (div_nonneg h.dim.le hL.le)
  have big : ∀ s ∈ Icc a b, 0 < θ s := fun s hs =>
    h0.trans_le (h.antitone pos hs ⟨hab.le, le_rfl⟩ hs.2)
  have g := h.inv_grows hab.le pos fun s hs => (big s hs).ne'
  have ha := inv_pos.mpr (big a ⟨le_rfl, hab.le⟩)
  have g' : (b - a) / n ≤ (θ b)⁻¹ := by linarith
  have := h.dim
  rw [div_le_iff₀ this, inv_mul_eq_div, le_div_iff₀ h0] at g'
  rw [le_div_iff₀ hL]; linarith

/-- And if they are to survive a further distance `b - a`, they cannot be closing faster than that. -/
theorem Front.closing_le (hab : a < b) (h : Front n r θ (Icc a b)) (pos : ∀ s ∈ Icc a b, 0 ≤ r s) :
    -(n / (b - a)) ≤ θ a := by
  have hL : 0 < b - a := by linarith
  rcases le_or_gt 0 (θ a) with h0 | h0
  · exact (neg_nonpos.mpr (div_nonneg h.dim.le hL.le)).trans h0
  have small : ∀ s ∈ Icc a b, θ s < 0 := fun s hs =>
    (h.antitone pos ⟨le_rfl, hab.le⟩ hs hs.1).trans_lt h0
  have g := h.inv_grows hab.le pos fun s hs => (small s hs).ne
  have hb := inv_lt_zero.mpr (small b ⟨hab.le, le_rfl⟩)
  have g' : (b - a) / n ≤ (-θ a)⁻¹ := by rw [inv_neg]; linarith
  have := h.dim
  have h1 : 0 < -θ a := by linarith
  rw [div_le_iff₀ this, inv_mul_eq_div, le_div_iff₀ h1] at g'
  have : -θ a ≤ n / (b - a) := by rw [le_div_iff₀ hL]; linarith
  linarith

/-- **The lens limit.**  A device occupies `[0, L]`; nothing outside it defocuses.  If a front runs from a
distance `D₁` before it to a distance `D₂` after it, the net focusing inside is at most
`n (1 / D₁ + 1 / D₂)`.  Negative stretches inside count towards the net. -/
theorem lens_limit {L D₁ D₂ : ℝ} (hL : 0 ≤ L) (h1 : 0 < D₁) (h2 : 0 < D₂) (hr : Continuous r)
    (h : Front n r θ (Icc (-D₁) (L + D₂))) (pos : ∀ s ∉ Ioo 0 L, 0 ≤ r s) :
    ∫ s in (0 : ℝ)..L, r s ≤ n * (1 / D₁ + 1 / D₂) := by
  have sub : ∀ {p q}, -D₁ ≤ p → q ≤ L + D₂ → Front n r θ (Icc p q) := fun hp hq =>
    ⟨h.dim, h.smooth, fun s hs => h.rule s ⟨hp.trans hs.1, hs.2.trans hq⟩⟩
  have e1 := (sub (p := -D₁) (q := 0) le_rfl (by linarith)).spread_le (by linarith)
    fun s hs => pos s fun hc => by linarith [hs.2, hc.1]
  have e2 := (sub (p := L) (q := L + D₂) (by linarith) le_rfl).closing_le (by linarith)
    fun s hs => pos s fun hc => by linarith [hs.1, hc.2]
  have e3 := inside_total hL hr (sub (p := 0) (q := L) (by linarith) (by linarith))
  rw [sub_neg_eq_add, zero_add] at e1
  rw [add_sub_cancel_left] at e2
  have : n * (1 / D₁ + 1 / D₂) = n / D₁ + n / D₂ := by ring
  linarith

/-- **Range from focusing.**  With equal distances `D` and net focusing `F > 0`, the ray can be fastest only
for `D ≤ 2 n / F`. -/
theorem range_le {L D F : ℝ} (hL : 0 ≤ L) (hD : 0 < D) (hF : 0 < F) (hr : Continuous r)
    (h : Front n r θ (Icc (-D) (L + D))) (pos : ∀ s ∉ Ioo 0 L, 0 ≤ r s)
    (net : F ≤ ∫ s in (0 : ℝ)..L, r s) : D ≤ 2 * n / F := by
  have := net.trans (lens_limit hL hD hD hr h pos)
  rw [le_div_iff₀ hF]
  have e : n * (1 / D + 1 / D) * D = 2 * n := by field_simp; ring
  nlinarith

end Warp.Ray

namespace Warp

/-- Time through the device, doors at distance `D` on either side of its centre: radius `ρ`, mass `M`, and
head start `G` over light crossing the same width in flat space. -/
noncomputable def timeThrough (M ρ G D : ℝ) : ℝ := 2 * D + 4 * M * Real.log (D / ρ) - G

/-- Time for the best route around it, far out. -/
noncomputable def timeAround (M D : ℝ) : ℝ := 2 * D + 2 * M * Real.log (2 * D / M)

/-- **Range against flat-space light.**  Up to `D = ρ exp (G / 4M)`. -/
theorem through_le_flat_iff {M ρ G D : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hD : 0 < D) :
    timeThrough M ρ G D ≤ 2 * D ↔ D ≤ ρ * Real.exp (G / (4 * M)) := by
  rw [← div_le_iff₀' hρ, ← Real.log_le_iff_le_exp (by positivity), le_div_iff₀ (by positivity)]
  unfold timeThrough
  constructor <;> intro h <;> linarith

/-- **Range from mass.**  Given those two times, going through is no slower than going around exactly up to
`D = (2 ρ² / M) exp (G / 2M)`. -/
theorem through_le_around_iff {M ρ G D : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hD : 0 < D) :
    timeThrough M ρ G D ≤ timeAround M D ↔ D ≤ 2 * ρ ^ 2 / M * Real.exp (G / (2 * M)) := by
  have hc : 0 < 2 * ρ ^ 2 / M := by positivity
  rw [← div_le_iff₀' hc, ← Real.log_le_iff_le_exp (by positivity), le_div_iff₀ (by positivity)]
  have e : Real.log (D / (2 * ρ ^ 2 / M)) = 2 * Real.log (D / ρ) - Real.log (2 * D / M) := by
    rw [show D / (2 * ρ ^ 2 / M) = (D / ρ) ^ 2 / (2 * D / M) by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [e]; unfold timeThrough timeAround
  constructor <;> intro h <;> linarith

end Warp
