import Warp.FastestRay

/-!
# How far apart can the doors be?

Two limits on a device that is fastest between two doors.  Both bite only when both doors are far away.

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

/-- The same bound by the nearer door: long range needs little net focusing only if both doors are far. -/
theorem lens_limit_near {L D₁ D₂ D : ℝ} (hL : 0 ≤ L) (hD : 0 < D) (h1 : D ≤ D₁) (h2 : D ≤ D₂)
    (hr : Continuous r) (h : Front n r θ (Icc (-D₁) (L + D₂))) (pos : ∀ s ∉ Ioo 0 L, 0 ≤ r s) :
    ∫ s in (0 : ℝ)..L, r s ≤ 2 * n / D := by
  have := h.dim
  refine (lens_limit hL (hD.trans_le h1) (hD.trans_le h2) hr h pos).trans ?_
  have e1 := one_div_le_one_div_of_le hD h1
  have e2 := one_div_le_one_div_of_le hD h2
  calc n * (1 / D₁ + 1 / D₂) ≤ n * (1 / D + 1 / D) := by gcongr
    _ = 2 * n / D := by ring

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

/-- Time through the device, by far-away clocks, with doors at distances `D₁`, `D₂` from its centre on opposite
sides (distance meaning circumference over `2π`): radius `ρ`, mass `M`, and head start `G` over light crossing the
same width in flat space. -/
noncomputable def timeThrough (M ρ G D₁ D₂ : ℝ) : ℝ :=
  D₁ + D₂ + 2 * M * (Real.log (D₁ / ρ) + Real.log (D₂ / ρ)) - G

/-- Time for the best route around it.  Leading order; right once that route clears the device. -/
noncomputable def timeAround (M D₁ D₂ : ℝ) : ℝ := D₁ + D₂ + 2 * M * Real.log ((D₁ + D₂) / M)

variable {M ρ G D₁ D₂ D : ℝ}

/-- **Against flat-space light**, with the convention for distance and time above. -/
theorem through_le_flat_iff (hM : 0 < M) (hρ : 0 < ρ) (h1 : 0 < D₁) (h2 : 0 < D₂) :
    timeThrough M ρ G D₁ D₂ ≤ D₁ + D₂ ↔ D₁ * D₂ ≤ ρ ^ 2 * Real.exp (G / (2 * M)) := by
  rw [← div_le_iff₀' (by positivity), ← Real.log_le_iff_le_exp (by positivity),
    le_div_iff₀ (by positivity), show D₁ * D₂ / ρ ^ 2 = (D₁ / ρ) * (D₂ / ρ) by field_simp,
    Real.log_mul (by positivity) (by positivity)]
  unfold timeThrough
  constructor <;> intro h <;> linarith

/-- **Against light going around.** -/
theorem through_le_around_iff (hM : 0 < M) (hρ : 0 < ρ) (h1 : 0 < D₁) (h2 : 0 < D₂) :
    timeThrough M ρ G D₁ D₂ ≤ timeAround M D₁ D₂ ↔
      D₁ * D₂ / (D₁ + D₂) ≤ ρ ^ 2 / M * Real.exp (G / (2 * M)) := by
  rw [← div_le_iff₀' (by positivity), ← Real.log_le_iff_le_exp (by positivity),
    le_div_iff₀ (by positivity),
    show D₁ * D₂ / (D₁ + D₂) / (ρ ^ 2 / M) = (D₁ / ρ) * (D₂ / ρ) / ((D₁ + D₂) / M) by field_simp,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  unfold timeThrough timeAround
  constructor <;> intro h <;> linarith

/-- With both doors at the same distance `D`. -/
theorem through_le_around_iff_same (hM : 0 < M) (hρ : 0 < ρ) (hD : 0 < D) :
    timeThrough M ρ G D D ≤ timeAround M D D ↔ D ≤ 2 * ρ ^ 2 / M * Real.exp (G / (2 * M)) := by
  rw [through_le_around_iff hM hρ hD hD, show D * D / (D + D) = D / 2 by field_simp; ring,
    show 2 * ρ ^ 2 / M * Real.exp (G / (2 * M)) = 2 * (ρ ^ 2 / M * Real.exp (G / (2 * M))) by ring]
  constructor <;> intro h <;> linarith

/-- If one door is close enough, light going around does not win however far the other door is. -/
theorem near_door (hM : 0 < M) (hρ : 0 < ρ) (h1 : 0 < D₁) (h2 : 0 < D₂)
    (near : D₁ ≤ ρ ^ 2 / M * Real.exp (G / (2 * M))) :
    timeThrough M ρ G D₁ D₂ ≤ timeAround M D₁ D₂ := by
  refine (through_le_around_iff hM hρ h1 h2).mpr (le_trans ?_ near)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Warp
