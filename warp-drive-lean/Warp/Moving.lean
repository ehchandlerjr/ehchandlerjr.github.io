import Warp.HeadStart

/-!
# Moving and switched-on devices, weak gravity

A light signal runs along the `x` axis.  A source event at time `τ` and place `(y, b)`, with `b` its distance from the
axis, lies `v = y - τ` before the *light front*: the plane that travels with the signal.  In weak gravity, with no
waves coming in from outside, the delay is the sum over the past of

  `2 T_kk / v`,   `T_kk` = energy density + pressure along the path - 2 × momentum density along the path.

`plane_time` and `plane_rate` are the change of variable behind this.  If the source is isolated, each
plane `v = const` carries the same total `M = (energy) - (momentum along the path)`, however the source moves.  That
conservation law is an input here.
-/

open MeasureTheory Set

namespace Warp.Moving

/-- Distance from the source place to the signal at time `s`. -/
noncomputable def dist (y b s : ℝ) : ℝ := √((s - y) ^ 2 + b ^ 2)

/-- What the signal feels at time `s` left the source a time `dist` earlier, which is `dist - (s - y)` before the
light front. -/
theorem plane_time (y b s : ℝ) : y - (s - dist y b s) = dist y b s - (s - y) := by ring

/-- So `ds / dist = dτ / v`. -/
theorem plane_rate {y b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => s - dist y b s) ((dist y b s - (s - y)) / dist y b s) s := by
  have h0 : 0 < (s - y) ^ 2 + b ^ 2 := by positivity
  have h1 : HasDerivAt (fun s => (s - y) ^ 2 + b ^ 2) (2 * (s - y)) s := by
    simpa using (((hasDerivAt_id s).sub_const y).pow 2).add_const (b ^ 2)
  have h2 : 0 < dist y b s := Real.sqrt_pos.mpr h0
  refine ((hasDerivAt_id s).sub (h1.sqrt h0.ne')).congr_deriv ?_
  change 1 - 2 * (s - y) / (2 * dist y b s) = _
  field_simp

/-- And the source is always behind the light front. -/
theorem plane_pos {y b : ℝ} (hb : b ≠ 0) (s : ℝ) : 0 < dist y b s - (s - y) := by
  have : |s - y| < dist y b s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have : 0 < b ^ 2 := by positivity
                                              linarith)
  linarith [le_abs_self (s - y)]

variable {X : Type*} [MeasurableSpace X]

/-- What one plane contributes to the head start: only the part `S` of it that the signal can feel between the doors
counts. -/
noncomputable def plane (pos neg : Measure X) (S : Set X) : ℝ := neg.real S - pos.real S

variable {pos neg : Measure X} [IsFiniteMeasure pos] [IsFiniteMeasure neg] {S : Set X}

omit [IsFiniteMeasure pos] in
theorem plane_le : plane pos neg S ≤ neg.real univ := by
  have := measureReal_mono (μ := neg) (subset_univ S)
  have : 0 ≤ pos.real S := measureReal_nonneg
  unfold plane; linarith

omit [IsFiniteMeasure pos] [IsFiniteMeasure neg] in
theorem plane_none (h : neg.real S = 0) : plane pos neg S ≤ 0 := by
  have : 0 ≤ pos.real S := measureReal_nonneg
  unfold plane; linarith

/-- A plane that is felt in full gives back exactly the total, however it is arranged. -/
theorem plane_full (hp : pos.real Sᶜ = 0) (hn : neg.real Sᶜ = 0) (hS : MeasurableSet S) {M : ℝ}
    (total : pos.real univ - neg.real univ = M) : plane pos neg S = -M := by
  have h1 := measureReal_add_measureReal_compl (μ := pos) hS
  have h2 := measureReal_add_measureReal_compl (μ := neg) hS
  unfold plane; linarith

/-- **The price for a moving device.**  `c v` is what plane `v` contributes.  Planes closer than `lo` feel no negative
part, planes from `mid` to `hi` are felt in full, planes beyond `top` are not felt, and the negative part on any
plane is at most `E`. -/
theorem price_moving {c : ℝ → ℝ} {lo mid hi top E M : ℝ} (h0 : 0 < lo) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (h3 : hi ≤ top) (i0 : IntervalIntegrable (fun v => c v / v) volume 0 lo)
    (i1 : IntervalIntegrable (fun v => c v / v) volume lo mid)
    (i2 : IntervalIntegrable (fun v => c v / v) volume mid hi)
    (i3 : IntervalIntegrable (fun v => c v / v) volume hi top)
    (near : ∀ v ∈ Icc 0 lo, c v ≤ 0) (part : ∀ v ∈ Icc lo mid, c v ≤ E)
    (full : ∀ v ∈ Icc mid hi, c v ≤ -M) (early : ∀ v ∈ Icc hi top, c v ≤ E) :
    2 * ∫ v in (0 : ℝ)..top, c v / v ≤
      2 * E * (Real.log (mid / lo) + Real.log (top / hi)) - 2 * M * Real.log (hi / mid) := by
  have piece : ∀ {p q K : ℝ}, 0 < p → p ≤ q → IntervalIntegrable (fun v => c v / v) volume p q →
      (∀ v ∈ Icc p q, c v ≤ K) → ∫ v in p..q, c v / v ≤ K * Real.log (q / p) := by
    intro p q K hp hpq hi hK
    have iK : IntervalIntegrable (fun v : ℝ => K * v⁻¹) volume p q :=
      (intervalIntegral.intervalIntegrable_inv (fun v hv => by
        rw [uIcc_of_le hpq] at hv; exact (hp.trans_le hv.1).ne') continuousOn_id).const_mul K
    have := intervalIntegral.integral_mono_on hpq hi iK fun v hv => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hK v hv) (inv_nonneg.mpr (hp.le.trans hv.1))
    rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos hp (hp.trans_le hpq)] at this
  have e0 : ∫ v in (0 : ℝ)..lo, c v / v ≤ 0 := by
    have := intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ)) h0.le i0
      (continuous_const.intervalIntegrable _ _) fun v hv => div_nonpos_of_nonpos_of_nonneg (near v hv) hv.1
    simpa using this
  have e1 := piece h0 h1 i1 part
  have e2 := piece (h0.trans_le h1) h2 i2 full
  have e3 := piece (h0.trans_le (h1.trans h2)) h3 i3 early
  rw [← intervalIntegral.integral_add_adjacent_intervals (i0.trans (i1.trans i2)) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i0 (i1.trans i2),
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  linarith

omit [IsFiniteMeasure pos] in
/-- **No negative total along any ray, no head start.**  For a compact device and
distant doors only the light front itself counts (put in by hand, not proved here): add up
`T_kk` along each of its rays and weight the result by a kernel that is not negative.  If no
ray's total is negative, the signal is not early. -/
theorem no_head_start_weak {k : X → ℝ} (hk : 0 ≤ᵐ[pos] k) : HeadStart.weighted k pos 0 ≤ 0 := by
  have := integral_nonneg_of_ae hk
  simp only [HeadStart.weighted, integral_zero_measure]
  linarith

/-- Energy `e` and momentum `p` along the path count as `e - p`: energy moving along with the signal at light speed counts
as nothing, and energy moving against it counts at most double. -/
theorem counts_between {e p : ℝ} (h : |p| ≤ e) : 0 ≤ e - p ∧ e - p ≤ 2 * e := by
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

end Warp.Moving
