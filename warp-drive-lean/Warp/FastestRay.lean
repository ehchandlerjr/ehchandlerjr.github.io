import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed

/-!
# What a fastest light ray demands

Follow one light ray with parameter `s`.  Rays starting next to it from a common front spread apart or
come together at a rate `θ s`.  The ray can be the fastest route only while `θ` stays finite: once
neighbouring rays cross, a quicker route exists.  The converse fails: a distant route may win first.

`r s` is the focusing strength of the geometry along the ray (the Ricci curvature in the direction of
the ray).  No law of gravity is assumed: `r` is geometry.  A law enters only when a limit on energy is
turned into a limit on `r`.
-/

open MeasureTheory Set Filter Topology

namespace Warp.Ray

variable {n κ : ℝ} {θ r g : ℝ → ℝ}

/-! ## 1. Where the rule for `θ` comes from -/

/-- **The focusing rule.**  `B` says how neighbouring rays separate in each pair of sideways
directions, and `B' = -B² - R` is the equation for neighbouring straight rays.  If the front has no
twist (`B` symmetric), the total spreading rate obeys `θ' ≤ -θ²/n - r`, `n` the number of sideways
directions. -/
theorem focusing_rule {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℝ → Matrix ι ι ℝ}
    {R : Matrix ι ι ℝ} {s : ℝ}
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (-(B s * B s) i j - R i j) s)
    (sym : (B s).IsSymm) (hι : 0 < Fintype.card ι) :
    ∃ θ', HasDerivAt (fun t => (B t).trace) θ' s ∧
      θ' ≤ -((B s).trace ^ 2 / Fintype.card ι) - R.trace := by
  refine ⟨∑ i, (-(B s * B s) i i - R i i), ?_, ?_⟩
  · simpa [Matrix.trace] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hB i i
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h1 : (B s).trace ^ 2 ≤ Fintype.card ι * ∑ i, B s i i ^ 2 := by
    simpa [Matrix.trace] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => B s i i)
  have h2 : ∑ i, B s i i ^ 2 ≤ ∑ i, (B s * B s) i i := Finset.sum_le_sum fun i _ => by
    rw [Matrix.mul_apply]
    have : ∀ j, B s i j * B s j i = B s i j ^ 2 := fun j => by rw [sym.apply i j, sq]
    simp only [this]
    exact Finset.single_le_sum (f := fun j => B s i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h3 : (B s).trace ^ 2 / Fintype.card ι ≤ ∑ i, (B s * B s) i i := by
    rw [div_le_iff₀ hc]; nlinarith
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Matrix.trace, Matrix.diag] at *
  linarith

/-- A front along the ray on the set `I`: `θ` exists there and obeys the focusing rule. -/
structure Front (n : ℝ) (r θ : ℝ → ℝ) (I : Set ℝ) : Prop where
  dim : 0 < n
  smooth : ContDiff ℝ 1 θ
  rule : ∀ s ∈ I, deriv θ s ≤ -(θ s ^ 2 / n) - r s

/-! ## 2. A shortcut from door to door -/

/-- What a stretch focuses is at most what the front loses. -/
theorem inside_total {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (h : Front n r θ (Icc 0 L)) :
    ∫ s in (0 : ℝ)..L, r s ≤ θ 0 - θ L := by
  have cd := h.smooth.continuous_deriv le_rfl
  have ftc : ∫ s in (0 : ℝ)..L, deriv θ s = θ L - θ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun s _ => h.smooth.differentiable one_ne_zero s)
      (cd.intervalIntegrable _ _)
  have : ∫ s in (0 : ℝ)..L, r s ≤ ∫ s in (0 : ℝ)..L, -deriv θ s :=
    intervalIntegral.integral_mono_on hL (hr.intervalIntegrable _ _)
      (cd.neg.intervalIntegrable _ _) fun s hs => by
        have := h.rule s hs
        have : 0 ≤ θ s ^ 2 / n := div_nonneg (sq_nonneg _) h.dim.le
        linarith
  rw [intervalIntegral.integral_neg, ftc] at this
  linarith

/-- **Beating the neighbours between two doors needs a negative stretch.**  If the front leaves flat or closing
and arrives opening, the total of `r` over that stretch is negative, by at least the opening rate. -/
theorem door_to_door {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (h : Front n r θ (Icc 0 L))
    (start : θ 0 ≤ 0) : ∫ s in (0 : ℝ)..L, r s ≤ -θ L := by
  linarith [inside_total hL hr h]

/-! ## 3. A ray that is fastest for ever -/

/-- Test weights: smooth and zero outside a bounded stretch. -/
def Test (g : ℝ → ℝ) : Prop := ContDiff ℝ 1 g ∧ HasCompactSupport g

theorem Test.sq_int (hg : Test g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable fun s => f s * g s ^ 2 :=
  (hf.mul (hg.1.continuous.pow 2)).integrable_of_hasCompactSupport
    (hg.2.mono fun x hx h => hx (by simp [h]))

theorem Test.dsq_int (hg : Test g) : Integrable fun s => deriv g s ^ 2 :=
  ((hg.1.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
    (hg.2.deriv.mono fun x hx h => hx (by simp [h]))

/-- Moving a derivative from `w` to the weight. -/
theorem by_parts {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hg : Test g) :
    ∫ s, deriv w s * g s ^ 2 = -∫ s, 2 * w s * g s * deriv g s := by
  have cg := hg.1.continuous
  have cg1 := hg.1.continuous_deriv le_rfl
  have i2 : Integrable fun s => 2 * w s * g s * deriv g s :=
    (((continuous_const.mul hw.continuous).mul cg).mul cg1).integrable_of_hasCompactSupport
      hg.2.deriv.mul_left
  have i1 := hg.sq_int (hw.continuous_deriv le_rfl)
  have i0 := hg.sq_int hw.continuous
  have i12 : Integrable fun s => deriv w s * g s ^ 2 + 2 * w s * g s * deriv g s := i1.add i2
  have hd : ∀ s, HasDerivAt (fun s => w s * g s ^ 2)
      (deriv w s * g s ^ 2 + 2 * w s * g s * deriv g s) s := fun s => by
    have h1 : HasDerivAt w (deriv w s) s := (hw.differentiable one_ne_zero s).hasDerivAt
    have h2 : HasDerivAt g (deriv g s) s := (hg.1.differentiable one_ne_zero s).hasDerivAt
    have h3 := h1.fun_mul (h2.fun_pow 2)
    refine h3.congr_deriv ?_
    norm_num; ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd i12 i0
  rw [integral_add i1 i2] at h
  linarith

/-- **What a front costs, for every weight.**  Where a front exists along the whole ray, `r` cannot be
too positive.  The spare term `(θ g - n g')²` is kept. -/
theorem front_balance (hr : Continuous r) (h : Front n r θ univ) (hg : Test g) :
    (∫ s, r s * g s ^ 2) + ∫ s, (θ s * g s - n * deriv g s) ^ 2 / n ≤ n * ∫ s, deriv g s ^ 2 := by
  have hn := h.dim
  have cg := hg.1.continuous
  have cg1 := hg.1.continuous_deriv le_rfl
  have cθ := h.smooth.continuous
  have i1 := hg.sq_int hr
  have i2 := hg.dsq_int
  have i3 : Integrable fun s => 2 * θ s * g s * deriv g s :=
    (((continuous_const.mul cθ).mul cg).mul cg1).integrable_of_hasCompactSupport
      hg.2.deriv.mul_left
  have i4 := hg.sq_int (f := fun s => θ s ^ 2 / n) ((cθ.pow 2).div_const n)
  have i5 := hg.sq_int (h.smooth.continuous_deriv le_rfl)
  have e : ∫ s, (θ s * g s - n * deriv g s) ^ 2 / n
      = (∫ s, θ s ^ 2 / n * g s ^ 2) - (∫ s, 2 * θ s * g s * deriv g s) + n * ∫ s, deriv g s ^ 2 := by
    have i43 : Integrable fun s => θ s ^ 2 / n * g s ^ 2 - 2 * θ s * g s * deriv g s := i4.sub i3
    rw [← integral_const_mul, ← integral_sub i4 i3, ← integral_add i43 (i2.const_mul n)]
    exact integral_congr_ae (.of_forall fun s => by field_simp; ring)
  have m : (∫ s, r s * g s ^ 2) + (∫ s, θ s ^ 2 / n * g s ^ 2) + ∫ s, deriv θ s * g s ^ 2 ≤ 0 := by
    have i14 : Integrable fun s => r s * g s ^ 2 + θ s ^ 2 / n * g s ^ 2 := i1.add i4
    rw [← integral_add i1 i4, ← integral_add i14 i5]
    refine integral_nonpos fun s => ?_
    have := h.rule s (mem_univ s)
    have hs := sq_nonneg (g s)
    simp only [Pi.zero_apply]
    nlinarith
  rw [by_parts h.smooth hg] at m
  rw [e]; linarith

/-! Wide weights: equal to `1` on `[-L, L]`, with `∫ g'²` shrinking like `1 / L`. -/

noncomputable def cut : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def wide (L s : ℝ) : ℝ := cut (L⁻¹ * s)

noncomputable def slope : ℝ := ∫ s, deriv cut s ^ 2

theorem cut_test : Test cut := ⟨cut.contDiff, cut.hasCompactSupport⟩

theorem wide_test {L : ℝ} (hL : 0 < L) : Test (wide L) :=
  ⟨cut.contDiff.comp (contDiff_const.mul contDiff_id),
    cut.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne'))⟩

theorem wide_one {L s : ℝ} (hL : 0 < L) (hs : |s| ≤ L) : wide L s = 1 :=
  cut.one_of_mem_closedBall (by
    simp only [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hL, cut]
    rw [inv_mul_le_iff₀ hL]; linarith)

theorem wide_slope {L : ℝ} (hL : 0 < L) : ∫ s, deriv (wide L) s ^ 2 = L⁻¹ * slope := by
  have hd : ∀ s, deriv (wide L) s = L⁻¹ * deriv cut (L⁻¹ * s) := fun s => by
    have h1 := ((cut.contDiff (n := 1)).differentiable one_ne_zero (L⁻¹ * s)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => L⁻¹ * s) L⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul L⁻¹
    rw [mul_comm]; exact (h1.comp s h2).deriv
  simp only [hd, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => deriv cut s ^ 2)]
  rw [inv_inv, abs_of_pos hL, smul_eq_mul, slope]; field_simp

theorem slope_tendsto (c : ℝ) :
    Tendsto (fun L : ℝ => c * ∫ s, deriv (wide L) s ^ 2) atTop (𝓝 0) := by
  have : Tendsto (fun L : ℝ => c * (L⁻¹ * slope)) atTop (𝓝 (c * (0 * slope))) :=
    (tendsto_inv_atTop_zero.mul_const _).const_mul _
  rw [zero_mul, mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [wide_slope hL]

theorem total_tendsto (hr : Continuous r) (ir : Integrable r) :
    Tendsto (fun L : ℝ => ∫ s, r s * wide L s ^ 2) atTop (𝓝 (∫ s, r s)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |r s|) ?_ ?_ ir.abs ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact ((wide_test hL).sq_int hr).aestronglyMeasurable
  · refine .of_forall fun L => .of_forall fun s => ?_
    have h0 : 0 ≤ wide L s := cut.nonneg
    have h1 : wide L s ≤ 1 := cut.le_one
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (wide L s))]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)
  · refine .of_forall fun s => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 |s|)] with L hL
    rw [wide_one (by linarith [le_max_left 1 |s|]) ((le_max_right _ _).trans hL)]; simp

/-- **A ray that is fastest for ever has total `r` at most zero.** -/
theorem forever_total (hr : Continuous r) (ir : Integrable r) (h : Front n r θ univ) :
    ∫ s, r s ≤ 0 := by
  refine le_of_tendsto_of_tendsto (total_tendsto hr ir) (slope_tendsto n) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have := front_balance hr h (wide_test hL)
  have : 0 ≤ ∫ s, (θ s * wide L s - n * deriv (wide L) s) ^ 2 / n :=
    integral_nonneg fun s => div_nonneg (sq_nonneg _) h.dim.le
  linarith

/-- **And if the total is not negative, there is no net focusing anywhere along it.** -/
theorem forever_rigid (hr : Continuous r) (ir : Integrable r) (h : Front n r θ univ)
    (h0 : 0 ≤ ∫ s, r s) : θ = 0 ∧ r = 0 := by
  have hn := h.dim
  have cθ := h.smooth.continuous
  have hθ : ∀ M > 0, ∫ s in Icc (-M) M, θ s ^ 2 / n ≤ 0 := by
    intro M hM
    have lim : Tendsto (fun L : ℝ => n * (∫ s, deriv (wide L) s ^ 2) - ∫ s, r s * wide L s ^ 2)
        atTop (𝓝 (0 - ∫ s, r s)) := (slope_tendsto n).sub (total_tendsto hr ir)
    refine (ge_of_tendsto lim ?_).trans (by linarith)
    filter_upwards [eventually_gt_atTop M] with L hL
    have hL0 := hM.trans hL
    have b := front_balance hr h (wide_test hL0)
    have ht := wide_test hL0
    have cf : Continuous fun s => (θ s * wide L s - n * deriv (wide L) s) ^ 2 / n :=
      (((cθ.mul ht.1.continuous).sub
        (continuous_const.mul (ht.1.continuous_deriv le_rfl))).pow 2).div_const n
    have sf : HasCompactSupport fun s => (θ s * wide L s - n * deriv (wide L) s) ^ 2 / n :=
      (ht.2.mul_left.sub ht.2.deriv.mul_left).mono fun x hx h => hx (by
        have h' : θ x * wide L x - n * deriv (wide L) x = 0 := h
        simp [h'])
    have le := setIntegral_le_integral (s := Icc (-M) M)
      (cf.integrable_of_hasCompactSupport sf (μ := volume))
      (.of_forall fun s => div_nonneg (sq_nonneg _) hn.le)
    have eq : ∫ s in Icc (-M) M, (θ s * wide L s - n * deriv (wide L) s) ^ 2 / n
        = ∫ s in Icc (-M) M, θ s ^ 2 / n := setIntegral_congr_fun measurableSet_Icc fun s hs => by
      have h1 : wide L =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioo_mem_nhds (show -L < s by linarith [hs.1]) (show s < L by linarith [hs.2])]
          with t ht
        exact wide_one hL0 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
      simp [h1.eq_of_nhds, h1.deriv_eq]
    rw [eq] at le
    linarith
  have hz : θ = 0 := by
    funext x
    by_contra hx
    have hx' : θ x ≠ 0 := hx
    set M := |x| + 1
    have hM : 0 < M := by positivity
    have cq : Continuous fun s => θ s ^ 2 / n := (cθ.pow 2).div_const n
    have := (continuousOn_univ.mpr cq).mono (subset_univ (Icc (-M) M))
    have pos : 0 < ∫ s in (-M)..M, θ s ^ 2 / n :=
      intervalIntegral.integral_pos (by linarith) this
        (fun s _ => div_nonneg (sq_nonneg _) hn.le)
        ⟨x, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩, by positivity⟩
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at pos
    exact absurd (hθ M hM) (not_le.mpr pos)
  refine ⟨hz, ?_⟩
  have hneg : ∀ s, 0 ≤ -r s := fun s => by
    have := h.rule s (mem_univ s)
    have hd : deriv θ s = 0 := by rw [hz]; exact deriv_const s 0
    rw [hd, hz] at this; simp at this; linarith
  have hI : ∫ s, -r s = 0 := le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg hneg)
  have := (hr.neg.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hneg ir.neg).mp hI)
  funext s; have := congrFun this s; simpa using this

/-! ## 4. Any limit at all -/

/-- A limit on how negative `r` can be, with strength `κ`.  Large `κ` means a weak limit. -/
def Limited (κ : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ g, Test g → -κ * ∫ s, deriv g s ^ 2 ≤ ∫ s, r s * g s ^ 2

/-- Any such limit, however weak, makes the total along the whole ray nonnegative. -/
theorem Limited.total_nonneg (hr : Continuous r) (ir : Integrable r) (h : Limited κ r) :
    0 ≤ ∫ s, r s := by
  refine le_of_tendsto_of_tendsto (slope_tendsto (-κ)) (total_tendsto hr ir) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact h _ (wide_test hL)

/-- **However weak the limit, a ray that is fastest for ever has `r = 0` throughout.** -/
theorem Limited.no_forever_fastest (hr : Continuous r) (ir : Integrable r) (h : Limited κ r)
    (front : Front n r θ univ) : r = 0 :=
  (forever_rigid hr ir front (h.total_nonneg hr ir)).2

/-- **The bill.**  An opening front between two doors under such a limit needs positive `r` outside the
stretch, wherever a weight that is `1` on the stretch reaches: at least the opening rate less
`κ ∫ g'²`. -/
theorem Limited.payback {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (h : Limited κ r)
    (front : Front n r θ (Icc 0 L)) (start : θ 0 ≤ 0) (hg : Test g) (one : ∀ s ∈ Icc 0 L, g s = 1) :
    θ L - κ * ∫ s, deriv g s ^ 2 ≤ ∫ s in (Icc 0 L)ᶜ, r s * g s ^ 2 := by
  have h1 := h g hg
  have h2 := door_to_door hL hr front start
  rw [← integral_add_compl measurableSet_Icc (hg.sq_int hr)] at h1
  have h3 : ∫ s in Icc 0 L, r s * g s ^ 2 = ∫ s in (0 : ℝ)..L, r s := by
    rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => by simp [one s hs]
  rw [h3] at h1
  linarith

/-- **Over the whole ray the bill is paid in full**, whatever the strength of the limit. -/
theorem Limited.full_payback {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (ir : Integrable r)
    (h : Limited κ r) (front : Front n r θ (Icc 0 L)) (start : θ 0 ≤ 0) :
    θ L ≤ ∫ s in (Icc 0 L)ᶜ, r s := by
  have h1 := h.total_nonneg hr ir
  have h2 := door_to_door hL hr front start
  rw [← integral_add_compl measurableSet_Icc ir, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL] at h1
  linarith

/-- **So with nothing positive outside the doors, no such shortcut exists**, whatever the strength. -/
theorem Limited.flat_outside {L : ℝ} (hL : 0 ≤ L) (hr : Continuous r) (ir : Integrable r)
    (h : Limited κ r) (front : Front n r θ (Icc 0 L)) (start : θ 0 ≤ 0)
    (out : ∀ s ∉ Icc 0 L, r s ≤ 0) : θ L ≤ 0 :=
  (h.full_payback hL hr ir front start).trans
    (setIntegral_nonpos measurableSet_Icc.compl fun s hs => out s hs)

/-- **An opening front survives.**  This is necessary for a shortcut, not sufficient: no arrival times
are compared.  For every strength `κ > 0`, some profile obeys the limit, is zero
outside a bounded stretch, and still lets a front leave flat and arrive opening. -/
theorem finite_survives (hκ : 0 < κ) (hn : 0 < n) : ∃ r θ : ℝ → ℝ, Continuous r ∧
    HasCompactSupport r ∧ Limited κ r ∧ Front n r θ (Icc 0 1) ∧ θ 0 = 0 ∧ 0 < θ 1 := by
  set ε : ℝ := (4 * (1 / n + 1 / κ))⁻¹
  have hε : 0 < ε := by positivity
  have he : ε * (1 / n + 1 / κ) = 1 / 4 := by
    simp only [ε]; field_simp
  set w : ℝ → ℝ := fun s => -ε * s * cut s
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_id).mul cut.contDiff
  have cw1 := hw.continuous_deriv le_rfl
  have sw : HasCompactSupport w := cut.hasCompactSupport.mul_left
  have crr : Continuous fun s => deriv w s + w s ^ 2 / κ :=
    cw1.add ((hw.continuous.pow 2).div_const κ)
  refine ⟨fun s => deriv w s + w s ^ 2 / κ, fun s => ε / 2 * s, crr,
    sw.deriv.add (sw.mono fun x hx h => hx (by simp [h])), fun g hg => ?_,
    ⟨hn, contDiff_const.mul contDiff_id, fun s hs => ?_⟩, by simp, by simp [hε]⟩
  · have i1 := hg.sq_int cw1
    have i2 := hg.sq_int (f := fun s => w s ^ 2 / κ) ((hw.continuous.pow 2).div_const κ)
    have i3 : Integrable fun s => 2 * w s * g s * deriv g s :=
      (((continuous_const.mul hw.continuous).mul hg.1.continuous).mul
        (hg.1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hg.2.deriv.mul_left
    have split : ∫ s, (deriv w s + w s ^ 2 / κ) * g s ^ 2
        = -(∫ s, 2 * w s * g s * deriv g s) + ∫ s, w s ^ 2 / κ * g s ^ 2 := by
      rw [← by_parts hw hg, ← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun s => by simp only []; ring)
    have pos : 0 ≤ (∫ s, w s ^ 2 / κ * g s ^ 2) - (∫ s, 2 * w s * g s * deriv g s)
        + κ * ∫ s, deriv g s ^ 2 := by
      have i23 : Integrable fun s => w s ^ 2 / κ * g s ^ 2 - 2 * w s * g s * deriv g s := i2.sub i3
      rw [← integral_const_mul, ← integral_sub i2 i3, ← integral_add i23 (hg.dsq_int.const_mul κ)]
      refine integral_nonneg fun s => ?_
      have : w s ^ 2 / κ * g s ^ 2 - 2 * w s * g s * deriv g s + κ * deriv g s ^ 2
          = (w s * g s - κ * deriv g s) ^ 2 / κ := by field_simp; ring
      simp only [Pi.zero_apply]
      rw [this]; positivity
    rw [split]; linarith
  · -- on `[0, 1]` the profile is `-ε + ε² s² / κ`
    have hd : deriv (fun s => ε / 2 * s) s = ε / 2 := by
      simp
    have hc : (cut : ℝ → ℝ) s = 1 := cut.one_of_mem_closedBall (by
      simp only [mem_closedBall_zero_iff, Real.norm_eq_abs, cut]
      exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
    have hdc : deriv cut s = 0 := by
      have : IsLocalMax cut s := .of_forall fun t => by rw [hc]; exact cut.le_one
      exact this.deriv_eq_zero
    have hdw : deriv w s = -ε := by
      have h1 : HasDerivAt (fun s : ℝ => -ε * s) (-ε) s := by
        simpa using (hasDerivAt_id s).const_mul (-ε)
      have h2 := h1.mul ((cut.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
      refine Eq.trans h2.deriv ?_
      rw [hc, hdc]; ring
    simp only [hd, hdw, w, hc, mul_one]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have k1 : ε ^ 2 * (1 / n + 1 / κ) = ε / 4 := by rw [sq, mul_assoc, he]; ring
    have k2 : (ε / 2 * s) ^ 2 / n + (-ε * s) ^ 2 / κ ≤ ε ^ 2 * (1 / n + 1 / κ) := by
      have a1 : (ε / 2 * s) ^ 2 / n ≤ ε ^ 2 * (1 / n) := by
        rw [mul_one_div]
        have k : (ε / 2 * s) ^ 2 ≤ ε ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hs2), sq_nonneg (ε * s)]
        exact div_le_div_of_nonneg_right k hn.le
      have a2 : (-ε * s) ^ 2 / κ ≤ ε ^ 2 * (1 / κ) := by
        rw [mul_one_div]
        have k : (-ε * s) ^ 2 ≤ ε ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hs2)]
        exact div_le_div_of_nonneg_right k hκ.le
      linarith
    linarith

/-! ## 5. What has to fail -/

/-- **What a ray that is fastest for ever costs.**  Either `r = 0` all along it, or the total
of `r` is strictly negative and no limit of this kind holds, whatever its strength. -/
theorem what_must_fail (hr : Continuous r) (ir : Integrable r) (front : Front n r θ univ) :
    r = 0 ∨ (∫ s, r s < 0 ∧ ∀ κ, ¬ Limited κ r) := by
  by_cases h0 : r = 0
  · exact .inl h0
  · refine .inr ⟨?_, fun κ h => h0 (h.no_forever_fastest hr ir front)⟩
    by_contra hc
    exact h0 (forever_rigid hr ir front (not_lt.mp hc)).2

/-- **Any law of gravity.**  Split `r` into what matter supplies and whatever else the law supplies.  If
matter's total is nonnegative, the rest must have a negative total. -/
theorem extra_must_pay {matter extra : ℝ → ℝ} (hr : Continuous r) (ir : Integrable r)
    (im : Integrable matter) (law : ∀ s, r s = matter s + extra s) (front : Front n r θ univ)
    (hne : r ≠ 0) (hm : 0 ≤ ∫ s, matter s) : ∫ s, extra s < 0 := by
  obtain h | ⟨h, -⟩ := what_must_fail hr ir front
  · exact absurd h hne
  have e : ∫ s, extra s = (∫ s, r s) - ∫ s, matter s := by
    rw [← integral_sub ir im]
    exact integral_congr_ae (.of_forall fun s => by simp only [law s]; ring)
  linarith

/-- **Geometry alone does not forbid it.**  The profile `r = -n / (1 + s²)²` lets a front exist
along the whole ray.  With `n = 2` this is the curvature met by a light ray going straight through Ellis's
wormhole. -/
theorem forever_possible (hn : 0 < n) : ∃ r θ : ℝ → ℝ, Continuous r ∧ Integrable r ∧
    Front n r θ univ ∧ r ≠ 0 := by
  have hp : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s => by positivity
  have cr : Continuous fun s : ℝ => -(n / (1 + s ^ 2) ^ 2) :=
    (continuous_const.div (by fun_prop) fun s => pow_ne_zero 2 (hp s)).neg
  refine ⟨fun s => -(n / (1 + s ^ 2) ^ 2), fun s => n * s / (1 + s ^ 2), cr, ?_,
    ⟨hn, (contDiff_const.mul contDiff_id).div (by fun_prop) hp, fun s _ => ?_⟩, fun h => ?_⟩
  · refine (_root_.integrable_inv_one_add_sq.const_mul n).mono' cr.aestronglyMeasurable
      (.of_forall fun s => ?_)
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv]
    have : (1 : ℝ) + s ^ 2 ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    gcongr
  · have h1 : HasDerivAt (fun s : ℝ => n * s) n s := by simpa using (hasDerivAt_id s).const_mul n
    have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).fun_pow 2).const_add 1
    have hd := (h1.fun_div h2 (hp s)).deriv
    refine le_of_eq (hd.trans ?_)
    have := hp s
    field_simp; ring
  · have := congrFun h 0
    simp at this; exact hn.ne' this

end Warp.Ray
