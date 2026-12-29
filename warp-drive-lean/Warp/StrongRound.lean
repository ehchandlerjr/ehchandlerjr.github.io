import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Round devices, any strength of gravity: ordinary matter gives no head start

The metric is `-h dt² + dl² / h + r(l)² dΩ²`: any round, unchanging spacetime.  `r` is circumference over `2π`, `l` a radial label with
`l = 0` at the centre, and light moving along the radius takes `dt = dl / h`.  Put `u = h / r²`.  Einstein's equation gives

* `r'' = -4π r (ρ + p_radial) / h`, so `r'` never rises when null energy along the radius is not negative;
* `(r⁴ u')' + 2 = 16π r² (ρ + p_sideways)`, so `r⁴ u' + 2 l` never falls when null energy sideways is not negative.
-/

open Set Filter Topology

namespace Warp.StrongRound

/-- Falling to zero far away means not negative. -/
theorem nonneg_of_falls {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ s, a ≤ s → HasDerivAt f (f' s) s)
    (h : ∀ s, a < s → f' s ≤ 0) (lim : Tendsto f atTop (𝓝 0)) : 0 ≤ f a := by
  have anti : AntitoneOn f (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; rw [(hf s hs.le).deriv]; exact h s hs)
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop a] with s hs
  exact anti self_mem_Ici hs hs

/-- Rising from zero at the centre means not negative. -/
theorem nonneg_of_rises {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : ∀ s, 0 < s → HasDerivAt f (f' s) s)
    (h : ∀ s, 0 < s → s < a → 0 ≤ f' s) (lim : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 ≤ f a := by
  have mono : MonotoneOn f (Ioc 0 a) := monotoneOn_of_deriv_nonneg (convex_Ioc 0 a)
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ioc] at hs; rw [(hf s hs.1).deriv]; exact h s hs.1 hs.2)
  refine le_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  exact mono hs (right_mem_Ioc.mpr ha) hs.2

variable {r g u v v' t : ℝ → ℝ} {k : ℝ}

/-- **Light sees a space nowhere smaller than flat space.**  Light travel times come from the distances `dt² = dl² / h² + (1 / u) dΩ²`.  For
a round, unchanging device with a smooth centre and no horizon, whose null energy is nowhere negative in any direction, there is a radius
`R ≥ r` with `dR ≤ dl / h` and `R² ≤ 1 / u`.  So `dt² ≥ dR² + R² dΩ²`: flat space, with the doors at least as far out.

`g = r'` and `v = r⁴ u'`. -/
theorem optical
    (dr : ∀ s, 0 < s → HasDerivAt r (g s) s) (r0 : Tendsto r (𝓝[>] 0) (𝓝 0))
    (radial : ∀ a b, 0 < a → a ≤ b → g b ≤ g a) (far : ∀ s, 0 < s → 1 ≤ g s) (smooth : ∀ s, 0 < s → g s ≤ k)
    (du : ∀ s, 0 < s → HasDerivAt u (v s / r s ^ 4) s) (dv : ∀ s, 0 < s → HasDerivAt v (v' s) s)
    (v0 : Tendsto v (𝓝[>] 0) (𝓝 0)) (sideways : ∀ s, 0 < s → -2 ≤ v' s)
    (no_horizon : ∀ s, 0 < s → 0 < u s) (u_far : Tendsto u atTop (𝓝 0)) :
    ∃ R R' : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧ ∀ s, 0 < s →
      HasDerivAt R (R' s) s ∧ 0 ≤ R' s ∧ R' s ≤ 1 / (r s ^ 2 * u s) ∧ r s ≤ R s ∧ R s ^ 2 ≤ 1 / u s := by
  have id0 : ∀ c : ℝ, Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝 0) := fun c => by
    have : Tendsto (fun s : ℝ => c * s) (𝓝 0) (𝓝 (c * 0)) := (continuous_const_mul c).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have dlin : ∀ c s : ℝ, HasDerivAt (fun s : ℝ => c * s) c s := fun c s => by
    simpa using (hasDerivAt_id s).const_mul c
  -- `s g(s) ≤ r(s) ≤ k s`
  have lo : ∀ a, 0 < a → a * g a ≤ r a := fun a ha => by
    have := nonneg_of_rises (f := fun s => r s - g a * s) ha (fun s hs => (dr s hs).fun_sub (dlin _ s))
      (fun s h1 h2 => sub_nonneg.mpr (radial s a h1 h2.le)) (by simpa using r0.sub (id0 (g a)))
    linarith
  have hi : ∀ a, 0 < a → r a ≤ k * a := fun a ha => by
    have := nonneg_of_rises (f := fun s => k * s - r s) ha (fun s hs => (dlin _ s).fun_sub (dr s hs))
      (fun s h1 _ => sub_nonneg.mpr (smooth s h1)) (by simpa using (id0 k).sub r0)
    linarith
  have le_r : ∀ a, 0 < a → a ≤ r a := fun a ha => by nlinarith [lo a ha, far a ha]
  have rp : ∀ a, 0 < a → 0 < r a := fun a ha => ha.trans_le (le_r a ha)
  have r_far : Tendsto r atTop atTop := tendsto_atTop_mono' _
    (by filter_upwards [eventually_gt_atTop 0] with s hs using le_r s hs) tendsto_id
  -- sideways null energy: `-2 s ≤ r⁴ u'`
  have hv : ∀ a, 0 < a → -(2 * a) ≤ v a := fun a ha => by
    have := nonneg_of_rises (f := fun s => v s + 2 * s) ha (fun s hs => (dv s hs).fun_add (dlin 2 s))
      (fun s h1 _ => by linarith [sideways s h1]) (by simpa using v0.add (id0 2))
    linarith
  -- the comparison `U`, with `U' = -2 s / r⁴` and `U → 0`
  set q : ℝ → ℝ := fun s => 2 * s / r s ^ 4 with hq
  have cq : ContinuousOn q (Ioi 0) := fun s hs =>
    (((continuous_const.mul continuous_id).continuousAt.div ((dr s hs).continuousAt.pow 4)
      (pow_pos (rp s hs) 4).ne')).continuousWithinAt
  have qp : ∀ s, 0 < s → 0 ≤ q s := fun s hs => by have := rp s hs; simp only [hq]; positivity
  set V : ℝ → ℝ := fun a => ∫ s in (1 : ℝ)..a, q s with hV
  have dV : ∀ a, 0 < a → HasDerivAt V (q a) a := fun a ha =>
    intervalIntegral.integral_hasDerivAt_right
      ((cq.mono fun x (hx : x ∈ uIcc 1 a) => (lt_min one_pos ha).trans_le hx.1).intervalIntegrable)
      (cq.stronglyMeasurableAtFilter isOpen_Ioi a ha) (cq.continuousAt (Ioi_mem_nhds ha))
  have dinv : ∀ a, 0 < a → HasDerivAt (fun s => (r s ^ 2)⁻¹) (-(2 * g a / r a ^ 3)) a := fun a ha => by
    have h0 := (rp a ha).ne'
    refine (((dr a ha).fun_pow 2).fun_inv (pow_ne_zero 2 h0)).congr_deriv ?_
    push_cast; field_simp
  have qle : ∀ s, 0 < s → q s ≤ 2 * g s / r s ^ 3 := fun s hs => by
    have h0 := rp s hs
    rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ≤ g s * r s := (le_r s hs).trans (le_mul_of_one_le_left h0.le (far s hs))
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * r s ^ 3)
    nlinarith
  have Vmono : Monotone fun a => V (max 1 a) := fun a b hab => by
    have : MonotoneOn V (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s hs => (dV s (one_pos.trans_le hs)).continuousAt.continuousWithinAt)
      (fun s hs => (dV s (one_pos.trans_le (mem_Ici.mp (interior_subset hs)))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs := one_pos.trans_le (mem_Ici.mp (interior_subset hs))
        rw [(dV s hs).deriv]; exact qp s hs)
    exact this (mem_Ici.mpr (le_max_left 1 a)) (mem_Ici.mpr (le_max_left 1 b)) (max_le_max le_rfl hab)
  have Vbdd : ∀ a, 1 ≤ a → V a ≤ (r 1 ^ 2)⁻¹ := fun a ha => by
    have : AntitoneOn (fun s => V s + (r s ^ 2)⁻¹) (Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun s hs => ((dV s (one_pos.trans_le hs)).fun_add (dinv s (one_pos.trans_le hs))).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hs := one_pos.trans_le (mem_Ici.mp (interior_subset hs))
        exact ((dV s hs).fun_add (dinv s hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs := one_pos.trans_le (mem_Ici.mp (interior_subset hs))
        rw [((dV s hs).fun_add (dinv s hs)).deriv]; linarith [qle s hs])
    have := this self_mem_Ici ha ha
    have h1 : V 1 = 0 := by simp [hV]
    have := inv_nonneg.mpr (sq_nonneg (r a))
    simp only [h1] at *; linarith
  obtain ⟨C, hC⟩ : ∃ C, Tendsto V atTop (𝓝 C) := by
    have := tendsto_atTop_ciSup Vmono ⟨(r 1 ^ 2)⁻¹, by rintro _ ⟨a, rfl⟩; exact Vbdd _ (le_max_left _ _)⟩
    exact ⟨_, this.congr' (by filter_upwards [eventually_ge_atTop 1] with a ha; rw [max_eq_right ha])⟩
  set U : ℝ → ℝ := fun a => C - V a with hU
  have dU : ∀ a, 0 < a → HasDerivAt U (-q a) a := fun a ha => (dV a ha).const_sub C
  have Ufar : Tendsto U atTop (𝓝 0) := by simpa using hC.const_sub C
  have sqfar : Tendsto (fun s => (r s ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp r_far).inv_tendsto_atTop
  -- `u ≤ U ≤ 1 / r²` and `a² / r⁴ ≤ U`
  have uU : ∀ a, 0 < a → u a ≤ U a := fun a ha => by
    have := nonneg_of_falls (f := fun s => U s - u s) (a := a)
      (fun s hs => (dU s (ha.trans_le hs)).fun_sub (du s (ha.trans_le hs)))
      (fun s hs => by
        have hs := ha.trans hs
        have : -(2 * s) / r s ^ 4 ≤ v s / r s ^ 4 := div_le_div_of_nonneg_right (hv s hs) (by positivity)
        rw [neg_div] at this; simp only [hq]; linarith) (by simpa using Ufar.sub u_far)
    linarith
  have Ur : ∀ a, 0 < a → U a ≤ (r a ^ 2)⁻¹ := fun a ha => by
    have := nonneg_of_falls (f := fun s => (r s ^ 2)⁻¹ - U s) (a := a)
      (fun s hs => (dinv s (ha.trans_le hs)).fun_sub (dU s (ha.trans_le hs)))
      (fun s hs => by linarith [qle s (ha.trans hs)]) (by simpa using sqfar.sub Ufar)
    linarith
  have Ulo : ∀ a, 0 < a → a ^ 2 / r a ^ 4 ≤ U a := fun a ha => by
    set c := a / r a with hc
    have hcp : 0 < c := div_pos ha (rp a ha)
    have cr : ∀ s, a ≤ s → c * r s ≤ s := fun s hs => by
      -- `r - s / c` falls beyond `a`
      have anti : AntitoneOn (fun s => c * r s - 1 * s) (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
        (fun s hs => (((dr s (ha.trans_le hs)).const_mul c).fun_sub (dlin 1 s)).continuousAt.continuousWithinAt)
        (fun s hs => (((dr s (ha.trans_le (interior_subset hs))).const_mul c).fun_sub
          (dlin 1 s)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs := interior_subset hs
          rw [(((dr s (ha.trans_le hs)).const_mul c).fun_sub (dlin 1 s)).deriv]
          have h1 : c * g s ≤ c * g a := mul_le_mul_of_nonneg_left (radial a s ha hs) hcp.le
          have h2 : c * g a ≤ 1 := by
            rw [hc, div_mul_eq_mul_div, div_le_one (rp a ha)]; exact lo a ha
          linarith)
      have := anti self_mem_Ici hs hs
      have e : c * r a = a := by rw [hc]; field_simp [(rp a ha).ne']
      simp only [e] at this; linarith
    have dp : ∀ s, 0 < s → HasDerivAt (fun s : ℝ => c ^ 4 * (s ^ 2)⁻¹) (-(2 * c ^ 4 / s ^ 3)) s := fun s hs => by
      refine (((hasDerivAt_pow 2 s).fun_inv (pow_ne_zero 2 hs.ne')).const_mul (c ^ 4)).congr_deriv ?_
      push_cast; field_simp
    have := nonneg_of_falls (f := fun s => U s - c ^ 4 * (s ^ 2)⁻¹) (a := a)
      (fun s hs => (dU s (ha.trans_le hs)).fun_sub (dp s (ha.trans_le hs)))
      (fun s hs => by
        have h0 := ha.trans hs
        have h1 := pow_le_pow_left₀ (mul_nonneg hcp.le (rp s h0).le) (cr s hs.le) 4
        have : 2 * c ^ 4 / s ^ 3 ≤ q s := by
          rw [hq, div_le_div_iff₀ (by positivity) (pow_pos (rp s h0) 4)]
          rw [mul_pow] at h1; nlinarith
        linarith)
      (by simpa using Ufar.sub (((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul (c ^ 4)))
    have e : c ^ 4 * (a ^ 2)⁻¹ = a ^ 2 / r a ^ 4 := by rw [hc]; field_simp
    rw [e] at this; linarith
  have Up : ∀ a, 0 < a → 0 < U a := fun a ha => (no_horizon a ha).trans_le (uU a ha)
  -- the optical radius `1 / √U` grows no faster than `t`
  have dR : ∀ a, 0 < a → HasDerivAt (fun s => (√(U s))⁻¹) (q a / (2 * √(U a)) / U a) a := fun a ha => by
    have h0 := Up a ha
    refine (((dU a ha).sqrt h0.ne').fun_inv (Real.sqrt_pos.mpr h0).ne').congr_deriv ?_
    rw [Real.sq_sqrt h0.le]; ring
  have Rle : ∀ a, 0 < a → (√(U a))⁻¹ ≤ k ^ 2 * a := fun a ha => by
    have h1 : a / r a ^ 2 ≤ √(U a) := Real.le_sqrt_of_sq_le (by
      rw [div_pow, ← pow_mul]; exact Ulo a ha)
    have h2 := inv_anti₀ (div_pos ha (pow_pos (rp a ha) 2)) h1
    refine h2.trans ?_
    rw [inv_div, div_le_iff₀ ha]
    have := pow_le_pow_left₀ (rp a ha).le (hi a ha) 2
    nlinarith
  have R0 : Tendsto (fun s => (√(U s))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (id0 (k ^ 2))
      (.of_forall fun s => by positivity)
      (by filter_upwards [self_mem_nhdsWithin] with s hs using Rle s hs)
  refine ⟨fun s => (√(U s))⁻¹, fun s => q s / (2 * √(U s)) / U s, R0, fun s hs => ?_⟩
  have h0 := Up s hs
  have hr := rp s hs
  have hw := Real.sqrt_pos.mpr h0
  refine ⟨dR s hs, div_nonneg (div_nonneg (qp s hs) (by positivity)) h0.le, ?_, ?_, ?_⟩
  · have h1 : 1 / (r s ^ 2 * U s) ≤ 1 / (r s ^ 2 * u s) :=
      one_div_le_one_div_of_le (mul_pos (pow_pos hr 2) (no_horizon s hs))
        (mul_le_mul_of_nonneg_left (uU s hs) (by positivity))
    have h2 : s / r s ^ 2 ≤ √(U s) := Real.le_sqrt_of_sq_le (by
      rw [div_pow, ← pow_mul]; exact Ulo s hs)
    have h3 : q s / (2 * √(U s)) / U s = s / r s ^ 2 / √(U s) * (1 / (r s ^ 2 * U s)) := by
      simp only [hq]; field_simp
    have h4 : s / r s ^ 2 / √(U s) ≤ 1 := (div_le_one hw).mpr h2
    have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1 / (r s ^ 2 * U s))
    exact (le_of_eq h3).trans (by linarith)
  · have h1 : √(U s) ≤ (r s)⁻¹ := Real.sqrt_le_iff.mpr
      ⟨(inv_pos.mpr hr).le, by rw [inv_pow]; exact Ur s hs⟩
    have := inv_anti₀ hw h1
    rwa [inv_inv] at this
  · rw [inv_pow, Real.sq_sqrt h0.le, one_div]
    exact inv_anti₀ (no_horizon s hs) (uU s hs)

/-- **No head start through the centre, at any strength of gravity.**  Light from the centre reaches circumference radius `r` no sooner
than time `r`.  `t` is its travel time. -/
theorem no_head_start
    (dr : ∀ s, 0 < s → HasDerivAt r (g s) s) (r0 : Tendsto r (𝓝[>] 0) (𝓝 0))
    (radial : ∀ a b, 0 < a → a ≤ b → g b ≤ g a) (far : ∀ s, 0 < s → 1 ≤ g s) (smooth : ∀ s, 0 < s → g s ≤ k)
    (du : ∀ s, 0 < s → HasDerivAt u (v s / r s ^ 4) s) (dv : ∀ s, 0 < s → HasDerivAt v (v' s) s)
    (v0 : Tendsto v (𝓝[>] 0) (𝓝 0)) (sideways : ∀ s, 0 < s → -2 ≤ v' s)
    (no_horizon : ∀ s, 0 < s → 0 < u s) (u_far : Tendsto u atTop (𝓝 0))
    (dt : ∀ s, 0 < s → HasDerivAt t (1 / (r s ^ 2 * u s)) s) (t0 : Tendsto t (𝓝[>] 0) (𝓝 0))
    {L : ℝ} (hL : 0 < L) : r L ≤ t L := by
  obtain ⟨R, R', R0, h⟩ := optical dr r0 radial far smooth du dv v0 sideways no_horizon u_far
  have := nonneg_of_rises (f := fun s => t s - R s) hL (fun s hs => (dt s hs).fun_sub (h s hs).1)
    (fun s hs _ => sub_nonneg.mpr (h s hs).2.2.1) (by simpa using t0.sub R0)
  linarith [(h L hL).2.2.2.1]

/-- The hypotheses can all hold: flat space, where light takes exactly `r`. -/
example {L : ℝ} (hL : 0 < L) : L ≤ L := by
  have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine no_head_start (r := fun s => s) (g := fun _ => 1) (u := fun s => (s ^ 2)⁻¹) (v := fun s => -2 * s)
    (v' := fun _ => -2) (t := fun s => s) (k := 1) (fun s _ => hasDerivAt_id s) id0 (fun _ _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun s hs => ?_)
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul (-2)) (by simpa using id0.const_mul (-2))
    (fun _ _ => le_rfl) (fun s hs => by positivity) (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    (fun s hs => (hasDerivAt_id s).congr_deriv ?_) id0 hL
  · refine ((hasDerivAt_pow 2 s).fun_inv (pow_ne_zero 2 hs.ne')).congr_deriv ?_
    push_cast; field_simp
  · have := hs.ne'; field_simp

end Warp.StrongRound
