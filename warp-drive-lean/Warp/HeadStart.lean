import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# What a head start costs

**1. Round, unchanging devices, any strength of gravity.**  Every such geometry with a regular centre, no horizon,
and spheres that grow steadily outward is
`-e^(2Φ) f dt² + dr² / f + r² dΩ²` with `f = 1 - 2 m(r) / r`.  Light moving straight through the centre has
`dt/dr = e^(-Φ) / f`.  The null curvature it meets is `2 f Φ' / r`, so in Einstein's gravity
`Φ' = 4π r (ρ + p) / f`, with energy density `ρ` and radial pressure `p`.  That equation is the only place the law of
gravity enters.

**2. Any shape, weak gravity.**  The delay is a sum over the device, weighted by a kernel.
-/

open MeasureTheory Set

namespace Warp.HeadStart

/-- Head start over light crossing the same `2 D` in flat space, both ways out from the centre.
`u = 2 m / r`. -/
noncomputable def advance (Φ u : ℝ → ℝ) (D : ℝ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..D, (1 - Real.exp (-Φ r) / (1 - u r))

variable {Φ u N : ℝ → ℝ} {D : ℝ}

/-- **The ledger, for any law of gravity.**  `N r = r Φ' r` is the null energy per unit radius, already weighted
by the area of the sphere: `4π r² (ρ + p) / f` in Einstein's gravity.  Clocks are set by `Φ D = 0`. -/
theorem ledger (hD : 0 ≤ D) (hΦ : ∀ r, HasDerivAt Φ (deriv Φ r) r) (cΦ : Continuous (deriv Φ))
    (hN : ∀ r, N r = r * deriv Φ r) (far : Φ D = 0) (cu : ContinuousOn u (Icc 0 D))
    (hu : ∀ r ∈ Icc 0 D, u r < 1) :
    ∫ r in (0 : ℝ)..D, N r ≤ -(advance Φ u D / 2) - ∫ r in (0 : ℝ)..D, u r := by
  have cP : Continuous Φ := continuous_iff_continuousAt.mpr fun r => (hΦ r).continuousAt
  have iu : IntervalIntegrable u volume 0 D := (uIcc_of_le hD ▸ cu).intervalIntegrable
  have parts : ∫ r in (0 : ℝ)..D, N r = -∫ r in (0 : ℝ)..D, Φ r := by
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := D)
      (u := fun r => r) (u' := fun _ => 1) (v := Φ) (v' := deriv Φ)
      (fun r _ => hasDerivAt_id r) (fun r _ => hΦ r) (continuous_const.intervalIntegrable _ _)
      (cΦ.intervalIntegrable _ _)
    simp only [hN]
    rw [this, far]; simp
  have cq : ContinuousOn (fun r => 1 - Real.exp (-Φ r) / (1 - u r)) (Icc 0 D) :=
    continuousOn_const.sub ((Real.continuous_exp.comp cP.neg).continuousOn.div
      (continuousOn_const.sub cu) fun r hr => (by linarith [hu r hr] : 0 < 1 - u r).ne')
  have mono : ∫ r in (0 : ℝ)..D, (1 - Real.exp (-Φ r) / (1 - u r)) ≤ ∫ r in (0 : ℝ)..D, (Φ r - u r) :=
    intervalIntegral.integral_mono_on hD (uIcc_of_le hD ▸ cq).intervalIntegrable
      ((cP.intervalIntegrable _ _).sub iu) fun r hr => by
        have h1 : 0 < 1 - u r := by linarith [hu r hr]
        have h2 : 0 < Real.exp (-Φ r) / (1 - u r) := by positivity
        have h3 := Real.log_le_sub_one_of_pos h2
        rw [Real.log_div (Real.exp_pos _).ne' h1.ne', Real.log_exp] at h3
        have h4 := Real.log_le_sub_one_of_pos h1
        linarith
  rw [intervalIntegral.integral_sub (cP.intervalIntegrable _ _) iu] at mono
  unfold advance
  rw [parts]; linarith

/-- **The price with positive mass.**  If the mass inside every radius is not negative, and is `M` from `ρ`
outwards, then beating flat-space light by `A` between doors at distance `D` needs a net null energy of at
most `-(A / 2 + 2 M log (D / ρ))`. -/
theorem price {M ρ A : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ D) (hΦ : ∀ r, HasDerivAt Φ (deriv Φ r) r)
    (cΦ : Continuous (deriv Φ)) (hN : ∀ r, N r = r * deriv Φ r) (far : Φ D = 0)
    (cu : ContinuousOn u (Icc 0 D)) (hu : ∀ r ∈ Icc 0 D, u r < 1) (pos : ∀ r ∈ Icc 0 ρ, 0 ≤ u r)
    (out : ∀ r ∈ Icc ρ D, u r = 2 * M / r) (hA : A ≤ advance Φ u D) :
    ∫ r in (0 : ℝ)..D, N r ≤ -(A / 2 + 2 * M * Real.log (D / ρ)) := by
  have h := ledger (hρ.le.trans hρD) hΦ cΦ hN far cu hu
  have i1 : IntervalIntegrable u volume 0 ρ :=
    (uIcc_of_le hρ.le ▸ cu.mono (Icc_subset_Icc_right hρD)).intervalIntegrable
  have i2 : IntervalIntegrable u volume ρ D :=
    (uIcc_of_le hρD ▸ cu.mono (Icc_subset_Icc_left hρ.le)).intervalIntegrable
  have e1 : 0 ≤ ∫ r in (0 : ℝ)..ρ, u r := intervalIntegral.integral_nonneg hρ.le pos
  have e2 : ∫ r in ρ..D, u r = 2 * M * Real.log (D / ρ) := by
    rw [intervalIntegral.integral_congr (g := fun r => 2 * M * r⁻¹) fun r hr => by
      rw [uIcc_of_le hρD] at hr; simp only [out r hr, div_eq_mul_inv]]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hρ (hρ.trans_le hρD)]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e2] at h
  linarith

/-- **Without negative energy there is no head start**, however strong gravity is: if the mass inside every
radius and the null energy are both nowhere negative, flat-space light is never beaten. -/
theorem no_head_start (hD : 0 ≤ D) (hΦ : ∀ r, HasDerivAt Φ (deriv Φ r) r)
    (cΦ : Continuous (deriv Φ)) (hN : ∀ r, N r = r * deriv Φ r) (far : Φ D = 0)
    (cu : ContinuousOn u (Icc 0 D)) (hu : ∀ r ∈ Icc 0 D, u r < 1) (pos : ∀ r ∈ Icc 0 D, 0 ≤ u r)
    (nec : ∀ r ∈ Icc 0 D, 0 ≤ N r) : advance Φ u D ≤ 0 := by
  have h := ledger hD hΦ cΦ hN far cu hu
  have e1 := intervalIntegral.integral_nonneg (μ := volume) hD pos
  have e2 := intervalIntegral.integral_nonneg (μ := volume) hD nec
  linarith

/-! ## Any shape, weak gravity -/

variable {X : Type*} [MeasurableSpace X]

/-- Advance from a device with positive and negative parts, each bit weighted by a kernel `k`.
The weight is energy density plus pressure along the path.  In weak Einstein gravity, for an unchanging
device and isotropic distances, `k = 4 log (2 √(D₁ D₂) / b)` at distance `b` from the path. -/
noncomputable def weighted (k : X → ℝ) (pos neg : Measure X) : ℝ := ∫ x, k x ∂neg - ∫ x, k x ∂pos

/-- **The price for any shape.**  Kernel at least `lo` where the positive part is and at most `hi` where the negative part
is, total `M`. -/
theorem weighted_le {k : X → ℝ} {pos neg : Measure X} [IsFiniteMeasure pos] [IsFiniteMeasure neg]
    {lo hi M : ℝ} (ip : Integrable k pos) (iN : Integrable k neg) (hlo : ∀ᵐ x ∂pos, lo ≤ k x)
    (hhi : ∀ᵐ x ∂neg, k x ≤ hi) (total : pos.real univ - neg.real univ = M) :
    weighted k pos neg ≤ (hi - lo) * neg.real univ - lo * M := by
  have h1 := integral_mono_ae (integrable_const lo) ip hlo
  have h2 := integral_mono_ae iN (integrable_const hi) hhi
  simp only [integral_const, smul_eq_mul] at h1 h2
  unfold weighted
  rw [← total]
  nlinarith

/-- For the logarithm: device radius `R`, negative part no closer than `w` to the path, `Y = 2 √(D₁ D₂)`. -/
theorem price_any_shape {b : X → ℝ} {pos neg : Measure X} [IsFiniteMeasure pos] [IsFiniteMeasure neg]
    {w R Y M A : ℝ} (hw : 0 < w) (hR : w < R) (hY : 0 < Y)
    (ip : Integrable (fun x => 4 * Real.log (Y / b x)) pos)
    (iN : Integrable (fun x => 4 * Real.log (Y / b x)) neg)
    (hp : ∀ᵐ x ∂pos, 0 < b x ∧ b x ≤ R) (hn : ∀ᵐ x ∂neg, w ≤ b x)
    (total : pos.real univ - neg.real univ = M)
    (hA : A ≤ weighted (fun x => 4 * Real.log (Y / b x)) pos neg) :
    (A + 4 * M * Real.log (Y / R)) / (4 * Real.log (R / w)) ≤ neg.real univ := by
  have hR0 := hw.trans hR
  have h := weighted_le (lo := 4 * Real.log (Y / R)) (hi := 4 * Real.log (Y / w)) ip iN
    (hp.mono fun x hx => by have := hx.1; have := hx.2; gcongr)
    (hn.mono fun x hx => by have := hw.trans_le hx; gcongr) total
  have e : 4 * Real.log (Y / w) - 4 * Real.log (Y / R) = 4 * Real.log (R / w) := by
    rw [Real.log_div hY.ne' hw.ne', Real.log_div hY.ne' hR0.ne', Real.log_div hR0.ne' hw.ne']; ring
  rw [e] at h
  have : 0 < Real.log (R / w) := Real.log_pos ((one_lt_div hw).mpr hR)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **On average, a signal gains nothing from what is thinner than itself.**  Averaged over a ring of radius `w`, the logarithm of the
distance to any point of the plane is at least `log w`, even for points inside the ring.  So `w` above can be taken to
be the width of the signal. -/
theorem ring_average (c a : ℂ) {w : ℝ} (hw : 0 < w) :
    Real.log w ≤ Real.circleAverage (fun z => Real.log ‖z - a‖) c w := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hw.ne']
  linarith [Real.posLog_nonneg (x := w⁻¹ * ‖c - a‖)]

/-- The bound is attained by two weighted points (not shown to be a body in balance): all negative at `n`, all positive at `p`. -/
theorem weighted_sharp [MeasurableSingletonClass X] (k : X → ℝ) (p n : X) {E M : ℝ} (hE : 0 ≤ E)
    (hM : 0 ≤ M + E) :
    weighted k (ENNReal.ofReal (M + E) • Measure.dirac p) (ENNReal.ofReal E • Measure.dirac n)
      = (k n - k p) * E - k p * M := by
  unfold weighted
  rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hE, ENNReal.toReal_ofReal hM, smul_eq_mul, smul_eq_mul]
  ring

end Warp.HeadStart
