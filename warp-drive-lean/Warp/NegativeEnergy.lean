import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# How much negative energy can any theory have?

Quantum mechanics is not assumed.  There is no Hilbert space, no operator, no Hamiltonian, no
commutator and no value of `ħ`.  Each section adds only what it states.

1. States and mixing only: when negative energy is unavoidable.
2. A change of scale: how a limit must depend on duration, in any dimension.
3. One space dimension, energy moving one way, and a reshaping symmetry: one number fixes
   the limit.  A classical field is an example with negative energy.
-/

open MeasureTheory Set Filter Topology

namespace Warp.Neg

/-! ## 1. States and mixing -/

section Mixing
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `s` is **part of** `v`: preparing `v` can be done by preparing `s` some fraction of the time. -/
def PartOf (S : Set V) (s v : V) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∃ t ∈ S, v = p • s + (1 - p) • t

/-- **Negative energy is unavoidable** when every state is part of the vacuum.  If a quantity that
respects mixing averages zero in the vacuum and is not zero in every state, some state makes it
negative.  Seen from inside a region, the quantum vacuum has this property (up to limits); a
classical vacuum, which contains no other state, does not. -/
theorem negative_unavoidable {S : Set V} {vac : V} (mixed : ∀ s ∈ S, PartOf S s vac)
    (E : V →ₗ[ℝ] ℝ) (h0 : E vac = 0) {s : V} (hs : s ∈ S) (hne : E s ≠ 0) :
    ∃ t ∈ S, E t < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, hp1, t, ht, hv⟩ := mixed s hs
  have h1 := hc s hs
  have h2 := hc t ht
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  have h3 : 0 < p * E s := mul_pos hp (lt_of_le_of_ne h1 (Ne.symm hne))
  have h4 : 0 ≤ (1 - p) * E t := mul_nonneg (by linarith) h2
  linarith

/-- **The exchange rate.**  If no state goes below `-m`, a state that makes up a fraction `p` of the
vacuum has at most `m (1 - p) / p`. -/
theorem exchange_rate {S : Set V} {vac s t : V} {E : V →ₗ[ℝ] ℝ} {p m : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (h0 : E vac = 0) (hv : vac = p • s + (1 - p) • t) (ht : t ∈ S)
    (floor : ∀ t ∈ S, -m ≤ E t) : E s ≤ m * (1 - p) / p := by
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left (floor t ht) (sub_nonneg.mpr hp1)]

end Mixing

/-! ## 2. Changing scale -/

/-- **The form of any limit, when nothing sets a length.**  `W τ s` is energy density averaged over duration `τ`.  If states can be
resized, with density falling as the power `d` of size, then a floor at one duration gives a floor at
every duration, `-C / τ ^ d` with the same `C`.  In four spacetime dimensions `d = 4`. -/
theorem floor_scales {State : Type*} {W : ℝ → State → ℝ} (resize : ℝ → State → State) {d : ℕ}
    (scale : ∀ l > 0, ∀ τ s, W (l * τ) (resize l s) = W τ s / l ^ d)
    {C : ℝ} (floor : ∀ s, -C ≤ W 1 s) {τ : ℝ} (hτ : 0 < τ) (s : State) : -C / τ ^ d ≤ W τ s := by
  have h := scale τ⁻¹ (inv_pos.mpr hτ) τ s
  rw [inv_mul_cancel₀ hτ.ne'] at h
  have h2 := floor (resize τ⁻¹ s)
  rw [h, inv_pow, div_inv_eq_mul] at h2
  rwa [div_le_iff₀ (by positivity)]

/-! ## 3. One number fixes the limit -/

/-- A weight: positive, smooth enough, and constant outside a bounded region. -/
structure Weight (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  pos : ∀ x, 0 < g x
  tail : ∃ c > 0, HasCompactSupport fun x => g x - c

/-- The Schwarzian derivative of the map with slope `1 / g`. -/
noncomputable def schwarz (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (deriv g) x) / g x + 1 / 2 * (deriv g x / g x) ^ 2

/-- `T'` is `T` with its timing reshaped: moments are relabelled by `φ`, whose slope is `1 / g`.
Energy density picks up two factors of `g`, and possibly an extra amount `a · schwarz g` that depends
only on the reshaping.  The form of that extra amount is assumed, not derived.  Ordinary classical
fields have `a = 0`, but some classical fields have `a > 0` (`classical_theory`). -/
def Reshaped (a : ℝ) (g T T' : ℝ → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, (∀ x, HasDerivAt φ (1 / g x) x) ∧
    ∀ x, T' (φ x) = g x ^ 2 * (T x + a * schwarz g x)

/-- A theory is the set of energy profiles it allows.  `stable` says there is no infinite battery:
the total energy cannot be lowered for ever. -/
structure Theory (a : ℝ) (𝒯 : Set (ℝ → ℝ)) : Prop where
  cont : ∀ T ∈ 𝒯, Continuous T
  finite : ∀ T ∈ 𝒯, Integrable T
  reshape : ∀ T ∈ 𝒯, ∀ g, Weight g → ∃ T' ∈ 𝒯, Reshaped a g T T'
  stable : ∃ m, ∀ T ∈ 𝒯, m ≤ ∫ x, T x

variable {a : ℝ} {g T T' : ℝ → ℝ} {𝒯 : Set (ℝ → ℝ)}

theorem Weight.bounds (hg : Weight g) : ∃ M > 0, ∀ x, g x ≤ M := by
  obtain ⟨c, hc, hs⟩ := hg.tail
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (hg.smooth.continuous.sub continuous_const)
  refine ⟨max 1 (C + c), by positivity, fun x => ?_⟩
  have := (le_abs_self _).trans (hC x)
  exact le_max_of_le_right (by linarith)

theorem Weight.deriv_support (hg : Weight g) : HasCompactSupport (deriv g) := by
  obtain ⟨c, _, hs⟩ := hg.tail
  have := hs.deriv
  rwa [show deriv (fun x => g x - c) = deriv g from funext fun x => deriv_sub_const c] at this

theorem Weight.contDiff_deriv (hg : Weight g) : ContDiff ℝ 1 (deriv g) := by
  simpa using hg.smooth.iterate_deriv' 1 1

/-- The cost of a weight. -/
noncomputable def cost (g : ℝ → ℝ) : ℝ := ∫ x, deriv g x ^ 2 / g x

theorem integrable_cost (hg : Weight g) : Integrable fun x => deriv g x ^ 2 / g x := by
  have h1 := hg.contDiff_deriv.continuous
  refine Continuous.integrable_of_hasCompactSupport
    ((h1.pow 2).div hg.smooth.continuous fun x => (hg.pos x).ne') ?_
  exact hg.deriv_support.mono fun x hx h => hx (by simp [h])

theorem integrable_weighted (hg : Weight g) (hT : Integrable T) : Integrable fun x => g x * T x := by
  obtain ⟨M, _, hM⟩ := hg.bounds
  exact hT.bdd_mul hg.smooth.continuous.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (hg.pos x)]; exact hM x)

theorem relabel_bijective (hg : Weight g) {φ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (1 / g x) x) :
    StrictMono φ ∧ Function.Surjective φ := by
  obtain ⟨M, hM0, hM⟩ := hg.bounds
  have hpos : ∀ x, 0 < 1 / g x := fun x => one_div_pos.mpr (hg.pos x)
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  refine ⟨strictMono_of_deriv_pos fun x => by rw [(hφ x).deriv]; exact hpos x, ?_⟩
  -- `φ` reaches everything because its slope is at least `1 / M`
  have hslope : ∀ x y, x ≤ y → 1 / M * (y - x) ≤ φ y - φ x := fun x y hxy =>
    mul_sub_le_image_sub_of_le_deriv (fun z => (hφ z).differentiableAt)
      (fun z => by rw [(hφ z).deriv]; exact one_div_le_one_div_of_le (hg.pos z) (hM z)) hxy
  refine hcont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop (f₁ := fun x => 1 / M * x + φ 0) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have := hslope 0 x hx; simp only [sub_zero] at this; linarith
    · exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  · refine tendsto_atBot_mono' atBot (f₂ := φ) (f₁ := fun x => 1 / M * x + φ 0) ?_ ?_
    · filter_upwards [eventually_le_atBot 0] with x hx
      have := hslope x 0 hx; simp only [zero_sub] at this; linarith
    · exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (by positivity))

/-- The relabelling exists, and so does its inverse, which has slope `g`. -/
theorem exists_relabel (hg : Weight g) : ∃ φ : ℝ → ℝ, (∀ x, HasDerivAt φ (1 / g x) x) ∧
    ∃ χ : ℝ → ℝ, (∀ x, χ (φ x) = x) ∧ (∀ y, φ (χ y) = y) ∧ ∀ y, HasDerivAt χ (g (χ y)) y := by
  have cinv : Continuous fun x => 1 / g x :=
    continuous_const.div hg.smooth.continuous fun x => (hg.pos x).ne'
  have hφ : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, 1 / g t) (1 / g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cinv.intervalIntegrable _ _)
      (cinv.stronglyMeasurableAtFilter _ _) cinv.continuousAt
  obtain ⟨hm, hs⟩ := relabel_bijective hg hφ
  let ψ : ℝ ≃o ℝ := hm.orderIsoOfSurjective _ hs
  refine ⟨_, hφ, ψ.symm, fun x => ψ.symm_apply_apply x, fun y => ψ.apply_symm_apply y, fun y => ?_⟩
  have h := (hφ (ψ.symm y)).of_local_left_inverse (g := ψ.symm) ψ.symm.continuous.continuousAt
    (one_div_ne_zero (hg.pos _).ne') (.of_forall fun z => ψ.apply_symm_apply z)
  simpa using h

/-- **Accounting.**  Reshaping changes the total energy to the weighted total plus the cost. -/
theorem total_reshaped (hg : Weight g) (hT : Integrable T) (h : Reshaped a g T T') :
    ∫ x, T' x = (∫ x, g x * T x) + a / 2 * cost g := by
  obtain ⟨φ, hφ, hT'⟩ := h
  have hpos : ∀ x, 0 < 1 / g x := fun x => one_div_pos.mpr (hg.pos x)
  obtain ⟨hmono, hsurj⟩ := relabel_bijective hg hφ
  have cv := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (hφ x).hasDerivWithinAt) hmono.injective.injOn T'
  rw [image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at cv
  rw [cv]
  have i1 := integrable_weighted hg hT
  have i2 := (integrable_cost hg).const_mul (a / 2)
  have c2 : Continuous (deriv (deriv g)) := hg.contDiff_deriv.continuous_deriv le_rfl
  have i3 : Integrable (deriv (deriv g)) :=
    c2.integrable_of_hasCompactSupport hg.deriv_support.deriv
  have z3 : ∫ x, deriv (deriv g) x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (hg.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt) i3
      (hg.contDiff_deriv.continuous.integrable_of_hasCompactSupport hg.deriv_support)
  have e : ∀ x, |1 / g x| • T' (φ x)
      = g x * T x + a / 2 * (deriv g x ^ 2 / g x) - a * deriv (deriv g) x := fun x => by
    have := (hg.pos x).ne'
    rw [abs_of_pos (hpos x), hT', smul_eq_mul, schwarz]; field_simp; ring
  simp only [e]
  have i12 : Integrable fun x => g x * T x + a / 2 * (deriv g x ^ 2 / g x) := i1.add i2
  rw [integral_sub i12 (i3.const_mul a), integral_add i1 i2, integral_const_mul,
    integral_const_mul, z3, cost]
  ring

theorem weight_const {l : ℝ} (hl : 0 < l) : Weight fun _ => l :=
  ⟨contDiff_const, fun _ => hl, l, hl, by
    simp only [sub_self]; exact HasCompactSupport.zero⟩

/-- **No infinite battery means no debt at all.**  A lower limit on total energy, plus the freedom to
change scale, forces total energy to be nonnegative. -/
theorem Theory.total_nonneg (h : Theory a 𝒯) (hT : T ∈ 𝒯) : 0 ≤ ∫ x, T x := by
  obtain ⟨m, hm⟩ := h.stable
  by_contra hneg
  rw [not_le] at hneg
  have key : ∀ l > 0, m ≤ l * ∫ x, T x := fun l hl => by
    obtain ⟨T', hT', hr⟩ := h.reshape T hT _ (weight_const hl)
    have := total_reshaped (weight_const hl) (h.finite T hT) hr
    rw [integral_const_mul, cost] at this
    simp at this
    rw [← this]; exact hm T' hT'
  have hl : 0 < (|m| + 1) / -∫ x, T x := div_pos (by positivity) (by linarith)
  have := key _ hl
  have e : (|m| + 1) / -(∫ x, T x) * ∫ x, T x = -(|m| + 1) := by
    have : (∫ x, T x) ≠ 0 := hneg.ne
    field_simp
  rw [e] at this
  linarith [neg_abs_le m]

/-- **The limit on negative energy**, for every weight at once.  Known for quantum theories with this
symmetry (Flanagan; Fewster and Hollands).  Quantum mechanics is not used here. -/
theorem Theory.limit (h : Theory a 𝒯) (hT : T ∈ 𝒯) (hg : Weight g) :
    -(a / 2) * cost g ≤ ∫ x, g x * T x := by
  obtain ⟨T', hT', hr⟩ := h.reshape T hT g hg
  have h1 := h.total_nonneg hT'
  rw [total_reshaped hg (h.finite T hT) hr] at h1
  linarith

/-- The limit is exact: it is reached by any profile that some reshaping turns into the vacuum. -/
theorem limit_reached (hg : Weight g) (hT : Integrable T) (h : Reshaped a g T 0) :
    ∫ x, g x * T x = -(a / 2) * cost g := by
  have := total_reshaped hg hT h
  simp at this; linarith

/-- A fixed bump, used to build weights. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem weight_bump {k : ℝ} (hk : 0 < k) : Weight fun x => 1 + bump (k * x) := by
  have hs : ContDiff ℝ 2 fun x : ℝ => bump (k * x) := bump.contDiff.comp (by fun_prop)
  refine ⟨contDiff_const.add hs, fun x => by have := bump.nonneg (x := k * x); linarith, 1, one_pos, ?_⟩
  simp only [add_sub_cancel_left]
  exact bump.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ k hk.ne')

theorem cost_bump {k : ℝ} (hk : 0 < k) :
    cost (fun x => 1 + bump (k * x)) = k * cost fun x => 1 + bump x := by
  have hd : ∀ x, HasDerivAt (fun x => bump x) (deriv (fun x => bump x) x) x := fun x =>
    ((bump.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have e1 : ∀ x, deriv (fun x => 1 + bump (k * x)) x = k * deriv (fun x => 1 + bump x) (k * x) :=
    fun x => by
      have h1 := ((hd (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_add 1
      have h2 := (hd (k * x)).const_add 1
      rw [h2.deriv]
      refine Eq.trans h1.deriv ?_
      simp; ring
  simp only [cost, e1]
  have := Measure.integral_comp_mul_left
    (fun y => deriv (fun x => 1 + bump x) y ^ 2 / (1 + bump y)) k
  rw [abs_of_pos (inv_pos.mpr hk), smul_eq_mul] at this
  calc _ = ∫ x, k ^ 2 * (deriv (fun x => 1 + bump x) (k * x) ^ 2 / (1 + bump (k * x))) :=
        integral_congr_ae (.of_forall fun x => by ring)
    _ = _ := by rw [integral_const_mul, this]; field_simp

theorem cost_bump_pos : 0 < cost fun x => 1 + bump x := by
  have hw : Weight fun x => 1 + bump x := by simpa using weight_bump one_pos
  have hc : Continuous fun x => deriv (fun x => 1 + bump x) x ^ 2 / (1 + bump x) :=
    (hw.contDiff_deriv.continuous.pow 2).div hw.smooth.continuous fun x => (hw.pos x).ne'
  have hn : ∀ x, 0 ≤ deriv (fun x => 1 + bump x) x ^ 2 / (1 + bump x) := fun x =>
    div_nonneg (sq_nonneg _) (hw.pos x).le
  refine lt_of_le_of_ne (integral_nonneg hn) fun h0 => ?_
  have hz := (hc.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hn (integrable_cost hw)).mp h0.symm)
  have hd : ∀ x, deriv (fun x => 1 + bump x) x = 0 := fun x => by
    have := congrFun hz x
    simp only [Pi.zero_apply, div_eq_zero_iff, (hw.pos x).ne', or_false] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have := is_const_of_deriv_eq_zero (hw.smooth.differentiable two_ne_zero) hd 0 3
  have h1 : bump (0 : ℝ) = 1 := bump.one_of_mem_closedBall (by simp [bump])
  have h2 : bump (3 : ℝ) = 0 := bump.zero_of_le_dist (by simp [bump]; norm_num)
  simp only [h1, h2] at this
  norm_num at this

/-- **The number cannot be negative.**  A theory with `a < 0` would be an infinite battery. -/
theorem Theory.number_nonneg (h : Theory a 𝒯) (hT : T ∈ 𝒯) : 0 ≤ a := by
  by_contra ha
  rw [not_le] at ha
  set K := cost fun x => 1 + bump x
  have hK : 0 < K := cost_bump_pos
  set B := ∫ x, 2 * |T x|
  have key : ∀ k > 0, -(a / 2) * (k * K) ≤ B := fun k hk => by
    refine (cost_bump hk ▸ h.limit hT (weight_bump hk)).trans ?_
    refine integral_mono (integrable_weighted (weight_bump hk) (h.finite T hT))
      ((h.finite T hT).abs.const_mul 2) fun x => ?_
    have h0 := bump.nonneg (x := k * x)
    have h1 := bump.le_one (x := k * x)
    calc (1 + bump (k * x)) * T x ≤ (1 + bump (k * x)) * |T x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      _ ≤ 2 * |T x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hB : 0 ≤ B := integral_nonneg fun x => by positivity
  have hc : 0 < -(a / 2) * K := mul_pos (by linarith) hK
  have := key ((B + 1) / (-(a / 2) * K)) (by positivity)
  have e : -(a / 2) * ((B + 1) / (-(a / 2) * K) * K) = B + 1 := by
    have h1 : a ≠ 0 := ha.ne
    have h2 := hK.ne'
    field_simp
  linarith

/-- **If the number is zero, energy is nowhere negative.**  Ordinary classical fields are like this. -/
theorem Theory.nonneg_of_zero (h : Theory 0 𝒯) (hT : T ∈ 𝒯) (x₀ : ℝ) : 0 ≤ T x₀ := by
  by_contra hneg
  rw [not_le] at hneg
  have hc := h.cont T hT
  have hi := h.finite T hT
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) x₀ hneg
  let f : ContDiffBump x₀ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hfT : ∀ x, f x * T x ≤ 0 := fun x => by
    rcases lt_or_ge (dist x x₀) (δ / 2) with hx | hx
    · exact mul_nonpos_of_nonneg_of_nonpos f.nonneg (hball (show dist x x₀ < δ by linarith)).le
    · rw [f.zero_of_le_dist hx, zero_mul]
  have hfi : Integrable fun x => f x * T x :=
    (f.continuous.mul hc).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hfneg : ∫ x, f x * T x < 0 := by
    refine lt_of_le_of_ne (integral_nonpos hfT) fun h0 => ?_
    have h1 : ∫ x, -(f x * T x) = 0 := by rw [integral_neg, h0, neg_zero]
    have hz := ((f.continuous.mul hc).neg.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (hfT x)) hfi.neg).mp h1)
    have := congrFun hz x₀
    have h1 : f x₀ = 1 := f.one_of_mem_closedBall (by simp [f.rIn_pos.le])
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.zero_apply, h1, one_mul] at this
    linarith
  have key : ∀ e > 0, 0 ≤ e * (∫ x, T x) + ∫ x, f x * T x := fun e he => by
    have hw : Weight fun x => e + f x := ⟨contDiff_const.add f.contDiff,
      fun x => by have := f.nonneg (x := x); linarith, e, he, by
        simpa only [add_sub_cancel_left] using f.hasCompactSupport⟩
    have := h.limit hT hw
    simp only [zero_div, neg_zero, zero_mul, add_mul] at this
    rwa [integral_add (hi.const_mul e) hfi, integral_const_mul] at this
  have hI := h.total_nonneg hT
  set I := ∫ x, T x
  set F := ∫ x, f x * T x
  have := key (-F / (2 * (I + 1))) (div_pos (by linarith) (by positivity))
  have e : -F / (2 * (I + 1)) * I ≤ -F / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **If the number is positive, negative energy is unavoidable** once the vacuum is allowed. -/
theorem Theory.exists_negative (h : Theory a 𝒯) (ha : 0 < a) (h0 : (0 : ℝ → ℝ) ∈ 𝒯) :
    ∃ T ∈ 𝒯, ∃ x, T x < 0 := by
  have hw : Weight fun x => 1 + bump x := by simpa using weight_bump one_pos
  obtain ⟨T', hT', hr⟩ := h.reshape 0 h0 _ hw
  refine ⟨T', hT', ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, hv⟩ := hr
  set g : ℝ → ℝ := fun x => 1 + bump x
  have hS : ∀ x, 0 ≤ schwarz g x := fun x => by
    have h1 := hc (φ x)
    rw [hv x] at h1
    simp only [Pi.zero_apply, zero_add] at h1
    have h2 : 0 < g x ^ 2 := pow_pos (hw.pos x) 2
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 h2) ha
  -- `schwarz g = -(g'/g)' - ½ (g'/g)²`, so its integral is negative
  have d1 : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hw.smooth.differentiable two_ne_zero x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    (hw.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt
  set q : ℝ → ℝ := fun x => deriv g x / g x
  have dq : ∀ x, HasDerivAt q ((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2) x :=
    fun x => (d2 x).div (d1 x) (hw.pos x).ne'
  have cg := hw.smooth.continuous
  have cg1 := hw.contDiff_deriv.continuous
  have cg2 : Continuous (deriv (deriv g)) := hw.contDiff_deriv.continuous_deriv le_rfl
  have cq : Continuous q := cg1.div cg fun x => (hw.pos x).ne'
  have sq : HasCompactSupport q := hw.deriv_support.mono fun x hx h => hx (by simp [q, h])
  have cdq : Continuous fun x => (deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2 :=
    ((cg2.mul cg).sub (cg1.mul cg1)).div (cg.pow 2) fun x => (pow_pos (hw.pos x) 2).ne'
  have sdq : HasCompactSupport
      fun x => (deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2 := by
    have := sq.deriv
    rwa [show deriv q = _ from funext fun x => (dq x).deriv] at this
  have idq := cdq.integrable_of_hasCompactSupport (μ := volume) sdq
  have zq := integral_eq_zero_of_hasDerivAt_of_integrable dq idq
    (cq.integrable_of_hasCompactSupport sq)
  have sq2 : HasCompactSupport fun x => q x ^ 2 := sq.mono fun x hx h => hx (by simp [h])
  have cq0 : Continuous fun x => q x ^ 2 := cq.pow 2
  have iq2 : Integrable fun x => 1 / 2 * q x ^ 2 :=
    (cq0.integrable_of_hasCompactSupport sq2).const_mul _
  have eS : ∀ x, schwarz g x
      = -((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2) - 1 / 2 * q x ^ 2 := fun x => by
    have := (hw.pos x).ne'
    simp only [schwarz, q]; field_simp; ring
  have hI : 0 ≤ ∫ x, schwarz g x := integral_nonneg hS
  simp only [eS] at hI
  have idqn : Integrable fun x =>
      -((deriv (deriv g) x * g x - deriv g x * deriv g x) / g x ^ 2) := idq.neg
  rw [integral_sub idqn iq2, integral_neg, zq] at hI
  have hq0 : ∫ x, 1 / 2 * q x ^ 2 = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun x => by positivity)
  have cq2 : Continuous fun x => 1 / 2 * q x ^ 2 := continuous_const.mul (cq.pow 2)
  have hz := (cq2.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun x => by positivity) iq2).mp hq0)
  have hd : ∀ x, deriv g x = 0 := fun x => by
    have := congrFun hz x
    simp [q, (hw.pos x).ne'] at this
    exact this
  have := cost_bump_pos
  simp [cost, show (fun x => 1 + bump x) = g from rfl, hd] at this

/-! ### Every nonnegative value occurs -/

/-- The largest theory with number `a`: every profile that respects the limit. -/
def largest (a : ℝ) : Set (ℝ → ℝ) :=
  {T | Continuous T ∧ Integrable T ∧ ∀ g, Weight g → -(a / 2) * cost g ≤ ∫ x, g x * T x}

theorem zero_mem_largest (ha : 0 ≤ a) : (0 : ℝ → ℝ) ∈ largest a := by
  refine ⟨continuous_zero, integrable_zero _ _ _, fun g hg => ?_⟩
  have : 0 ≤ cost g := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hg.pos x).le
  simp; positivity

/-- **Nothing above is empty.**  For every `a ≥ 0` there is a theory with that number, and it allows
the vacuum. -/
theorem theory_exists (ha : 0 ≤ a) : Theory a (largest a) ∧ (0 : ℝ → ℝ) ∈ largest a := by
  refine ⟨⟨fun T h => h.1, fun T h => h.2.1, ?_, 0, fun T h => ?_⟩, zero_mem_largest ha⟩
  swap
  · have := h.2.2 _ (weight_const one_pos)
    simpa [cost] using this
  rintro T ⟨cT, iT, lim⟩ g hg
  have cg := hg.smooth.continuous
  have cinv : Continuous fun x => 1 / g x := continuous_const.div cg fun x => (hg.pos x).ne'
  set φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, 1 / g t
  have hφ : ∀ x, HasDerivAt φ (1 / g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cinv.intervalIntegrable _ _)
      (cinv.stronglyMeasurableAtFilter _ _) cinv.continuousAt
  obtain ⟨hmono, hsurj⟩ := relabel_bijective hg hφ
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  let ψ : ℝ ≃o ℝ := hmono.orderIsoOfSurjective φ hsurj
  have hψ : ∀ x, ψ.symm (φ x) = x := fun x => ψ.symm_apply_apply x
  have cg2 : Continuous (deriv (deriv g)) := hg.contDiff_deriv.continuous_deriv le_rfl
  have cg1 := hg.contDiff_deriv.continuous
  have cS : Continuous (schwarz g) := by
    unfold schwarz
    exact (cg2.neg.div cg fun x => (hg.pos x).ne').add
      (continuous_const.mul ((cg1.div cg fun x => (hg.pos x).ne').pow 2))
  set T' : ℝ → ℝ := fun y => g (ψ.symm y) ^ 2 * (T (ψ.symm y) + a * schwarz g (ψ.symm y))
  have cT' : Continuous T' :=
    ((cg.pow 2).mul (cT.add (continuous_const.mul cS))).comp ψ.symm.continuous
  have hT' : ∀ x, T' (φ x) = g x ^ 2 * (T x + a * schwarz g x) := fun x => by
    simp only [T', hψ]
  have hr : Reshaped a g T T' := ⟨φ, hφ, hT'⟩
  have sS : HasCompactSupport (schwarz g) := by
    refine (hg.deriv_support.union hg.deriv_support.deriv).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => ?_)
        ((isClosed_tsupport _).union (isClosed_tsupport _)))
    by_contra hc
    simp only [mem_union, not_or] at hc
    exact hx (by simp [schwarz, image_eq_zero_of_notMem_tsupport hc.1,
      image_eq_zero_of_notMem_tsupport hc.2])
  have cov : ∀ F : ℝ → ℝ, ∫ y, F y = ∫ x, 1 / g x * F (φ x) := fun F => by
    have cv := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
      (fun x _ => (hφ x).hasDerivWithinAt) hmono.injective.injOn F
    rw [image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at cv
    rw [cv]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [smul_eq_mul]; rw [abs_of_pos (one_div_pos.mpr (hg.pos x))])
  have iT' : Integrable T' := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) MeasurableSet.univ
      (fun x _ => (hφ x).hasDerivWithinAt) hmono.injective.injOn T'
    rw [image_univ, hsurj.range_eq, integrableOn_univ, integrableOn_univ] at h
    refine h.mpr (((integrable_weighted hg iT).add
      ((cg.mul (cS.const_smul a)).integrable_of_hasCompactSupport
        (sS.smul_left (f := fun _ => a)).mul_left)).congr (.of_forall fun x => ?_))
    have := (hg.pos x).ne'
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hT',
      abs_of_pos (one_div_pos.mpr (hg.pos x))]
    field_simp
  refine ⟨T', ⟨cT', iT', fun h hh => ?_⟩, hr⟩
  -- weighting `T'` by `h` is weighting `T` by `G = g · (h ∘ φ)`
  have φC : ContDiff ℝ 2 φ := by
    have hd : deriv φ = fun x => 1 / g x := funext fun x => (hφ x).deriv
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hφ x).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact contDiff_const.div (hg.smooth.of_le one_le_two) fun x => (hg.pos x).ne'
  set H : ℝ → ℝ := fun x => h (φ x)
  have CH : ContDiff ℝ 2 H := hh.smooth.comp φC
  have dH : ∀ x, HasDerivAt H (deriv h (φ x) * (1 / g x)) x := fun x =>
    ((hh.smooth.differentiable two_ne_zero (φ x)).hasDerivAt).comp x (hφ x)
  have dg : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.smooth.differentiable two_ne_zero x).hasDerivAt
  have dg2 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    (hg.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt
  have hG : Weight fun x => g x * H x := by
    obtain ⟨c, hc, sc⟩ := hg.tail
    obtain ⟨d, hd, sd⟩ := hh.tail
    refine ⟨hg.smooth.mul CH, fun x => mul_pos (hg.pos x) (hh.pos _), c * d, mul_pos hc hd, ?_⟩
    have s1 : HasCompactSupport fun x => H x - d :=
      sd.comp_homeomorph ψ.toHomeomorph
    have : (fun x => g x * H x - c * d) = fun x => (g x - c) * H x + c * (H x - d) := by
      funext x; ring
    rw [this]
    exact sc.mul_right.add s1.mul_left
  have dG : ∀ x, deriv (fun x => g x * H x) x = deriv g x * H x + deriv h (φ x) := fun x => by
    refine Eq.trans ((dg x).mul (dH x)).deriv ?_
    have := (hg.pos x).ne'
    field_simp
  have main := lim _ hG
  have cH := CH.continuous
  have ch1 : Continuous fun x => deriv h (φ x) := hh.contDiff_deriv.continuous.comp hφc
  have ne : ∀ x, g x ≠ 0 := fun x => (hg.pos x).ne'
  -- a total derivative
  have dw : ∀ x, HasDerivAt (fun x => H x * deriv g x)
      (deriv h (φ x) * (1 / g x) * deriv g x + H x * deriv (deriv g) x) x := fun x =>
    (dH x).mul (dg2 x)
  have sw : HasCompactSupport fun x => H x * deriv g x := hg.deriv_support.mul_left
  have cw : Continuous fun x => deriv h (φ x) * (1 / g x) * deriv g x + H x * deriv (deriv g) x :=
    ((ch1.mul cinv).mul cg1).add (cH.mul cg2)
  have sdw : HasCompactSupport
      fun x => deriv h (φ x) * (1 / g x) * deriv g x + H x * deriv (deriv g) x :=
    hg.deriv_support.mul_left.add hg.deriv_support.deriv.mul_left
  have zw := integral_eq_zero_of_hasDerivAt_of_integrable dw
    (cw.integrable_of_hasCompactSupport sdw)
    ((cH.mul cg1).integrable_of_hasCompactSupport sw)
  have ecost : cost h = ∫ x, 1 / g x * (deriv h (φ x) ^ 2 / h (φ x)) := cov _
  have i1 := integrable_weighted hG iT
  have i2 : Integrable fun x => g x * H x * schwarz g x :=
    ((cg.mul cH).mul cS).integrable_of_hasCompactSupport sS.mul_left
  have i3 : Integrable fun x => 1 / g x * (deriv h (φ x) ^ 2 / h (φ x)) := by
    have c : Continuous fun x => 1 / g x * (deriv h (φ x) ^ 2 / h (φ x)) :=
      cinv.mul ((ch1.pow 2).div cH fun x => (hh.pos _).ne')
    refine c.integrable_of_hasCompactSupport ?_
    have : HasCompactSupport fun x => deriv h (φ x) :=
      hh.deriv_support.comp_homeomorph ψ.toHomeomorph
    exact this.mono fun x hx h0 => hx (by simp [h0])
  have left : ∫ y, h y * T' y = (∫ x, g x * H x * T x) + a * ∫ x, g x * H x * schwarz g x := by
    rw [cov, ← integral_const_mul, ← integral_add i1 (i2.const_mul a)]
    exact integral_congr_ae (.of_forall fun x => by
      have := ne x
      simp only [hT', H]; field_simp)
  have bal : cost (fun x => g x * H x) = cost h + 2 * ∫ x, g x * H x * schwarz g x := by
    have iw := cw.integrable_of_hasCompactSupport (μ := volume) sdw
    have : cost h + 2 * (∫ x, g x * H x * schwarz g x)
        = (∫ x, (1 / g x * (deriv h (φ x) ^ 2 / h (φ x)) + 2 * (g x * H x * schwarz g x)))
          + 2 * ∫ x, (deriv h (φ x) * (1 / g x) * deriv g x + H x * deriv (deriv g) x) := by
      rw [zw, integral_add i3 (i2.const_mul 2), integral_const_mul, ecost]; ring
    have i32 : Integrable fun x => 1 / g x * (deriv h (φ x) ^ 2 / h (φ x))
        + 2 * (g x * H x * schwarz g x) := i3.add (i2.const_mul 2)
    rw [this, ← integral_const_mul, ← integral_add i32 (iw.const_mul 2), cost]
    exact integral_congr_ae (.of_forall fun x => by
      have h1 := ne x
      have h2 : h (φ x) ≠ 0 := (hh.pos _).ne'
      simp only [dG, schwarz, H]
      field_simp; ring)
  rw [left]
  rw [bal] at main
  linarith

/-! ### A classical theory with negative energy -/

/-- Energy of a classical wave `ψ` moving one way, with an extra slope term of strength `b`
(an "improvement" term). -/
noncomputable def waveEnergy (b : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ := 1 / 2 * ψ x ^ 2 + b * deriv ψ x

/-- All waves that are smooth enough and vanish outside a bounded region. -/
def waves (b : ℝ) : Set (ℝ → ℝ) :=
  {T | ∃ ψ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ T = waveEnergy b ψ}

/-- **Negative energy is not a quantum effect.**  Ordinary classical waves with a slope term form a
theory with number `a = b²`. -/
theorem classical_theory (b : ℝ) : Theory (b ^ 2) (waves b) := by
  have key : ∀ ψ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      Continuous (waveEnergy b ψ) ∧ Integrable (waveEnergy b ψ) ∧ 0 ≤ ∫ x, waveEnergy b ψ x := by
    intro ψ cψ sψ
    have c1 := cψ.continuous_deriv le_rfl
    have i1 : Integrable fun x => 1 / 2 * ψ x ^ 2 := by
      have c : Continuous fun x => ψ x ^ 2 := cψ.continuous.pow 2
      exact (c.integrable_of_hasCompactSupport
        (sψ.mono fun x hx h => hx (by simp [h]))).const_mul _
    have i2 : Integrable (deriv ψ) := c1.integrable_of_hasCompactSupport sψ.deriv
    have z : ∫ x, deriv ψ x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (cψ.differentiable one_ne_zero x).hasDerivAt) i2
      (cψ.continuous.integrable_of_hasCompactSupport sψ)
    refine ⟨?_, i1.add (i2.const_mul b), ?_⟩
    · exact (continuous_const.mul (cψ.continuous.pow 2)).add (continuous_const.mul c1)
    · simp only [waveEnergy]
      rw [integral_add i1 (i2.const_mul b), integral_const_mul b, z, mul_zero, add_zero]
      exact integral_nonneg fun x => by positivity
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · rintro T ⟨ψ, c, s, rfl⟩; exact (key ψ c s).1
  · rintro T ⟨ψ, c, s, rfl⟩; exact (key ψ c s).2.1
  swap
  · rintro T ⟨ψ, c, s, rfl⟩; exact (key ψ c s).2.2
  rintro T ⟨ψ, cψ, sψ, rfl⟩ g hg
  obtain ⟨φ, hφ, ψi⟩ := exists_relabel hg
  -- the reshaped wave
  set F : ℝ → ℝ := fun x => g x * ψ x - b * deriv g x
  have cF : ContDiff ℝ 1 F :=
    ((hg.smooth.of_le one_le_two).mul cψ).sub (contDiff_const.mul hg.contDiff_deriv)
  have sF : HasCompactSupport F := sψ.mul_left.sub hg.deriv_support.mul_left
  obtain ⟨χ, hχφ, hφχ, hχ⟩ := ψi
  have cχ : Continuous χ := continuous_iff_continuousAt.mpr fun y => (hχ y).continuousAt
  have dn : ∀ y, HasDerivAt (fun y => F (χ y)) (deriv F (χ y) * g (χ y)) y := fun y =>
    ((cF.differentiable one_ne_zero (χ y)).hasDerivAt).comp y (hχ y)
  have edn : deriv (fun y => F (χ y)) = fun y => deriv F (χ y) * g (χ y) :=
    funext fun y => (dn y).deriv
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  let e : ℝ ≃ₜ ℝ := ⟨⟨χ, φ, hφχ, hχφ⟩, cχ, cφ⟩
  refine ⟨waveEnergy b fun y => F (χ y), ⟨_, ?_, sF.comp_homeomorph e, rfl⟩, φ, hφ, fun x => ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (dn y).differentiableAt, ?_⟩
    change Continuous (deriv fun y => F (χ y))
    rw [edn]
    exact ((cF.continuous_deriv le_rfl).comp cχ).mul (hg.smooth.continuous.comp cχ)
  · have d1 : HasDerivAt F (deriv g x * ψ x + g x * deriv ψ x - b * deriv (deriv g) x) x :=
      (((hg.smooth.differentiable two_ne_zero x).hasDerivAt).mul
        (cψ.differentiable one_ne_zero x).hasDerivAt).sub
        (((hg.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt).const_mul b)
    simp only [waveEnergy, edn, hχφ, d1.deriv, schwarz, F]
    have := (hg.pos x).ne'
    field_simp; ring

/-- Such waves really do have negative energy somewhere. -/
theorem classical_negative {b : ℝ} (hb : b ≠ 0) : ∃ T ∈ waves b, ∃ x, T x < 0 :=
  (classical_theory b).exists_negative (by positivity)
    ⟨0, contDiff_const, HasCompactSupport.zero, by
      funext x
      have : deriv (0 : ℝ → ℝ) x = 0 := by simp
      simp [waveEnergy, this]⟩

/-! ### The limit is exact -/

/-- **No better limit is possible.**  Any theory with at least one state comes as close as we like. -/
theorem Theory.limit_sharp (h : Theory a 𝒯)
    (shift : ∀ T ∈ 𝒯, ∀ k : ℝ, (fun x => T (x + k)) ∈ 𝒯) (hT : T ∈ 𝒯) (hg : Weight g) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' ∈ 𝒯, ∫ x, g x * T' x < -(a / 2) * cost g + ε := by
  set I := ∫ x, T x
  have hI : 0 ≤ I := h.total_nonneg hT
  set l := ε / (I + 1)
  have hl : 0 < l := by positivity
  have hlI : l * I < ε := by
    simp only [l]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- `χ` runs at speed `g / l`; the weight is `l / g` along it
  have hgl : Weight fun x => 1 / l * g x := by
    obtain ⟨c, hc, s⟩ := hg.tail
    refine ⟨contDiff_const.mul hg.smooth, fun x => mul_pos (by positivity) (hg.pos x),
      1 / l * c, by positivity, ?_⟩
    have : (fun x => 1 / l * g x - 1 / l * c) = fun x => 1 / l * (g x - c) := by funext x; ring
    rw [this]; exact s.mul_left
  obtain ⟨φ, hφ, χ, hχφ, hφχ, hχ⟩ := exists_relabel hgl
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have cχ : Continuous χ := continuous_iff_continuousAt.mpr fun y => (hχ y).continuousAt
  let e : ℝ ≃ₜ ℝ := ⟨⟨χ, φ, hφχ, hχφ⟩, cχ, cφ⟩
  have χC1 : ContDiff ℝ 1 χ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hχ y).differentiableAt, ?_⟩
    rw [show deriv χ = fun y => 1 / l * g (χ y) from funext fun y => (hχ y).deriv]
    exact continuous_const.mul (hg.smooth.continuous.comp cχ)
  have χC : ContDiff ℝ 2 χ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hχ y).differentiableAt, by simp, ?_⟩
    rw [show deriv χ = fun y => 1 / l * g (χ y) from funext fun y => (hχ y).deriv]
    exact contDiff_const.mul ((hg.smooth.of_le one_le_two).comp χC1)
  set w : ℝ → ℝ := fun y => l / g (χ y)
  have hw : Weight w := by
    obtain ⟨c, hc, s⟩ := hg.tail
    refine ⟨contDiff_const.div (hg.smooth.comp χC) fun y => (hg.pos _).ne',
      fun y => div_pos hl (hg.pos _), l / c, by positivity, ?_⟩
    refine (s.comp_homeomorph e).mono fun y hy h0 => hy ?_
    have : g (χ y) = c := by simpa [e, sub_eq_zero] using h0
    simp [w, this]
  obtain ⟨T', hT', φ₁, hφ₁, hv⟩ := h.reshape T hT w hw
  -- `φ₁` and `χ` have the same slope, so they differ by a constant
  have hk : ∀ y, φ₁ y = χ y + (φ₁ 0 - χ 0) := by
    have hd : ∀ y, HasDerivAt (fun y => φ₁ y - χ y) 0 y := fun y => by
      have := (hφ₁ y).sub (hχ y)
      have e0 : 1 / w y - 1 / l * g (χ y) = 0 := by
        have := (hg.pos (χ y)).ne'
        simp only [w]; field_simp; ring
      rwa [e0] at this
    intro y
    have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) y 0
    linarith
  set k := φ₁ 0 - χ 0
  refine ⟨fun x => T' (x + k), shift _ hT' k, ?_⟩
  -- slopes of `w`
  have dg : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.smooth.differentiable two_ne_zero x).hasDerivAt
  have dg2 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    (hg.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt
  have w1 : deriv w = fun y => -(deriv g (χ y) / g (χ y)) := funext fun y => by
    have h1 := (hasDerivAt_const y l).div ((dg (χ y)).comp y (hχ y)) (hg.pos _).ne'
    refine Eq.trans h1.deriv ?_
    have := (hg.pos (χ y)).ne'
    simp only [Function.comp]; field_simp; ring
  have w2 : ∀ y, deriv (deriv w) y = -((deriv (deriv g) (χ y) * g (χ y)
      - deriv g (χ y) * deriv g (χ y)) / g (χ y) ^ 2 * (1 / l * g (χ y))) := fun y => by
    rw [w1]
    exact ((((dg2 (χ y)).div (dg (χ y)) (hg.pos _).ne').comp y (hχ y)).neg).deriv
  -- reshaping the new state by `g` gives `T` stretched by the constant `l`
  have back : Reshaped a g (fun x => T' (x + k)) (fun z => l ^ 2 * T (l * z)) := by
    refine ⟨fun x => 1 / l * φ x, fun x => ?_, fun x => ?_⟩
    · convert (hφ x).const_mul (1 / l) using 1
      have := (hg.pos x).ne'
      field_simp
    · have e1 := hv (φ x)
      rw [hk, hχφ] at e1
      have := (hg.pos x).ne'
      beta_reduce
      rw [e1, show l * (1 / l * φ x) = φ x by field_simp]
      have w1' := congrFun w1 (φ x)
      have w2' := w2 (φ x)
      rw [hχφ] at w1' w2'
      have w0 : w (φ x) = l / g x := by simp only [w, hχφ]
      unfold schwarz
      rw [w2', w1', w0]
      field_simp; ring
  have tot := total_reshaped hg (h.finite _ (shift _ hT' k)) back
  have str : ∫ z, l ^ 2 * T (l * z) = l * I := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hl), smul_eq_mul]
    field_simp
    rfl
  rw [str] at tot
  linarith

end Warp.Neg
