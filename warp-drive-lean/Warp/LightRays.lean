import Warp.AnyGravity

/-!
# General bubbles: why the usual test fails, and a light-ray test that does not

Part 1.  Once the lapse (clock rate) is free, the energy density seen by Eulerian observers does
not stop bubbles of any speed.

Part 2.  Testing with light rays does.  Spacetime is `Space (Option n)`: `none` is the time
direction and `some i` the space directions, so the shift may change in time in any way.
-/

open Matrix MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Part 1: the usual test is blind -/

omit [DecidableEq n] in
/-- **Clock-rate highway.**  Flat slices, no shift, ANY lapse: the Eulerian energy density is
exactly zero.  Light in a region with `N = 10` covers ground ten times as fast as outside, and
this test sees nothing. -/
theorem highway_density {κ : ℝ} (hκ : κ ≠ 0) (N ρ : Space n → ℝ)
    (hρ : IsEulerianDensity κ (fun _ => 0) N (fun _ => 0) ρ) (x : Space n) : ρ x = 0 := by
  have h := hρ x
  simp [hamiltonian, extrinsicCurvature] at h
  tauto

/-- **Any bubble at any speed can have positive Eulerian energy density everywhere.**  `A` is the
shift gradient in an orthonormal frame, arbitrary but zero outside a bounded region; `R > 0` is the
curvature of a space filled with ordinary matter, however thin.  It is enough to run clocks fast
where the shift varies. -/
theorem any_bubble_positive {A : Space n → Matrix n n ℝ} (hA : Continuous A)
    (hs : HasCompactSupport A) {R : Space n → ℝ} (hR : Continuous R) (hpos : ∀ x, 0 < R x) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : Space n → ℝ, (∀ x, A x ≠ 0 → M ≤ N x) →
      ∀ x, 0 < hamiltonian (R x) (extrinsicCurvature (N x) (A x)) := by
  set c : Space n → ℝ := fun x => |J (A x) - 1 / 2 * curlSq (A x)| / R x
  have hc : Continuous c := by
    have : Continuous fun x => J (A x) - 1 / 2 * curlSq (A x) := by unfold J curlSq; fun_prop
    exact this.abs.div hR fun x => (hpos x).ne'
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 (C + 1), le_max_left _ _, fun N hN x => ?_⟩
  rw [hamiltonian_extrinsicCurvature]
  by_cases hx : A x = 0
  · simpa [hx, curlSq] using hpos x
  · have hM := hN x hx
    have h1 : 1 ≤ N x := (le_max_left _ _).trans hM
    have h2 : C + 1 ≤ N x := (le_max_right _ _).trans hM
    have h3 : c x ≤ C := (le_abs_self _).trans (hC x (subset_tsupport _ hx))
    have h4 : |J (A x) - 1 / 2 * curlSq (A x)| ≤ C * R x := (div_le_iff₀ (hpos x)).mp h3
    have h5 : N x ≤ N x ^ 2 := by nlinarith
    have h6 := neg_abs_le (J (A x) - 1 / 2 * curlSq (A x))
    have h7 : 0 < N x ^ 2 := by positivity
    have e : R x + 1 / N x ^ 2 * (trace (A x) ^ 2 - trace (A x * A x))
        - 1 / (2 * N x ^ 2) * curlSq (A x)
        = (R x * N x ^ 2 + (J (A x) - 1 / 2 * curlSq (A x))) / N x ^ 2 := by
      unfold J; field_simp; ring
    rw [e]
    refine div_pos ?_ h7
    have h8 : (C + 1) * R x ≤ N x ^ 2 * R x :=
      mul_le_mul_of_nonneg_right (h2.trans h5) (hpos x).le
    nlinarith [hpos x]

/-! ## Part 2: light rays see the bubble -/

/-- The spatial gradient `∂ᵢβⱼ` of a shift that may also depend on time. -/
noncomputable def grad (B : n → Space (Option n) → ℝ) (x : Space (Option n)) : Matrix n n ℝ :=
  Matrix.of fun i j => pd (some i) (B j) x

/-- The divergence of the shift. -/
noncomputable def expan (B : n → Space (Option n) → ℝ) (x : Space (Option n)) : ℝ :=
  ∑ i, pd (some i) (B i) x

/-- What light rays see, added over the rays `u ± eᵢ` through a point and halved: Einstein's
equation makes this `κ ∑ᵢ (ρ + Tᵢᵢ)`.  Flat slices, unit lapse, `d` space dimensions.
The bracket is the curvature that focuses the observers.  Checked symbolically in `d = 3`
against the full Einstein tensor; not derived in Lean. -/
noncomputable def lightSum (B : n → Space (Option n) → ℝ) (x : Space (Option n)) : ℝ :=
  hamiltonian 0 (extrinsicCurvature 1 (grad B x)) + (Fintype.card n - 1) *
    (pd none (expan B) x - ∑ i, B i x * pd (some i) (expan B) x
      - trace (extrinsicCurvature 1 (grad B x) * (extrinsicCurvature 1 (grad B x))ᵀ))

variable {B : n → Space (Option n) → ℝ}

theorem contDiff_expan (hB : ∀ i, ContDiff ℝ 2 (B i)) : ContDiff ℝ 1 (expan B) := by
  unfold expan
  exact ContDiff.sum fun i _ => contDiff_pd (hB i) (some i)

theorem hasCompactSupport_expan (hs : ∀ i, HasCompactSupport (B i)) :
    HasCompactSupport (expan B) := by
  have hc : IsCompact (⋃ j, tsupport (B j)) := isCompact_iUnion fun j => hs j
  refine HasCompactSupport.intro hc fun x hx => Finset.sum_eq_zero fun i _ => ?_
  have hj : x ∉ tsupport (B i) := fun h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
  have := fderiv_of_notMem_tsupport (𝕜 := ℝ) hj
  simp [pd, this]

/-- The light-ray sum, sorted into a divergence part, a curl part and a transport part. -/
theorem lightSum_eq (hB : ∀ i, ContDiff ℝ 2 (B i)) (x : Space (Option n)) :
    lightSum B x = Fintype.card n * J (grad B x)
      - Fintype.card n / 2 * curlSq (grad B x)
      + (Fintype.card n - 1) * (pd none (expan B) x
        - ∑ i, pd (some i) (fun y => B i y * expan B y) x) := by
  have h1 : ∑ i, pd (some i) (fun y => B i y * expan B y) x
      = ∑ i, B i x * pd (some i) (expan B) x + expan B x ^ 2 := by
    simp only [fun i => pd_mul ((hB i).of_le one_le_two) (contDiff_expan hB) (some i) x,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sq]; rfl
  have h2 : trace (extrinsicCurvature 1 (grad B x) * (extrinsicCurvature 1 (grad B x))ᵀ)
      = expan B x ^ 2 - J (grad B x) + 1 / 2 * curlSq (grad B x) := by
    have a := hamiltonian_flat_unit (grad B x)
    have b : trace (extrinsicCurvature 1 (grad B x)) = expan B x := by
      simp [extrinsicCurvature, expan, trace, grad]; ring_nf
    rw [hamiltonian, b] at a
    unfold J
    linarith
  rw [lightSum, hamiltonian_flat_unit, h1, h2]
  unfold J
  ring

/-- The light-ray sum against ANY `C²` weight on space and time. -/
theorem integral_weight_lightSum (hB : ∀ i, ContDiff ℝ 2 (B i))
    (hs : ∀ i, HasCompactSupport (B i)) {w : Space (Option n) → ℝ} (hw : ContDiff ℝ 2 w) :
    ∫ x, w x * lightSum B x = Fintype.card n * (∫ x, w x * J (grad B x))
      - Fintype.card n / 2 * (∫ x, w x * curlSq (grad B x))
      + (Fintype.card n - 1) * (-(∫ x, expan B x * pd none w x)
        + ∑ i, ∫ x, B i x * expan B x * pd (some i) w x) := by
  have hw1 := hw.of_le one_le_two
  have hθ := contDiff_expan hB
  have hθs := hasCompactSupport_expan hs
  have hθc := hθ.continuous
  have hwc := hw.continuous
  have hp : ∀ i, ContDiff ℝ 1 fun y => B i y * expan B y := fun i =>
    ((hB i).of_le one_le_two).mul hθ
  have hps : ∀ i, HasCompactSupport fun y => B i y * expan B y := fun i => (hs i).mul_right
  have hg : Continuous (grad B) := continuous_matrix fun i j => (contDiff_pd (hB j) _).continuous
  have hgs : HasCompactSupport (grad B) := by
    have hc : IsCompact (⋃ j, tsupport (B j)) := isCompact_iUnion fun j => hs j
    refine HasCompactSupport.intro hc fun x hx => ?_
    ext i j
    have hj : x ∉ tsupport (B j) := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
    have := fderiv_of_notMem_tsupport (𝕜 := ℝ) hj
    simp [grad, pd, this]
  have i1 : Integrable fun x => w x * J (grad B x) :=
    (by unfold J; fun_prop : Continuous _).integrable_of_hasCompactSupport
      (.mul_left (hgs.comp_left (g := J) (by simp [J])))
  have i2 : Integrable fun x => w x * curlSq (grad B x) :=
    (by unfold curlSq; fun_prop : Continuous _).integrable_of_hasCompactSupport
      (.mul_left (hgs.comp_left (g := curlSq) (by simp [curlSq])))
  have i3 : Integrable fun x => pd none (expan B) x * w x :=
    ((continuous_pd hθ _).mul hwc).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hθs _).mul_right
  have i4 : ∀ i ∈ Finset.univ, Integrable fun x =>
      pd (some i) (fun y => B i y * expan B y) x * w x := fun i _ =>
    ((continuous_pd (hp i) _).mul hwc).integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hps i) _).mul_right
  have e3 := integral_mul_pd hθ hθs hw1 none
  have e4 : ∀ i, _ := fun i => integral_mul_pd (hp i) (hps i) hw1 (some i)
  have i5 := integrable_finsetSum _ i4
  have j1 := i1.const_mul (Fintype.card n : ℝ)
  have j2 := i2.const_mul (Fintype.card n / 2 : ℝ)
  have j3 : Integrable fun x => (Fintype.card n - 1 : ℝ) * (pd none (expan B) x * w x
      - ∑ i, pd (some i) (fun y => B i y * expan B y) x * w x) := (i3.sub i5).const_mul _
  have j12 : Integrable fun x => (Fintype.card n : ℝ) * (w x * J (grad B x))
      - (Fintype.card n / 2 : ℝ) * (w x * curlSq (grad B x)) := j1.sub j2
  have split : ∫ x, w x * lightSum B x = ∫ x, ((Fintype.card n : ℝ) * (w x * J (grad B x))
      - (Fintype.card n / 2 : ℝ) * (w x * curlSq (grad B x))
      + (Fintype.card n - 1 : ℝ) * (pd none (expan B) x * w x
        - ∑ i, pd (some i) (fun y => B i y * expan B y) x * w x)) :=
    integral_congr_ae (.of_forall fun x => by
      simp only [lightSum_eq hB, ← Finset.sum_mul]; ring)
  rw [split, integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub i3 i5, integral_finsetSum _ i4, e3]
  simp only [e4, Finset.sum_neg_distrib]
  ring

/-- The shift with a time component added, equal to zero. -/
def pad (B : n → Space (Option n) → ℝ) (x : Space (Option n)) : Option n → ℝ
  | none => 0
  | some i => B i x

/-- Squared distance from the spatial origin, ignoring time. -/
def srsq (x : Space (Option n)) : ℝ := ∑ k : n, x (some k) * x (some k)

theorem contDiff_coord {m : Type*} [Fintype m] (k : m) : ContDiff ℝ 2 fun y : Space m => y k :=
  (EuclideanSpace.proj k : Space m →L[ℝ] ℝ).contDiff

omit [DecidableEq n] in
theorem contDiff_srsq : ContDiff ℝ 2 (srsq : Space (Option n) → ℝ) := by
  unfold srsq
  exact ContDiff.sum fun k _ => (contDiff_coord (some k)).mul (contDiff_coord (some k))

omit [DecidableEq n] in
theorem pd_sum {m : Type*} [Fintype m] [DecidableEq m] {F : n → Space m → ℝ}
    (hF : ∀ k, ContDiff ℝ 1 (F k)) (a : m) (x : Space m) :
    pd a (fun y => ∑ k, F k y) x = ∑ k, pd a (F k) x := by
  simp only [pd]
  rw [fderiv_fun_sum fun k _ => (hF k).differentiable one_ne_zero x]
  simp

theorem pd_srsq_none : pd none (srsq : Space (Option n) → ℝ) = fun _ => 0 := by
  funext x
  have h1 := fun k : n => (contDiff_coord (some k)).of_le (m := 1) one_le_two
  unfold srsq
  rw [pd_sum fun k => (h1 k).mul (h1 k)]
  exact Finset.sum_eq_zero fun k _ => by rw [pd_mul (h1 k) (h1 k), pd_coord]; simp

theorem pd_srsq_some (i : n) :
    pd (some i) (srsq : Space (Option n) → ℝ) = fun x => 2 * x (some i) := by
  funext x
  have h1 := fun k : n => (contDiff_coord (some k)).of_le (m := 1) one_le_two
  unfold srsq
  rw [pd_sum fun k => (h1 k).mul (h1 k)]
  simp only [fun k => pd_mul (h1 k) (h1 k), pd_coord, Option.some.injEq]
  simp [Finset.sum_add_distrib]; ring

theorem pd_pd_srsq (j i : n) (x : Space (Option n)) :
    pd (some j) (pd (some i) (srsq : Space (Option n) → ℝ)) x = if i = j then 2 else 0 := by
  rw [pd_srsq_some, pd_mul contDiff_const ((contDiff_coord (some i)).of_le one_le_two), pd_coord]
  have : pd (some j) (fun _ : Space (Option n) => (2 : ℝ)) x = 0 := by simp [pd]
  rw [this]; by_cases h : i = j <;> simp [h]

theorem pd_zero {m : Type*} [Fintype m] [DecidableEq m] (i : m) (c : ℝ) :
    pd i (fun _ : Space m => c) = fun _ => 0 := by funext x; simp [pd]

section Pad
variable (hB : ∀ i, ContDiff ℝ 2 (B i)) (hs : ∀ i, HasCompactSupport (B i))
include hB hs

/-- Weight `1`: the divergence part integrates to zero over space and time. -/
theorem integral_J_grad : ∫ x, J (grad B x) = 0 := by
  have h := master_identity (φ := fun _ => 1) (b := pad B) contDiff_const
    (fun i => by cases i with | none => exact contDiff_const | some i => exact hB i)
    (fun i => by cases i with | none => exact HasCompactSupport.zero | some i => exact hs i)
  rw [← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [Fintype.sum_option, pad, pd_zero, J_eq_sum, grad]

/-- Weight `|x|²`, for a shift with no curl. -/
theorem integral_srsq_J (hsym : ∀ i j x, pd (some i) (B j) x = pd (some j) (B i) x) :
    (∫ x, srsq x * J (grad B x))
      = -(2 * (Fintype.card n - 1) * ∫ x, bsq (fun i => B i x)) := by
  have h := master_identity (φ := srsq) (b := pad B) contDiff_srsq
    (fun i => by cases i with | none => exact contDiff_const | some i => exact hB i)
    (fun i => by cases i with | none => exact HasCompactSupport.zero | some i => exact hs i)
  have hg : Continuous (grad B) := continuous_matrix fun i j => (contDiff_pd (hB j) _).continuous
  have hBc := fun i => (hB i).continuous
  have hb : Integrable fun x => bsq (fun i => B i x) := by
    unfold bsq
    exact integrable_finsetSum _ fun j _ =>
      ((hBc j).mul (hBc j)).integrable_of_hasCompactSupport (hs j).mul_right
  have hj : Integrable fun x => srsq x * J (grad B x) := by
    simp only [J_eq_sum, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have := (contDiff_srsq (n := n)).continuous
    have c1 := fun a b => (contDiff_pd (hB b) (some a)).continuous
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [grad, Matrix.of_apply]
      have := c1 i i; have := c1 j j; have := c1 j i; have := c1 i j
      fun_prop
    · exact .mul_left (.sub (hasCompactSupport_pd (hs i) (some i)).mul_right
        (hasCompactSupport_pd (hs i) (some j)).mul_right)
  have e : ∫ x, (srsq x * J (grad B x) + 2 * (Fintype.card n - 1) * bsq (fun i => B i x)) = 0 := by
    rw [← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h1 : ∑ _i : n, ∑ j, (2 : ℝ) * (B j x * B j x)
        = 2 * Fintype.card n * bsq (fun i => B i x) := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bsq]; ring
    have h2 : ∑ i, ∑ j, (if i = j then (2 : ℝ) else 0) * (B i x * B j x)
        = 2 * bsq (fun i => B i x) := by simp [ite_mul, bsq, Finset.mul_sum]
    have h3 : ∀ i j, pd (some j) (B i) x - pd (some i) (B j) x = 0 := fun i j => by
      rw [hsym j i x, sub_self]
    simp only [Fintype.sum_option, pad, pd_zero, pd_srsq_none, pd_pd_srsq, h3]
    have h4 : ∑ i, ∑ j, srsq x * (pd (some i) (fun y => B i y) x * pd (some j) (fun y => B j y) x
        - pd (some j) (fun y => B i y) x * pd (some i) (fun y => B j y) x)
        = srsq x * J (grad B x) := by
      rw [J_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
    simp only [ite_true, mul_zero, zero_mul, sub_zero, add_zero, zero_add, Finset.sum_const_zero,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2] at h4 ⊢
    linarith
  rw [integral_add hj (hb.const_mul _), integral_const_mul] at e
  linarith

/-- The transport part with weight `|x|²`, for a shift with no curl. -/
theorem integral_transport (hsym : ∀ i j x, pd (some i) (B j) x = pd (some j) (B i) x) :
    (∑ i, ∫ x, B i x * expan B x * (2 * x (some i)))
      = (Fintype.card n - 2) * ∫ x, bsq (fun i => B i x) := by
  have h1 := fun i => (hB i).of_le (m := 1) one_le_two
  have hBc := fun i => (hB i).continuous
  have hd := fun i j => (contDiff_pd (hB j) (some i)).continuous
  have hx := fun k : n => (contDiff_coord (some k)).of_le (m := 1) one_le_two
  have hxc := fun k : n => (hx k).continuous
  have isq : ∀ i, Integrable fun x => B i x * B i x := fun i =>
    ((hBc i).mul (hBc i)).integrable_of_hasCompactSupport (hs i).mul_right
  -- `∫ xⱼ bᵢ ∂ⱼbᵢ = -½ ∫ bᵢ²`
  have a1 : ∀ i j, ∫ x, B i x * (x (some j) * pd (some j) (B i) x)
      = -(1 / 2) * ∫ x, B i x * B i x := fun i j => by
    have e := integral_mul_pd (h1 i) (hs i) ((hx j).mul (h1 i)) (some j)
    have it : Integrable fun x => B i x * (x (some j) * pd (some j) (B i) x) :=
      ((hBc i).mul ((hxc j).mul (hd j i))).integrable_of_hasCompactSupport (hs i).mul_right
    have e' : ∫ x, B i x * pd (some j) (fun y => y (some j) * B i y) x
        = (∫ x, B i x * (x (some j) * pd (some j) (B i) x)) + ∫ x, B i x * B i x := by
      rw [← integral_add it (isq i)]
      exact integral_congr_ae (.of_forall fun x => by
        simp only [pd_mul (hx j) (h1 i), pd_coord, ite_true]; ring)
    have e'' : ∫ x, pd (some j) (B i) x * (x (some j) * B i x)
        = ∫ x, B i x * (x (some j) * pd (some j) (B i) x) :=
      integral_congr_ae (.of_forall fun x => by ring)
    rw [e', e''] at e
    linarith
  -- `∫ xⱼ bⱼ ∂ᵢbᵢ`
  have a2 : ∀ i j, ∫ x, pd (some i) (B i) x * (x (some j) * B j x)
      = -((if j = i then ∫ x, B i x * B i x else 0) - 1 / 2 * ∫ x, B i x * B i x) := fun i j => by
    rw [integral_mul_pd (h1 i) (hs i) ((hx j).mul (h1 j)) (some i)]
    congr 1
    have it : Integrable fun x => B i x * (x (some j) * pd (some j) (B i) x) :=
      ((hBc i).mul ((hxc j).mul (hd j i))).integrable_of_hasCompactSupport (hs i).mul_right
    by_cases hij : j = i
    · subst hij
      have : ∫ x, B j x * pd (some j) (fun y => y (some j) * B j y) x
          = (∫ x, B j x * (x (some j) * pd (some j) (B j) x)) + ∫ x, B j x * B j x := by
        rw [← integral_add it (isq j)]
        exact integral_congr_ae (.of_forall fun x => by
          simp only [pd_mul (hx j) (h1 j), pd_coord, ite_true]; ring)
      rw [this, a1]; simp; ring
    · have : ∫ x, B i x * pd (some i) (fun y => y (some j) * B j y) x
          = ∫ x, B i x * (x (some j) * pd (some j) (B i) x) :=
        integral_congr_ae (.of_forall fun x => by
          simp [pd_mul (hx j) (h1 j), pd_coord, hij, hsym i j x])
      rw [this, a1]; simp [hij]
  have a3 : ∀ j, ∫ x, B j x * expan B x * (2 * x (some j))
      = 2 * ∑ i, ∫ x, pd (some i) (B i) x * (x (some j) * B j x) := fun j => by
    have it : ∀ i ∈ Finset.univ, Integrable fun x : Space (Option n) =>
        pd (some i) (B i) x * (x (some j) * B j x) := fun i _ =>
      ((hd i i).mul ((hxc j).mul (hBc j))).integrable_of_hasCompactSupport
        (hasCompactSupport_pd (hs i) _).mul_right
    rw [← integral_finsetSum _ it, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [expan, ← Finset.sum_mul]; ring)
  have a4 : ∫ x, bsq (fun i => B i x) = ∑ i, ∫ x, B i x * B i x := by
    unfold bsq; exact integral_finsetSum _ fun i _ => isq i
  simp only [a3, a2, a4, ← Finset.mul_sum, neg_sub, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **No light ray sees negative energy, no bubble.**  Flat slices, unit lapse, two or more space
dimensions, and ANY `C²` shift that starts, stops and stays in a bounded region.  It may turn,
speed up and change shape meanwhile.  If the light-ray sum is nowhere negative, the shift is zero.

This assumes less about matter than `0 ≤ ρ`. -/
theorem shift_eq_zero_of_lightSum_nonneg (hn : 2 ≤ Fintype.card n)
    (hpos : ∀ x, 0 ≤ lightSum B x) (i : n) (x : Space (Option n)) : B i x = 0 := by
  have hn' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hg : Continuous (grad B) := continuous_matrix fun i j => (contDiff_pd (hB j) _).continuous
  have hBc := fun i => (hB i).continuous
  have hθ := contDiff_expan hB
  have hcurl : Continuous fun x => curlSq (grad B x) := by unfold curlSq; fun_prop
  have hSc : Continuous (lightSum B) := by
    have := fun a => continuous_pd hθ a
    unfold lightSum hamiltonian extrinsicCurvature; fun_prop
  have hK : IsCompact (⋃ j, tsupport (B j)) := isCompact_iUnion fun j => hs j
  have hz : ∀ x, x ∉ (⋃ j, tsupport (B j)) → grad B x = 0 := fun x hx => by
    ext i j
    have hj : x ∉ tsupport (B j) := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
    have := fderiv_of_notMem_tsupport (𝕜 := ℝ) hj
    simp [grad, pd, this]
  have hcs : HasCompactSupport fun x => curlSq (grad B x) :=
    HasCompactSupport.intro hK fun x hx => by simp [hz x hx, curlSq]
  have hSs : HasCompactSupport (lightSum B) := by
    refine HasCompactSupport.intro (hK.union (hasCompactSupport_expan hs)) fun x hx => ?_
    have h1 := hz x fun h => hx (Or.inl h)
    have h2 : x ∉ tsupport (expan B) := fun h => hx (Or.inr h)
    have h3 := fderiv_of_notMem_tsupport (𝕜 := ℝ) h2
    simp [lightSum, h1, pd, h3, hamiltonian, extrinsicCurvature]
  -- weight `1`: no light-ray energy at all, and no curl
  have w1 := integral_weight_lightSum hB hs (w := fun _ => 1) contDiff_const
  simp only [one_mul, integral_J_grad hB hs, pd_zero, mul_zero, integral_zero,
    Finset.sum_const_zero, neg_zero, add_zero, zero_sub] at w1
  have c0 : 0 ≤ ∫ x, curlSq (grad B x) := integral_nonneg fun x => curlSq_nonneg _
  have s0 : 0 ≤ ∫ x, lightSum B x := integral_nonneg hpos
  have hcz : ∫ x, curlSq (grad B x) = 0 := by nlinarith
  have hsz : ∫ x, lightSum B x = 0 := by rw [w1, hcz]; ring
  have hS : lightSum B = 0 := (hSc.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hpos (hSc.integrable_of_hasCompactSupport hSs)).mp hsz)
  have hC : (fun x => curlSq (grad B x)) = 0 := (hcurl.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun x => curlSq_nonneg _)
      (hcurl.integrable_of_hasCompactSupport hcs)).mp hcz)
  have hsym : ∀ i j x, pd (some i) (B j) x = pd (some j) (B i) x := fun i j x => by
    have h := curlSq_eq_sum (grad B x)
    rw [show curlSq (grad B x) = 0 from congrFun hC x, mul_zero] at h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).mp h.symm i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h2 j
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  -- weight `|x|²`: no shift
  have w2 := integral_weight_lightSum hB hs (w := srsq) contDiff_srsq
  simp only [hS, show ∀ x, curlSq (grad B x) = 0 from congrFun hC, Pi.zero_apply, mul_zero,
    integral_zero, pd_srsq_none, pd_srsq_some, integral_srsq_J hB hs hsym,
    integral_transport hB hs hsym] at w2
  have b0 : 0 ≤ ∫ x, bsq (fun i => B i x) :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have bz : ∫ x, bsq (fun i => B i x) = 0 := by
    have : (Fintype.card n - 1 : ℝ) * (Fintype.card n + 2) * ∫ x, bsq (fun i => B i x) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by nlinarith)
    · exact h
  have bc : Continuous fun x => bsq (fun i => B i x) := by unfold bsq; fun_prop
  have bs : HasCompactSupport fun x => bsq (fun i => B i x) :=
    HasCompactSupport.intro hK fun x hx => Finset.sum_eq_zero fun j _ => by
      have : B j x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
      simp [this]
  have hb : (fun x => bsq (fun i => B i x)) = 0 := (bc.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (bc.integrable_of_hasCompactSupport bs)).mp bz)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (B j x)).mp
    (congrFun hb x) i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp this

end Pad

end Warp
