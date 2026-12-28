import Warp.Geometry
import Warp.Master
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# What the master identity gives

* weight `1`: Theorem 2;
* weight `|x|²`: a minimum amount of negative energy for every shift, and so the zero-shift theorem.

`J A = (tr A)² - tr(A²)` is the part of the energy density that is a divergence.
-/

open Matrix MeasureTheory

namespace Warp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The divergence part of the energy density. -/
def J (A : Matrix n n ℝ) : ℝ := (trace A) ^ 2 - trace (A * A)

omit [DecidableEq n] in
theorem J_eq_sum (A : Matrix n n ℝ) : J A = ∑ i, ∑ j, (A i i * A j j - A j i * A i j) := by
  change (∑ i, A i i) ^ 2 - ∑ i, ∑ j, A i j * A j i = _
  simp only [sq, Finset.sum_mul_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq n] in
theorem curlSq_eq_sum (A : Matrix n n ℝ) : 2 * curlSq A = ∑ i, ∑ j, (A i j - A j i) ^ 2 := by
  rw [curlSq, trace_mul_transpose_self]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, ← sq]
  ring

theorem gradient_eq_pd {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hA : HasShiftGradient β A) (x : Space n) (i j : n) :
    A x i j = pd i (fun y => β y j) x :=
  (hA x i j).unique (((hβ j).differentiable two_ne_zero x).hasFDerivAt.hasLineDerivAt _)

/-- The master identity in terms of the shift gradient `A`. -/
theorem master_shift {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ} {φ : Space n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j)
    (hs : ∀ j, HasCompactSupport fun x => β x j) (hA : HasShiftGradient β A) :
    ∫ x, (φ x * J (A x) + ∑ i, ∑ j, (pd i (pd i φ) x * (β x j * β x j)
      - pd j (pd i φ) x * (β x i * β x j) - 2 * (pd i φ x * β x j * (A x j i - A x i j)))) = 0 := by
  rw [← master_identity hφ hβ hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [J_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, gradient_eq_pd hβ hA]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section Regularity

variable {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}

theorem continuous_gradient (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hA : HasShiftGradient β A) :
    Continuous A := by
  refine continuous_matrix fun i j => ?_
  simp only [gradient_eq_pd hβ hA]
  exact (contDiff_pd (hβ j) i).continuous

theorem gradient_hasCompactSupport (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j)
    (hs : ∀ j, HasCompactSupport fun x => β x j) (hA : HasShiftGradient β A) :
    HasCompactSupport A := by
  have hc : IsCompact (⋃ j, tsupport fun x => β x j) := isCompact_iUnion fun j => hs j
  refine HasCompactSupport.intro hc fun x hx => ?_
  ext i j
  rw [gradient_eq_pd hβ hA]
  have hj : x ∉ tsupport fun x => β x j := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
  have := fderiv_of_notMem_tsupport (𝕜 := ℝ) hj
  simp [pd, this]

end Regularity

/-- **Theorem 2**, proved: the master identity with weight `1`. -/
theorem integral_J_eq_zero {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hs : ∀ j, HasCompactSupport fun x => β x j)
    (hA : HasShiftGradient β A) : ∫ x, J (A x) = 0 := by
  have h := master_shift (φ := fun _ => 1) contDiff_const hβ hs hA
  have h0 : ∀ (i : n) (c : ℝ), pd i (fun _ : Space n => c) = fun _ => 0 := by
    intro i c; funext x; simp [pd]
  simpa [h0] using h

/-! ## Weight `|x|²` -/

/-- The squared distance from the origin. -/
def rsq (x : Space n) : ℝ := ∑ k, x k * x k

/-- The squared length of the shift. -/
def bsq (b : n → ℝ) : ℝ := ∑ j, b j * b j

/-- The term coupling position, shift and curl. -/
def twist (x b : n → ℝ) (A : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, x i * b j * (A j i - A i j)

omit [DecidableEq n] in
theorem rsq_eq_norm_sq (x : Space n) : rsq x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rsq, sq]

omit [DecidableEq n] in
theorem contDiff_rsq : ContDiff ℝ 2 (rsq : Space n → ℝ) := by
  have : (rsq : Space n → ℝ) = fun x => ‖x‖ ^ 2 := funext rsq_eq_norm_sq
  rw [this]; exact contDiff_norm_sq ℝ

theorem pd_coord (i k : n) (x : Space n) :
    pd i (fun y : Space n => y k) x = if k = i then 1 else 0 := by
  have h : HasFDerivAt (fun y : Space n => y k) (EuclideanSpace.proj k : Space n →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : Space n →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv]
  simp

theorem pd_rsq (i : n) : pd i (rsq : Space n → ℝ) = fun x => 2 * x i := by
  funext x
  have : (rsq : Space n → ℝ) = fun x => ‖x‖ ^ 2 := funext rsq_eq_norm_sq
  rw [pd, this, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [EuclideanSpace.inner_single_right]

theorem pd_pd_rsq (j i : n) (x : Space n) :
    pd j (pd i (rsq : Space n → ℝ)) x = if i = j then 2 else 0 := by
  rw [pd_rsq]
  have hc : ContDiff ℝ 1 fun y : Space n => y i :=
    (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff
  rw [pd_mul contDiff_const hc, pd_coord]
  have : pd j (fun _ : Space n => (2 : ℝ)) x = 0 := by simp [pd]
  rw [this]; split_ifs <;> simp

/-- The master identity with weight `|x|²`, tidied up. -/
theorem master_rsq {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ}
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hs : ∀ j, HasCompactSupport fun x => β x j)
    (hA : HasShiftGradient β A) :
    ∫ x, (rsq x * J (A x) + 2 * (Fintype.card n - 1) * bsq (β x) - 4 * twist x (β x) (A x))
      = 0 := by
  rw [← master_shift contDiff_rsq hβ hs hA]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pd_pd_rsq]
  simp only [pd_rsq, ite_true, Finset.sum_sub_distrib]
  have h1 : ∑ _i : n, ∑ j, (2 : ℝ) * (β x j * β x j) = 2 * Fintype.card n * bsq (β x) := by
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bsq]; ring
  have h2 : ∑ i, ∑ j, (if i = j then (2 : ℝ) else 0) * (β x i * β x j) = 2 * bsq (β x) := by
    simp [ite_mul, bsq, Finset.mul_sum]
  have h3 : ∑ i, ∑ j, 2 * (2 * x i * β x j * (A x j i - A x i j)) = 4 * twist x (β x) (A x) := by
    simp only [twist, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]; ring

omit [DecidableEq n] in
/-- `twist² ≤ |x|² |b|² |curl|²`. -/
theorem twist_sq_le (x b : n → ℝ) (A : Matrix n n ℝ) :
    twist x b A ^ 2 ≤ (∑ k, x k * x k) * bsq b * curlSq A := by
  set m : n × n → ℝ := fun p => x p.1 * b p.2 - x p.2 * b p.1
  set w : n × n → ℝ := fun p => A p.2 p.1 - A p.1 p.2
  have e0 : 2 * twist x b A = ∑ p, m p * w p := by
    rw [Fintype.sum_prod_type]
    have : twist x b A = ∑ i, ∑ j, x j * b i * (A i j - A j i) := Finset.sum_comm
    rw [two_mul]
    nth_rw 2 [this]
    simp only [twist, ← Finset.sum_add_distrib, m, w]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∑ p, w p ^ 2 = 2 * curlSq A := by
    rw [Fintype.sum_prod_type, curlSq_eq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  have e2 : ∑ p, m p ^ 2 = 2 * ((∑ k, x k * x k) * bsq b) - 2 * (∑ k, x k * b k) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have a1 : (∑ k, x k * x k) * bsq b = ∑ i, ∑ j, x i * x i * (b j * b j) := by
      rw [bsq, Finset.sum_mul_sum]
    have a2 : (∑ k, x k * x k) * bsq b = ∑ i, ∑ j, x j * x j * (b i * b i) := by
      rw [a1]; exact Finset.sum_comm
    have a3 : (∑ k, x k * b k) ^ 2 = ∑ i, ∑ j, x i * b i * (x j * b j) := by
      rw [sq, Finset.sum_mul_sum]
    have : 2 * ((∑ k, x k * x k) * bsq b) = (∑ i, ∑ j, x i * x i * (b j * b j))
        + ∑ i, ∑ j, x j * x j * (b i * b i) := by rw [← a1, ← a2]; ring
    rw [this, a3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, m]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ m w
  rw [← e0, e1, e2] at cs
  nlinarith [mul_nonneg (sq_nonneg (∑ k, x k * b k)) (curlSq_nonneg A)]

omit [DecidableEq n] in
/-- Arithmetic-geometric mean, for any `ε > 0`. -/
theorem twist_le (x : Space n) (b : n → ℝ) (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    2 * twist x b A ≤ ε * bsq b + rsq x * curlSq A / ε := by
  have hb : 0 ≤ bsq b := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hx : 0 ≤ rsq x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hc := curlSq_nonneg A
  have h := twist_sq_le x b A
  have hw : 0 ≤ rsq x * curlSq A / ε := by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have : ε * bsq b * (rsq x * curlSq A / ε) = rsq x * bsq b * curlSq A := by field_simp
  change twist x b A ^ 2 ≤ rsq x * bsq b * curlSq A at h
  nlinarith [sq_nonneg (ε * bsq b - rsq x * curlSq A / ε)]

/-! ## The minimum negative energy -/

/-- The total amount of negative energy: `∫ max(-ρ, 0)`.  Positive energy elsewhere does not
offset it. -/
noncomputable def negativeEnergy (ρ : Space n → ℝ) : ℝ := ∫ x, max (-ρ x) 0

/-- **Minimum negative energy, any dimension.**  Flat slices, unit lapse, ANY `C²` shift that is
zero outside a ball of radius `r`.  `ε` is free; pick it at the end. -/
theorem negativeEnergy_bound {κ : ℝ} (hκ : 0 < κ) {β : Space n → n → ℝ}
    {A : Space n → Matrix n n ℝ} {ρ : Space n → ℝ} {r ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 4)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hout : ∀ x, r < ‖x‖ → ∀ j, β x j = 0)
    (hA : HasShiftGradient β A) (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ) :
    ε * (Fintype.card n - 1 - ε) * ∫ x, bsq (β x) ≤ 4 * κ * r ^ 2 * negativeEnergy ρ := by
  have hs : ∀ j, HasCompactSupport fun x => β x j := fun j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : Space n) r) fun x hx =>
      hout x (by simpa using hx) j
  have hAc := continuous_gradient hβ hA
  have hAs := gradient_hasCompactSupport hβ hs hA
  have hβc : ∀ j, Continuous fun x => β x j := fun j => (hβ j).continuous
  have hJc : Continuous fun x => J (A x) := by unfold J; fun_prop
  have hCc : Continuous fun x => curlSq (A x) := by unfold curlSq; fun_prop
  have hJs : HasCompactSupport fun x => J (A x) := hAs.comp_left (g := J) (by simp [J])
  have hCs : HasCompactSupport fun x => curlSq (A x) := hAs.comp_left (g := curlSq) (by simp [curlSq])
  have hBi : Integrable fun x => bsq (β x) := by
    unfold bsq
    exact integrable_finsetSum _ fun j _ =>
      ((hβc j).mul (hβc j)).integrable_of_hasCompactSupport (hs j).mul_right
  -- the density, up to the factor `2κ`
  have hρ' : ∀ x, 2 * κ * ρ x = J (A x) - 1 / 2 * curlSq (A x) := fun x => by
    rw [hρ x, hamiltonian_flat_unit, J]
  have hρe : ρ = fun x => (J (A x) - 1 / 2 * curlSq (A x)) / (2 * κ) := by
    funext x; rw [← hρ' x]; field_simp
  have hρc : Continuous ρ := by rw [hρe]; fun_prop
  have hρs : HasCompactSupport ρ := by
    rw [hρe]
    exact hAs.comp_left (g := fun M => (J M - 1 / 2 * curlSq M) / (2 * κ)) (by simp [J, curlSq])
  have hNi : Integrable fun x => max (-ρ x) 0 :=
    (by fun_prop : Continuous fun x => max (-ρ x) 0).integrable_of_hasCompactSupport
      (hρs.comp_left (g := fun t => max (-t) 0) (by simp))
  have hJi : Integrable fun x => J (A x) := hJc.integrable_of_hasCompactSupport hJs
  -- outside the ball everything vanishes
  have hA0 : ∀ x, r < ‖x‖ → A x = 0 := by
    intro x hx
    ext i j
    rw [gradient_eq_pd hβ hA, pd]
    have : (fun y => β y j) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hout y hy j
    rw [this.fderiv_eq]; simp
  -- the pointwise inequality
  have key : ∀ x, 2 * (Fintype.card n - 1 - ε) * bsq (β x)
        - 8 * κ / ε * r ^ 2 * max (-ρ x) 0 - (4 / ε - 1) * r ^ 2 * J (A x)
      ≤ rsq x * J (A x) + 2 * (Fintype.card n - 1) * bsq (β x) - 4 * twist x (β x) (A x) := by
    intro x
    have hm0 : 0 ≤ max (-ρ x) 0 := le_max_right _ _
    have hm1 : -ρ x ≤ max (-ρ x) 0 := le_max_left _ _
    rcases lt_or_ge r ‖x‖ with hx | hx
    · have hz : ρ x = 0 := by rw [hρe]; simp [hA0 x hx, J, curlSq]
      simp [hA0 x hx, J, twist, hz, bsq, hout x hx]
    · have hr0 : 0 ≤ r := (norm_nonneg x).trans hx
      have hR : rsq x ≤ r ^ 2 := by rw [rsq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg x) hx 2
      have hR0 : 0 ≤ rsq x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have ht := twist_le x (β x) (A x) hε
      have hC := curlSq_nonneg (A x)
      have hd := hρ' x
      set c := curlSq (A x)
      set M := max (-ρ x) 0
      have hinv : 1 / 4 ≤ 1 / ε := one_div_le_one_div_of_le hε hε4
      set e := 1 / ε with he
      have e1 : rsq x * c / ε = e * (rsq x * c) := by rw [he]; ring
      have e2 : 8 * κ / ε = 8 * κ * e := by rw [he]; ring
      have e3 : 4 / ε = 4 * e := by rw [he]; ring
      rw [e1] at ht
      rw [e2, e3]
      have hJ : J (A x) = 2 * κ * ρ x + 1 / 2 * c := by linarith
      have hM : -(2 * κ * M) ≤ 2 * κ * ρ x := by nlinarith
      -- `c ≤ 2 J + 4 κ M`
      have p1 : 0 ≤ (r ^ 2 - rsq x) * (2 * κ * M) := by
        have := mul_nonneg hκ.le hm0; nlinarith [sub_nonneg.mpr hR]
      have p2 : 0 ≤ rsq x * (2 * κ * ρ x + 2 * κ * M) := mul_nonneg hR0 (by linarith)
      have p3 : 0 ≤ (2 * e - 1 / 2) * ((r ^ 2 - rsq x) * c) :=
        mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hR) hC)
      have p4 : 0 ≤ (4 * e - 1) * (r ^ 2 * (2 * κ * ρ x + 2 * κ * M)) :=
        mul_nonneg (by linarith) (mul_nonneg (sq_nonneg r) (by linarith))
      rw [hJ]
      nlinarith [p1, p2, p3, p4, ht]
  have hTc : Continuous fun x => rsq x * J (A x) + 2 * (Fintype.card n - 1) * bsq (β x)
      - 4 * twist x (β x) (A x) := by
    have : Continuous (rsq : Space n → ℝ) := contDiff_rsq.continuous
    unfold bsq twist
    have h2 : ∀ i j, Continuous fun x => A x i j := fun i j => hAc.matrix_elem i j
    have h3 : ∀ i, Continuous fun x : Space n => x i := fun i => by fun_prop
    fun_prop
  have hTs : HasCompactSupport fun x => rsq x * J (A x) + 2 * (Fintype.card n - 1) * bsq (β x)
      - 4 * twist x (β x) (A x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space n) r) fun x hx => by
      have hx' : r < ‖x‖ := by simpa using hx
      simp [hA0 x hx', J, twist, bsq, hout x hx']
  have mono := integral_mono (((hBi.const_mul (2 * (Fintype.card n - 1 - ε))).sub
    (hNi.const_mul (8 * κ / ε * r ^ 2))).sub (hJi.const_mul ((4 / ε - 1) * r ^ 2)))
    (hTc.integrable_of_hasCompactSupport hTs) key
  rw [master_rsq hβ hs hA] at mono
  have lhs : ∫ x, (2 * (Fintype.card n - 1 - ε) * bsq (β x)
        - 8 * κ / ε * r ^ 2 * max (-ρ x) 0 - (4 / ε - 1) * r ^ 2 * J (A x))
      = 2 * (Fintype.card n - 1 - ε) * (∫ x, bsq (β x))
        - 8 * κ / ε * r ^ 2 * negativeEnergy ρ := by
    have i1 := hBi.const_mul (2 * ((Fintype.card n : ℝ) - 1 - ε))
    have i2 := hNi.const_mul (8 * κ / ε * r ^ 2)
    have i3 := hJi.const_mul ((4 / ε - 1) * r ^ 2)
    have i12 : Integrable fun x => 2 * ((Fintype.card n : ℝ) - 1 - ε) * bsq (β x)
      - 8 * κ / ε * r ^ 2 * max (-ρ x) 0 := i1.sub i2
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_J_eq_zero hβ hs hA, negativeEnergy]
    ring
  have mono' : 2 * (Fintype.card n - 1 - ε) * (∫ x, bsq (β x))
      - 8 * κ / ε * r ^ 2 * negativeEnergy ρ ≤ 0 := lhs ▸ mono
  have := mul_le_mul_of_nonneg_left mono' hε.le
  have e4 : ε * (8 * κ / ε * r ^ 2 * negativeEnergy ρ) = 8 * κ * r ^ 2 * negativeEnergy ρ := by
    field_simp
  nlinarith

/-! ## Consequences -/

/-- **Zero-shift theorem.**  In two or more dimensions: if the energy density is nowhere
negative, there is no shift at all. -/
theorem shift_eq_zero_of_density_nonneg (hn : 2 ≤ Fintype.card n) {κ : ℝ} (hκ : 0 < κ)
    {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ} {ρ : Space n → ℝ}
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hs : ∀ j, HasCompactSupport fun x => β x j)
    (hA : HasShiftGradient β A) (hρ : IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ)
    (hpos : ∀ x, 0 ≤ ρ x) : β = 0 := by
  obtain ⟨r, hr⟩ := (isCompact_iUnion fun j => hs j).isBounded.subset_closedBall (0 : Space n)
  have hout : ∀ x, r < ‖x‖ → ∀ j, β x j = 0 := by
    intro x hx j
    by_contra h
    have : x ∈ Metric.closedBall (0 : Space n) r :=
      hr (Set.mem_iUnion.mpr ⟨j, subset_tsupport _ h⟩)
    have : ‖x‖ ≤ r := by simpa using this
    linarith
  have hb := negativeEnergy_bound hκ (ε := 1 / 2) (by norm_num) (by norm_num) hβ hout hA hρ
  have hz : negativeEnergy ρ = 0 := by simp [negativeEnergy, hpos]
  rw [hz, mul_zero] at hb
  have hn' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hnn : ∀ x, 0 ≤ bsq (β x) := fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hle : ∫ x, bsq (β x) ≤ 0 := by
    by_contra h
    have : 0 < (1 / 2 : ℝ) * (Fintype.card n - 1 - 1 / 2) := by linarith
    have := mul_pos this (not_le.mp h)
    linarith
  have hβc : ∀ j, Continuous fun x => β x j := fun j => (hβ j).continuous
  have hBc : Continuous fun x => bsq (β x) := by unfold bsq; fun_prop
  have hBs : HasCompactSupport fun x => bsq (β x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space n) r) fun x hx => by
      simp [bsq, hout x (by simpa using hx)]
  have hae := (integral_eq_zero_iff_of_nonneg hnn (hBc.integrable_of_hasCompactSupport hBs)).mp
    (le_antisymm hle (integral_nonneg hnn))
  have h0 := (hBc.ae_eq_iff_eq volume continuous_zero).mp hae
  funext x j
  have hx := congrFun h0 x
  simp only [bsq, Pi.zero_apply] at hx
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hx j
    (Finset.mem_univ j)
  exact mul_self_eq_zero.mp this

/-- The zero-shift theorem holds for every lapse that is never zero. -/
theorem shift_eq_zero_any_lapse (hn : 2 ≤ Fintype.card n) {κ : ℝ} (hκ : 0 < κ)
    {β : Space n → n → ℝ} {A : Space n → Matrix n n ℝ} {N ρ : Space n → ℝ} (hN : ∀ x, N x ≠ 0)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hs : ∀ j, HasCompactSupport fun x => β x j)
    (hA : HasShiftGradient β A) (hρ : IsEulerianDensity κ (fun _ => 0) N A ρ)
    (hpos : ∀ x, 0 ≤ ρ x) : β = 0 := by
  refine shift_eq_zero_of_density_nonneg hn hκ hβ hs hA (ρ := fun x => N x ^ 2 * ρ x) ?_
    fun x => mul_nonneg (sq_nonneg _) (hpos x)
  intro x
  have e := hρ x
  rw [hamiltonian_flat_lapse] at e
  have := hN x
  calc 2 * κ * (N x ^ 2 * ρ x) = N x ^ 2 * (2 * κ * ρ x) := by ring
    _ = _ := by rw [e]; field_simp

/-- **Minimum negative energy in three dimensions**, `κ = 8π`.  A bubble that is zero outside
radius `R` and whose shift has size at least `v` inside radius `r` needs negative energy at least
`v² r³ / (24 R²)`. -/
theorem negativeEnergy_bubble {β : Space (Fin 3) → Fin 3 → ℝ}
    {A : Space (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {ρ : Space (Fin 3) → ℝ} {r R v : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R)
    (hβ : ∀ j, ContDiff ℝ 2 fun x => β x j) (hout : ∀ x, R < ‖x‖ → ∀ j, β x j = 0)
    (hin : ∀ x, ‖x‖ ≤ r → v ^ 2 ≤ bsq (β x)) (hA : HasShiftGradient β A)
    (hρ : IsEulerianDensity (8 * Real.pi) (fun _ => 0) (fun _ => 1) A ρ) :
    v ^ 2 * r ^ 3 / (24 * R ^ 2) ≤ negativeEnergy ρ := by
  have hπ := Real.pi_pos
  have hb := negativeEnergy_bound (by positivity) one_pos (by norm_num) hβ hout hA hρ
  have hnn : ∀ x, 0 ≤ bsq (β x) := fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hβc : ∀ j, Continuous fun x => β x j := fun j => (hβ j).continuous
  have hBc : Continuous fun x => bsq (β x) := by unfold bsq; fun_prop
  have hBi : Integrable fun x => bsq (β x) := hBc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space (Fin 3)) R) fun x hx => by
      simp [bsq, hout x (by simpa using hx)])
  have hvol : (volume : Measure (Space (Fin 3))).real (Metric.closedBall 0 r)
      = 4 / 3 * Real.pi * r ^ 3 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hlow : v ^ 2 * (4 / 3 * Real.pi * r ^ 3) ≤ ∫ x, bsq (β x) := by
    calc v ^ 2 * (4 / 3 * Real.pi * r ^ 3)
        = ∫ _x in Metric.closedBall (0 : Space (Fin 3)) r, v ^ 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul]; ring
      _ ≤ ∫ x in Metric.closedBall (0 : Space (Fin 3)) r, bsq (β x) := by
          refine setIntegral_mono_on ?_ hBi.integrableOn measurableSet_closedBall
            fun x hx => hin x (by simpa using hx)
          exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
      _ ≤ _ := setIntegral_le_integral hBi (.of_forall hnn)
  norm_num at hb
  rw [div_le_iff₀ (by positivity)]
  have h1 : v ^ 2 * (4 / 3 * Real.pi * r ^ 3) ≤ 32 * Real.pi * R ^ 2 * negativeEnergy ρ := by
    linarith
  have h2 : 4 / 3 * Real.pi * (v ^ 2 * r ^ 3)
      ≤ 4 / 3 * Real.pi * (negativeEnergy ρ * (24 * R ^ 2)) := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

end Warp
