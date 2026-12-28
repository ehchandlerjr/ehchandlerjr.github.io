import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Shortcuts through an extra dimension

Our space is a sheet `y = f x` in a larger flat space `E × ℝ`.  Matter and light are stuck to the
sheet; some signal (gravity, in the usual models) can also cross the larger space, which is the side
`y ≤ f x`, glued to a mirror copy of itself.  Nothing moves faster than `1` anywhere.

Fences: the larger space is flat, the sheet is thin and does not change in time.
The link between bending and energy is Israel's junction condition.  It enters only through the
definition `rayEnergy` and is not derived here.  The idea that positive energy produces shortcuts is
Ishihara's (gr-qc/0007070), argued there locally for general sheets.
-/

namespace Warp.Sheet

/-! ## Any sheet, any dimension -/

section Detour
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The detour.**  If the midpoint of `P` and `Q` is at least `δ` away from the set `S`, then
anything confined to `S` and moving no faster than `1` needs time `T` with `T² ≥ |PQ|² + 4δ²`.
Nothing is assumed about `S`. -/
theorem detour {S : Set V} {P Q : V} {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (far : ∀ z ∈ S, δ ≤ dist z (midpoint ℝ P Q)) {γ : ℝ → V}
    (speed : ∀ s t, dist (γ s) (γ t) ≤ |s - t|) (stuck : ∀ t, γ t ∈ S)
    (start : γ 0 = P) (finish : γ T = Q) : dist P Q ^ 2 + 4 * δ ^ 2 ≤ T ^ 2 := by
  set X := γ (T / 2)
  have h1 : dist X P ≤ T / 2 := by
    have := speed (T / 2) 0
    rwa [start, sub_zero, abs_of_nonneg (by linarith)] at this
  have h2 : dist X Q ≤ T / 2 := by
    have := speed (T / 2) T
    rwa [finish, show T / 2 - T = -(T / 2) by ring, abs_neg, abs_of_nonneg (by linarith)] at this
  have h3 := far X (stuck _)
  have par := parallelogram_law_with_norm ℝ (X - P) (X - Q)
  have e1 : X - P + (X - Q) = (2 : ℝ) • (X - midpoint ℝ P Q) := by
    rw [midpoint_eq_smul_add, smul_sub, smul_smul]; norm_num; rw [two_smul]; abel
  have e2 : X - P - (X - Q) = Q - P := by abel
  rw [e1, e2, norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm Q P] at par
  norm_num at par
  have a1 : dist X P * dist X P ≤ T / 2 * (T / 2) :=
    mul_self_le_mul_self dist_nonneg h1
  have a2 : dist X Q * dist X Q ≤ T / 2 * (T / 2) :=
    mul_self_le_mul_self dist_nonneg h2
  have a3 : δ * δ ≤ dist X (midpoint ℝ P Q) * dist X (midpoint ℝ P Q) :=
    mul_self_le_mul_self hδ h3
  nlinarith

end Detour

/-! ## Sheets given by a height -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The larger space at one instant. -/
abbrev Bulk (E : Type*) := WithLp 2 (E × ℝ)

/-- The point of the sheet above `x`. -/
def lift (f : E → ℝ) (x : E) : Bulk E := WithLp.toLp 2 (x, f x)

/-- Our space. -/
def sheet (f : E → ℝ) : Set (Bulk E) := {z | z.snd = f z.fst}

/-- The part of the larger space that exists. -/
def inside (f : E → ℝ) : Set (Bulk E) := {z | z.snd ≤ f z.fst}

/-- `P` to `Q` has a **shortcut**: the straight line runs through the part that exists, and
anything confined to the sheet arrives later by at least a fixed `Δ > 0`. -/
def HasShortcut (f : E → ℝ) (P Q : Bulk E) : Prop :=
  P ∈ sheet f ∧ Q ∈ sheet f ∧ segment ℝ P Q ⊆ inside f ∧ ∃ Δ > 0, ∀ T ≥ 0, ∀ γ : ℝ → Bulk E,
    (∀ s t, dist (γ s) (γ t) ≤ |s - t|) → (∀ t, γ t ∈ sheet f) → γ 0 = P → γ T = Q →
      dist P Q + Δ ≤ T

/-- **One strict bend is enough.**  The sheet may be straight in places: if it never bends the
wrong way and lies strictly above the midpoint of `p` and `q`, there is a shortcut between them. -/
theorem shortcut_of_midpoint {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hc : Continuous f)
    {p q : E} (strict : (f p + f q) / 2 < f (midpoint ℝ p q)) :
    HasShortcut f (lift f p) (lift f q) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have := hf.2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
    simpa [inside, lift] using this
  · set m := midpoint ℝ (lift f p) (lift f q)
    have closed : IsClosed (sheet f) := by
      apply isClosed_eq
      · exact (WithLp.prod_continuous_ofLp 2 E ℝ).snd
      · exact hc.comp (WithLp.prod_continuous_ofLp 2 E ℝ).fst
    have hm : m ∉ sheet f := by
      intro h
      have e : m.snd = f m.fst := h
      simp only [m, midpoint_eq_smul_add, lift] at e strict
      simp at e strict
      linarith
    have hne : (sheet f).Nonempty := ⟨lift f p, rfl⟩
    set δ := Metric.infDist m (sheet f)
    have hδ : 0 < δ := (closed.notMem_iff_infDist_pos hne).mp hm
    set L := dist (lift f p) (lift f q)
    have hL : 0 ≤ L := dist_nonneg
    refine ⟨Real.sqrt (L ^ 2 + 4 * δ ^ 2) - L, ?_, fun T hT γ h1 h2 h3 h4 => ?_⟩
    · have : L < Real.sqrt (L ^ 2 + 4 * δ ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
      linarith
    · have h := detour hδ.le hT
        (fun z hz => by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hz) h1 h2 h3 h4
      have := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq hT] at this
      linarith

/-- **A sheet that bends the right way everywhere has shortcuts between ALL pairs of points.** -/
theorem shortcut_of_strictConcave {f : E → ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    (hc : Continuous f) {p q : E} (hpq : p ≠ q) : HasShortcut f (lift f p) (lift f q) := by
  refine shortcut_of_midpoint hf.concaveOn hc ?_
  have := hf.2 (Set.mem_univ p) (Set.mem_univ q) hpq (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [midpoint_eq_smul_add, smul_add]
  simp only [smul_eq_mul, one_div] at this
  simp only [invOf_eq_inv]
  linarith

theorem clamp_le (L s t : ℝ) : |max 0 (min s L) - max 0 (min t L)| ≤ |s - t| := by
  have h1 : |max 0 (min s L) - max 0 (min t L)| ≤ |min s L - min t L| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 := abs_min_sub_min_le_max s L t L
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  exact h1.trans h2

/-- A sheet of constant height has no shortcuts: walking straight along it is already fastest. -/
theorem no_shortcut_of_const (c : ℝ) (P Q : Bulk E) : ¬ HasShortcut (fun _ : E => c) P Q := by
  rintro ⟨hP, hQ, -, Δ, hΔ, h⟩
  rcases eq_or_ne P Q with rfl | hne
  · have := h 0 le_rfl (fun _ => P) (fun s t => by simp) (fun _ => hP) rfl rfl
    simp at this; linarith
  have hL : 0 < dist P Q := dist_pos.mpr hne
  set u : ℝ → ℝ := fun t => max 0 (min t (dist P Q))
  have hu : ∀ s t, |u s - u t| ≤ |s - t| := fun s t => clamp_le _ s t
  have hu0 : u 0 = 0 := by simp only [u]; rw [min_eq_left hL.le, max_self]
  have hu1 : u (dist P Q) = dist P Q := by simp only [u]; rw [min_self, max_eq_right hL.le]
  clear_value u
  have := h (dist P Q) hL.le (fun t => P + (u t / dist P Q) • (Q - P)) (fun s t => by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm Q P, dist_comm Q P,
        Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
      exact hu s t) (fun t => by
      have hP' : P.snd = c := hP
      have hQ' : Q.snd = c := hQ
      simp [sheet, hP', hQ'])
    (by simp [hu0]) (by simp [hu1, div_self hL.ne'])
  linarith

/-! ### A wall of matter -/

/-- A straight fold: the sheet settles to a flat half-space on each side of a wall. -/
noncomputable def fold (e x : E) : ℝ := -√(1 + inner ℝ e x ^ 2)

theorem sqrt_convex {a b s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    √(1 + (s * a + t * b) ^ 2) ≤ s * √(1 + a ^ 2) + t * √(1 + b ^ 2) := by
  have ha := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)
  have hab : 1 + a * b ≤ √(1 + a ^ 2) * √(1 + b ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - b)])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hab (mul_nonneg hs ht)
  have h2 : s = 1 - t := by linarith
  have e : (s * √(1 + a ^ 2) + t * √(1 + b ^ 2)) ^ 2 = s ^ 2 * (1 + a ^ 2) + t ^ 2 * (1 + b ^ 2)
      + 2 * (s * t * (√(1 + a ^ 2) * √(1 + b ^ 2))) := by
    rw [← ha, ← hb]; simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  rw [e]
  have : 1 + (s * a + t * b) ^ 2 = s ^ 2 * (1 + a ^ 2) + t ^ 2 * (1 + b ^ 2)
      + 2 * (s * t * (1 + a * b)) := by rw [h2]; ring
  linarith

theorem fold_concave (e : E) : ConcaveOn ℝ Set.univ (fold e) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  have := sqrt_convex (a := inner ℝ e p) (b := inner ℝ e q) ha hb hab
  simp only [fold, inner_add_right, inner_smul_right, smul_eq_mul]
  linarith

/-- **Shortcuts past a wall.**  The wall's matter fades away on both sides, yet any two points at
different depths have a shortcut. -/
theorem fold_shortcut {e p q : E} (h : inner ℝ e p ≠ inner ℝ e q) :
    HasShortcut (fold e) (lift (fold e) p) (lift (fold e) q) := by
  refine shortcut_of_midpoint (fold_concave e) (by unfold fold; fun_prop) ?_
  set a := inner ℝ e p
  set b := inner ℝ e q
  have hm : inner ℝ e (midpoint ℝ p q) = (a + b) / 2 := by
    rw [midpoint_eq_smul_add, inner_smul_right, inner_add_right, invOf_eq_inv]; ring
  change (-√(1 + a ^ 2) + -√(1 + b ^ 2)) / 2 < -√(1 + inner ℝ e (midpoint ℝ p q) ^ 2)
  rw [hm]
  have ha := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)
  have hab : 1 + a * b < √(1 + a ^ 2) * √(1 + b ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < (a - b) ^ 2 := by have := sub_ne_zero.mpr h; positivity
    nlinarith
  have : √(1 + ((a + b) / 2) ^ 2) < (√(1 + a ^ 2) + √(1 + b ^ 2)) / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-! ## Positive energy bends it the right way -/

/-- The energy that a light ray moving along the sheet in the direction `v` sees, up to a positive
constant: minus the bending of the sheet along `v`.  This is Israel's junction condition for a
static, mirror-symmetric sheet in flat space. -/
noncomputable def rayEnergy (f : E → ℝ) (x v : E) : ℝ :=
  -(deriv^[2] fun t : ℝ => f (x + t • v)) 0 / √(1 + ‖fderiv ℝ f x‖ ^ 2)

theorem second_deriv_shift (f : E → ℝ) (x v : E) (t : ℝ) :
    (deriv^[2] fun s : ℝ => f (x + s • v)) t = (deriv^[2] fun s : ℝ => f (x + t • v + s • v)) 0 := by
  have e : (fun s : ℝ => f (x + t • v + s • v)) = fun s => (fun r : ℝ => f (x + r • v)) (t + s) := by
    funext s; simp only [add_smul, add_assoc]
  rw [e]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  set g : ℝ → ℝ := fun r => f (x + r • v)
  have h1 : deriv (fun s => g (t + s)) = fun s => deriv g (t + s) :=
    funext fun s => deriv_comp_const_add g t s
  rw [h1, deriv_comp_const_add (deriv g) t 0, add_zero]

theorem second_deriv_neg_of_rayEnergy {f : E → ℝ} {x v : E} (h : 0 < rayEnergy f x v) :
    (deriv^[2] fun t : ℝ => f (x + t • v)) 0 < 0 := by
  have hs : 0 < Real.sqrt (1 + ‖fderiv ℝ f x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have := (div_pos_iff_of_pos_right hs).mp h
  linarith

theorem strictConcave_of_rayEnergy {f : E → ℝ} (hc : Continuous f)
    (h : ∀ x v, v ≠ 0 → 0 < rayEnergy f x v) : StrictConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab => ?_⟩
  have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hg : StrictConcaveOn ℝ Set.univ fun t : ℝ => f (p + t • (q - p)) :=
    strictConcaveOn_univ_of_deriv2_neg (by fun_prop) fun t => by
      rw [second_deriv_shift]; exact second_deriv_neg_of_rayEnergy (h _ _ hv)
  have := hg.2 (Set.mem_univ 0) (Set.mem_univ 1) zero_ne_one ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at this
  have e : p + b • (q - p) = a • p + b • q := by
    have : a = 1 - b := by linarith
    rw [this, smul_sub, sub_smul, one_smul]; abel
  rwa [e] at this

/-- **Positive energy gives shortcuts.**  If every light ray in our space sees positive energy, then
between EVERY two different points there is a path through the larger space that beats
everything confined to ours, light included.  No negative energy and no local speed above `1`. -/
theorem shortcut_of_positive_energy {f : E → ℝ} (hc : Continuous f)
    (h : ∀ x v, v ≠ 0 → 0 < rayEnergy f x v) {p q : E} (hpq : p ≠ q) :
    HasShortcut f (lift f p) (lift f q) :=
  shortcut_of_strictConcave (strictConcave_of_rayEnergy hc h) hc hpq

/-- The hypotheses can be met: a bowl. -/
theorem bowl_positive (x v : E) (hv : v ≠ 0) : 0 < rayEnergy (fun y : E => -‖y‖ ^ 2) x v := by
  have e : (fun t : ℝ => -‖x + t • v‖ ^ 2)
      = fun t => -(‖x‖ ^ 2 + 2 * inner ℝ x v * t + ‖v‖ ^ 2 * t ^ 2) := by
    funext t
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have d1 : deriv (fun t : ℝ => -(‖x‖ ^ 2 + 2 * inner ℝ x v * t + ‖v‖ ^ 2 * t ^ 2))
      = fun t => -(2 * inner ℝ x v + ‖v‖ ^ 2 * (2 * t)) := by
    funext t
    have h := ((((hasDerivAt_id t).const_mul (2 * inner ℝ x v)).const_add (‖x‖ ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2))).neg
    refine Eq.trans (Filter.EventuallyEq.deriv_eq (.of_forall fun s => ?_)) (h.deriv.trans ?_)
    · simp
    · simp
  have d2 : deriv (fun t : ℝ => -(2 * inner ℝ x v + ‖v‖ ^ 2 * (2 * t))) 0 = -(‖v‖ ^ 2 * 2) := by
    simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  unfold rayEnergy
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, e, d1, d2]
  have hs : 0 < Real.sqrt (1 + ‖fderiv ℝ (fun y : E => -‖y‖ ^ 2) x‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [neg_neg]; positivity

theorem bowl_shortcut {p q : E} (hpq : p ≠ q) :
    HasShortcut (fun y : E => -‖y‖ ^ 2) (lift (fun y : E => -‖y‖ ^ 2) p)
      (lift (fun y : E => -‖y‖ ^ 2) q) :=
  shortcut_of_positive_energy (by fun_prop) bowl_positive hpq

/-! ## The fence -/

/-- A sheet that never bends the wrong way, and whose height is bounded below, is level.  This covers
a compact object: a sheet that settles to one and the same level in every direction.  It does not
cover `fold`, whose two sides tilt. -/
theorem flat_of_bounded {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) {m : ℝ} (hm : ∀ x, m ≤ f x)
    (p q : E) : f p = f q := by
  have key : ∀ p q : E, f p ≤ f q := by
    intro p q
    by_contra hlt
    have hd : 0 < f p - f q := by linarith [not_le.mp hlt]
    -- go far past `q`, starting from `p`
    obtain ⟨N, hN⟩ := exists_nat_gt ((f q - m) / (f p - f q))
    have hq : 0 ≤ f q - m := by linarith [hm q]
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    set s : ℝ := 1 / (N + 1)
    have hs : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      simp only [s]; rw [div_le_one (by positivity)]; linarith
    have h := hf.2 (Set.mem_univ p) (Set.mem_univ (p + ((N : ℝ) + 1) • (q - p)))
      (sub_nonneg.mpr hs1) hs.le (by ring)
    have e : (1 - s) • p + s • (p + ((N : ℝ) + 1) • (q - p)) = q := by
      rw [smul_add, smul_smul, show s * ((N : ℝ) + 1) = 1 by simp only [s]; field_simp, one_smul,
        sub_smul, one_smul]; abel
    rw [e, smul_eq_mul, smul_eq_mul] at h
    have h2 := mul_le_mul_of_nonneg_left (hm (p + ((N : ℝ) + 1) • (q - p))) hs.le
    have h3 : (1 - s) * f p + s * m ≤ f q := by linarith
    have h4 : (N : ℝ) * (f p - f q) ≤ f q - m := by
      have : ((N : ℝ) + 1) * ((1 - s) * f p + s * m) ≤ ((N : ℝ) + 1) * f q :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have e2 : ((N : ℝ) + 1) * ((1 - s) * f p + s * m) = N * f p + m := by
        simp only [s]; field_simp; ring
      rw [e2] at this; linarith
    rw [div_lt_iff₀ hd] at hN
    linarith
  exact le_antisymm (key p q) (key q p)

/-- The fence in terms of energy: no light ray sees negative energy, and the height is bounded
below.  Then the sheet is level, so there are no shortcuts (`no_shortcut_of_const`). -/
theorem flat_of_rayEnergy_nonneg {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (h : ∀ x v, 0 ≤ rayEnergy f x v) {m : ℝ} (hm : ∀ x, m ≤ f x) (p q : E) : f p = f q := by
  refine flat_of_bounded ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩ hm p q
  have hg2 : ContDiff ℝ 2 fun t : ℝ => f (p + t • (q - p)) := by fun_prop
  have hg : ConcaveOn ℝ Set.univ fun t : ℝ => f (p + t • (q - p)) := by
    refine concaveOn_univ_of_deriv2_nonpos (hg2.differentiable two_ne_zero) ?_ fun t => ?_
    · exact (hg2.iterate_deriv' 1 1).differentiable one_ne_zero
    · rw [second_deriv_shift]
      have hs : 0 < Real.sqrt (1 + ‖fderiv ℝ f (p + t • (q - p))‖ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have := h (p + t • (q - p)) (q - p)
      have h2 := mul_nonneg this hs.le
      rw [rayEnergy, div_mul_cancel₀ _ hs.ne'] at h2
      linarith
  have := hg.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at this
  have e : p + b • (q - p) = a • p + b • q := by
    have : a = 1 - b := by linarith
    rw [this, smul_sub, sub_smul, one_smul]; abel
  rwa [e] at this

/-! ## A fast lane -/

/-- If signals run at speed `c > 1` at distance `y` off the sheet, going out, along and back beats
light on the sheet exactly for trips longer than `2 y c / (c - 1)`. -/
theorem fastLane_iff {c y L : ℝ} (hc : 1 < c) :
    2 * y + L / c < L ↔ 2 * y * c / (c - 1) < L := by
  have h0 : 0 < c := by linarith
  have h1 : 0 < c - 1 := by linarith
  rw [div_lt_iff₀ h1, ← mul_lt_mul_iff_left₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']
  constructor <;> intro h <;> linarith

end Warp.Sheet
