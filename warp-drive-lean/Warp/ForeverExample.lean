import Warp.Forever

/-!
# The assumptions of `Warp/Forever.lean` can all hold, with a shortcut

Space is a line, so this shows the assumptions are consistent in one space dimension only.  Light moves at speed `1` outside `[-1, 1]` and at speed `2` inside.
-/

open Set Filter Topology

namespace Warp.Forever

/-- Travel time for light from the centre to `x`, with sign. -/
noncomputable def clock (x : ℝ) : ℝ := x - max (-1) (min 1 x) / 2

/-- The place reached after travel time `y`. -/
noncomputable def place (y : ℝ) : ℝ := y + max (-(1 / 2)) (min (1 / 2) y)

theorem clock_place (y : ℝ) : clock (place y) = y := by
  unfold clock place
  rcases le_total (1 / 2) y with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num), min_eq_left (by linarith), max_eq_right (by norm_num)]
    ring
  · rw [min_eq_right h]
    rcases le_total (-(1 / 2)) y with k | k
    · rw [max_eq_right k, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left k, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem place_clock (x : ℝ) : place (clock x) = x := by
  unfold clock place
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num), min_eq_left (by linarith), max_eq_right (by norm_num)]
    ring
  · rw [min_eq_right h]
    rcases le_total (-1) x with k | k
    · rw [max_eq_right k, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left k, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem place_speed (a b : ℝ) : |place b - place a| ≤ 2 * |b - a| := by
  unfold place
  have h : |max (-(1 / 2)) (min (1 / 2) b) - max (-(1 / 2)) (min (1 / 2) a)| ≤ |b - a| := by
    have h1 := abs_max_sub_max_le_abs (min (1 / 2) b) (min (1 / 2) a) (-(1 / 2))
    have h2 := abs_min_sub_min_le_max (1 / 2) b (1 / 2) a
    rw [max_comm (-(1 / 2)), max_comm (-(1 / 2))]
    refine h1.trans (h2.trans ?_)
    simp
  calc |b + max (-(1 / 2)) (min (1 / 2) b) - (a + max (-(1 / 2)) (min (1 / 2) a))|
      = |(b - a) + (max (-(1 / 2)) (min (1 / 2) b) - max (-(1 / 2)) (min (1 / 2) a))| := by ring_nf
    _ ≤ |b - a| + |b - a| := (abs_add_le _ _).trans (by linarith)
    _ = _ := by ring

theorem clock_right {x : ℝ} (h : 1 ≤ x) : clock x = x - 1 / 2 := by
  unfold clock; rw [min_eq_left h, max_eq_right (by norm_num)]

theorem clock_left {x : ℝ} (h : x ≤ -1) : clock x = x + 1 / 2 := by
  unfold clock; rw [min_eq_right (by linarith), max_eq_left h]; ring

theorem continuous_clock : Continuous clock := by unfold clock; fun_prop
theorem continuous_place : Continuous place := by unfold place; fun_prop

/-- A path that stays outside stays on one side. -/
theorem one_side {x : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cx : ContinuousOn x (Icc a b))
    (out : ∀ s ∈ Icc a b, 1 ≤ ‖x s‖) : (1 ≤ x a ∧ 1 ≤ x b) ∨ (x a ≤ -1 ∧ x b ≤ -1) := by
  have ha := out a ⟨le_rfl, hab⟩
  have hb := out b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs, le_abs] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact .inl ⟨ha, hb⟩
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' hab cx
      (show (0 : ℝ) ∈ Icc (x b) (x a) from ⟨by linarith, by linarith⟩)
    have := out s hs; rw [h0] at this; norm_num at this
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc hab cx
      (show (0 : ℝ) ∈ Icc (x a) (x b) from ⟨by linarith, by linarith⟩)
    have := out s hs; rw [h0] at this; norm_num at this
  · exact .inr ⟨by linarith, by linarith⟩

theorem example_world : World (E := ℝ) (fun p q => |clock q.2 - clock p.2| ≤ q.1 - p.1)
    (fun p q => |clock q.2 - clock p.2| < q.1 - p.1) 1 2 := by
  have cc := continuous_clock
  have sp : ∀ p q : ℝ × ℝ, |clock q.2 - clock p.2| ≤ q.1 - p.1 → ‖q.2 - p.2‖ ≤ 2 * (q.1 - p.1) :=
    fun p q h => by
      have := place_speed (clock p.2) (clock q.2)
      rw [place_clock, place_clock] at this
      rw [Real.norm_eq_abs]; linarith
  refine ⟨fun p q r h1 h2 => ?_, isClosed_le (by fun_prop) (by fun_prop),
    isOpen_lt (by fun_prop) (by fun_prop), fun _ _ h => h.le, fun p a b q h1 h2 h3 => ?_, sp,
    fun t t' x _ h => by simpa using h, fun p q h => ?_, fun x a b hab hx out => ?_, fun t y u T hu hT out => ?_⟩
  · have := abs_sub_le (clock r.2) (clock q.2) (clock p.2); linarith
  · have e1 := abs_sub_le (clock q.2) (clock b.2) (clock p.2)
    have e2 := abs_sub_le (clock b.2) (clock a.2) (clock p.2)
    show |_| < _; linarith
  · -- move steadily in travel time
    have h0 : 0 ≤ q.1 - p.1 := (abs_nonneg _).trans h
    rcases h0.eq_or_lt with h1 | h1
    · have h2 : clock q.2 = clock p.2 := by
        rw [← h1] at h; exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
      have h3 : q.2 = p.2 := by rw [← place_clock q.2, h2, place_clock]
      refine ⟨fun _ => p.2, rfl, h3.symm, fun s t _ hst _ => ?_⟩
      simpa using hst
    · set v := (clock q.2 - clock p.2) / (q.1 - p.1)
      have hv : |v| ≤ 1 := by rw [abs_div, abs_of_pos h1]; exact (div_le_one h1).mpr h
      refine ⟨fun s => place (clock p.2 + v * (s - p.1)), by simp [place_clock], ?_, fun s t _ hst _ => ?_⟩
      · have : v * (q.1 - p.1) = clock q.2 - clock p.2 := div_mul_cancel₀ _ h1.ne'
        show place _ = _
        rw [this, add_sub_cancel, place_clock]
      · show |clock (place _) - clock (place _)| ≤ t - s
        rw [clock_place, clock_place, show clock p.2 + v * (t - p.1) - (clock p.2 + v * (s - p.1))
          = v * (t - s) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t - s)]
        exact mul_le_of_le_one_left (by linarith) hv
  · have hx' : |clock (x b) - clock (x a)| ≤ b - a := hx a b le_rfl hab le_rfl
    have cx : ContinuousOn x (Icc a b) := by
      have : ContinuousOn (fun s => clock (x s)) (Icc a b) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        rcases le_total s t with h | h
        · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (by linarith : 0 ≤ t - s)]
          exact hx s t hs.1 h ht.2
        · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]; exact hx t s ht.1 h hs.2
      exact (continuous_place.comp_continuousOn this).congr fun s _ => (place_clock _).symm
    rw [Real.norm_eq_abs]
    rcases one_side hab cx out with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [clock_right h1, clock_right h2] at hx'; convert hx' using 2; ring
    · rw [clock_left h1, clock_left h2] at hx'; convert hx' using 2; ring
  · have cy : ContinuousOn (fun s : ℝ => y + s • u) (Icc 0 T) := by fun_prop
    have hd : |T • u| = T := by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg hT, ← Real.norm_eq_abs u, hu, mul_one]
    show |clock (y + T • u) - clock y| ≤ t + T - t
    rcases one_side hT cy out with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [zero_smul, add_zero] at h1
    · rw [clock_right h1, clock_right h2,
        show y + T • u - 1 / 2 - (y - 1 / 2) = T • u by ring, hd]; linarith
    · rw [clock_left h1, clock_left h2,
        show y + T • u + 1 / 2 - (y + 1 / 2) = T • u by ring, hd]; linarith

/-- From `-1` to `1` in time `1`, where outside light would need `2`. -/
theorem example_shortcut :
    Shortcut (E := ℝ) (fun p q => |clock q.2 - clock p.2| ≤ q.1 - p.1) 1 0 1 2 (-1) 1 := by
  refine ⟨by simp, fun s hs => ?_, fun s hs => ?_, ?_, by norm_num⟩
  · rw [Real.norm_eq_abs, smul_eq_mul, mul_one, abs_of_nonpos (by linarith)]; linarith
  · rw [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, abs_of_nonneg (by linarith)]; linarith
  · show |clock (-1 + (2 : ℝ) • 1) - clock (-1)| ≤ 1 - 0
    rw [clock_left le_rfl, smul_eq_mul, clock_right (by norm_num)]; norm_num

end Warp.Forever
