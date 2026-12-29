import Trunk.Clock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Networks of devices

Travel times form an algebra in which joining two legs adds and choosing between routes takes the smaller.  The
only property of distance used is the triangle inequality.  `d` is the light time outside, `w` the time of a single step:
a walk outside or a pass through a device.
-/

open Trunk

namespace Warp.Network

variable {α : Type*} {step : α → α → Prop} {w g d : α → α → ℝ}

/-- **A network is never faster than its best part.**  If every step takes at least the fraction `κ` of the outside
light time, so does every route. -/
theorem ratio {κ : ℝ} (hκ : 0 ≤ κ) (d0 : ∀ a, d a a = 0) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (each : ∀ a b, step a b → κ * d a b ≤ w a b) {a b : α} {t : ℝ} (h : Trip step w a b t) :
    κ * d a b ≤ t := by
  induction h with
  | rest => simp [d0]
  | @next p q s _ hs ih =>
    have h1 := mul_le_mul_of_nonneg_left (tri a p q) hκ
    have h2 := each _ _ hs
    linarith

/-- **Savings at most add up.**  If step `a → b` saves at most `g a b`, a route saves at most the sum of the savings of its
steps: the outside light time is at most (route time) + (sum of savings). -/
theorem saving (d0 : ∀ a, d a a = 0) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (each : ∀ a b, step a b → d a b ≤ w a b + g a b) {a b : α} {t : ℝ}
    (h : Trip step (fun a b => w a b + g a b) a b t) : d a b ≤ t := by
  have := ratio (κ := 1) zero_le_one d0 tri (fun a b hs => by rw [one_mul]; exact each a b hs) h
  rwa [one_mul] at this

/-- **And they can add up in full.**  Devices in a row along a line, each saving `G` over a stretch `L`, save `N G` over
`N L`. -/
theorem chain (L G : ℝ) (N : ℕ) :
    Trip (fun a b : ℝ => b = a + L) (fun a b => (b - a) - G) 0 (N * L) (N * L - N * G) := by
  induction N with
  | zero => simpa using Trip.rest (0 : ℝ)
  | succ k ih =>
    have := ih.next (c := (k + 1 : ℕ) * L) (by push_cast; ring)
    convert this using 1
    push_cast; ring

/-- **An evenly spaced chain.**  `N` devices of radius `ρ`, mass `M` and head start `G` stand at
`L, 2L, …, NL`, with doors at `0` and `(N + 1) L`.  Delays add in weak gravity, to
`4M (N log (L/ρ) + log N!) - N G`.  If the chain still beats flat-space light, it is no longer than about
`e ρ exp (G / 4M)`. -/
theorem chain_limit {M ρ L G : ℝ} {N : ℕ} (hM : 0 < M) (hρ : 0 < ρ) (hL : 0 < L) (hN : 0 < N)
    (gain : 4 * M * (N * Real.log (L / ρ) + Real.log N.factorial) - N * G ≤ 0) :
    N * L ≤ ρ * Real.exp (1 + G / (4 * M)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h1 : (N : ℝ) * Real.log N - N ≤ Real.log N.factorial := by
    have := Real.pow_div_factorial_le_exp (N : ℝ) hn.le N
    rw [div_le_iff₀ hf] at this
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  have h2 : Real.log (N * L / ρ) ≤ 1 + G / (4 * M) := by
    rw [mul_div_assoc, Real.log_mul hn.ne' (by positivity)]
    have h3 : (N : ℝ) * Real.log (L / ρ) + Real.log N.factorial ≤ N * (G / (4 * M)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    have h4 : (N : ℝ) * (Real.log N + Real.log (L / ρ)) ≤ N * (1 + G / (4 * M)) := by nlinarith
    exact le_of_mul_le_mul_left h4 hn
  rw [← div_le_iff₀' hρ]
  exact (Real.log_le_iff_le_exp (by positivity)).mp h2

/-- **No chain, however it is spaced, reaches farther than one device placed right at a door.**  Device `k` is `a k` from the
first door and `b k` from the second, neither less than `ρ`.  Alone it costs `2M log (a b / ρ²) - G`, and costs add.  If the chain
still beats flat-space light, the doors are at most `ρ (1 + exp (G / 2M))` apart. -/
theorem any_chain {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {M ρ G D : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    {a b : ι → ℝ} (ha : ∀ k ∈ s, ρ ≤ a k) (hb : ∀ k ∈ s, ρ ≤ b k) (line : ∀ k ∈ s, a k + b k = D)
    (gain : ∑ k ∈ s, (2 * M * Real.log (a k * b k / ρ ^ 2) - G) ≤ 0) :
    D ≤ ρ * (1 + Real.exp (G / (2 * M))) := by
  obtain ⟨k, hk, h⟩ : ∃ k ∈ s, 2 * M * Real.log (a k * b k / ρ ^ 2) - G ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd (Finset.sum_pos hc hs) (not_lt.mpr gain)
  have a0 := hρ.trans_le (ha k hk)
  have b0 := hρ.trans_le (hb k hk)
  have h1 : Real.log (a k * b k / ρ ^ 2) ≤ G / (2 * M) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 := (Real.log_le_iff_le_exp (by positivity)).mp h1
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 := mul_nonneg (sub_nonneg.mpr (ha k hk)) (sub_nonneg.mpr (hb k hk))
  have h4 : ρ * (D - ρ) ≤ ρ * (Real.exp (G / (2 * M)) * ρ) := by
    have := line k hk
    subst this
    nlinarith
  have := le_of_mul_le_mul_left h4 hρ
  linarith

/-- One device at a door reaches that far. -/
theorem one_at_door {M ρ G : ℝ} (hM : 0 < M) (hρ : 0 < ρ) :
    2 * M * Real.log (ρ * (ρ * Real.exp (G / (2 * M))) / ρ ^ 2) - G = 0 := by
  have : ρ * (ρ * Real.exp (G / (2 * M))) / ρ ^ 2 = Real.exp (G / (2 * M)) := by field_simp
  rw [this, Real.log_exp]; field_simp; ring

end Warp.Network
