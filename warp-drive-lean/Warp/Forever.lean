import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Beating flat-space light forces a route that is fastest for ever

The signal must beat light crossing the same straight distance in empty flat space.  Beating only the light
that has to detour round the device is not enough.

An event is a time and a place, `ℝ × E`.  `le p q`: `p` can influence `q`.  `ll p q`: it can do so with
time to spare.  No metric, no curvature, no straight rays, no law of gravity and no energy.

The device sits inside radius `ρ`, for all time.  Outside, light behaves as in empty flat space.  Inside,
anything goes, except that some top speed `c` exists by the outside clock, as large as we like.  So no
signal, even inside, arrives earlier than it left by that clock.
-/

open Set Filter Topology

namespace Warp.Forever

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- `x` is a route on `[a, b]`: each event on it can influence every later one. -/
def Route (le : ℝ × E → ℝ × E → Prop) (x : ℝ → E) (a b : ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → le (s, x s) (t, x t)

/-- What is assumed about influence. -/
structure World (le ll : ℝ × E → ℝ × E → Prop) (ρ c : ℝ) : Prop where
  trans : ∀ p q r, le p q → le q r → le p r
  /-- a limit of influences is an influence -/
  closed : IsClosed {p : (ℝ × E) × (ℝ × E) | le p.1 p.2}
  /-- time to spare survives small changes -/
  isOpen : IsOpen {p : (ℝ × E) × (ℝ × E) | ll p.1 p.2}
  ll_le : ∀ p q, ll p q → le p q
  /-- time to spare on one leg is time to spare overall -/
  push : ∀ p a b q, le p a → ll a b → le b q → ll p q
  /-- some top speed; in particular nothing arrives before it leaves -/
  speed : ∀ p q, le p q → ‖q.2 - p.2‖ ≤ c * (q.1 - p.1)
  /-- standing still outside leaves time to spare; this is what gives `ll` content -/
  wait : ∀ t t' x, ρ ≤ ‖x‖ → t < t' → ll (t, x) (t', x)
  /-- influence travels along routes -/
  route : ∀ p q, le p q → ∃ x, x p.1 = p.2 ∧ x q.1 = q.2 ∧ Route le x p.1 q.1
  /-- a route that stays outside is no faster than light in flat space -/
  flat : ∀ x a b, a ≤ b → Route le x a b → (∀ s ∈ Icc a b, ρ ≤ ‖x s‖) → ‖x b - x a‖ ≤ b - a
  /-- outside, light does travel in straight lines at speed `1` -/
  light : ∀ (t : ℝ) (y u : E) (T : ℝ), ‖u‖ = 1 → 0 ≤ T → (∀ s ∈ Icc 0 T, ρ ≤ ‖y + s • u‖) →
    le (t, y) (t + T, y + T • u)

variable {le ll : ℝ × E → ℝ × E → Prop} {ρ c : ℝ}

theorem lipschitz (W : World le ll ρ c) {x : ℝ → E} {a b : ℝ} (hx : Route le x a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ‖x t - x s‖ ≤ c * |t - s| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (by linarith)]; exact W.speed _ _ (hx s t hs.1 h ht.2)
  · rw [abs_of_nonpos (by linarith), norm_sub_rev, neg_sub]
    exact W.speed _ _ (hx t s ht.1 h hs.2)

theorem continuousOn (W : World le ll ρ c) {x : ℝ → E} {a b : ℝ} (hx : Route le x a b) :
    ContinuousOn x (Icc a b) := by
  intro s hs
  have h0 : Tendsto (fun t => c * |t - s|) (𝓝[Icc a b] s) (𝓝 0) := by
    have : Continuous fun t => c * |t - s| := by fun_prop
    simpa using (this.tendsto s).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht using lipschitz W hx hs ht

/-- First arrival at a level from above. -/
theorem first_hit {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (ha : ρ ≤ f a) {s₀ : ℝ}
    (h₀ : s₀ ∈ Icc a b) (low : f s₀ ≤ ρ) :
    ∃ τ ∈ Icc a s₀, f τ = ρ ∧ ∀ s ∈ Icc a τ, ρ ≤ f s := by
  have hf' : ContinuousOn f (Icc a s₀) := hf.mono (Icc_subset_Icc_right h₀.2)
  set K := Icc a s₀ ∩ f ⁻¹' Iic ρ
  have cK : IsClosed K := hf'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have nK : K.Nonempty := ⟨s₀, ⟨h₀.1, le_rfl⟩, low⟩
  have bK : BddBelow K := ⟨a, fun s hs => hs.1.1⟩
  have mK := cK.csInf_mem nK bK
  set τ := sInf K
  have eq : f τ = ρ := by
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' mK.1.1
      (hf'.mono (Icc_subset_Icc_right mK.1.2)) (show ρ ∈ Icc (f τ) (f a) from ⟨mK.2, ha⟩)
    have : τ ≤ s := csInf_le bK ⟨⟨hs.1, hs.2.trans mK.1.2⟩, hs'.le⟩
    rw [le_antisymm this hs.2]; exact hs'
  refine ⟨τ, mK.1, eq, fun s hs => ?_⟩
  by_contra hc
  have : τ ≤ s := csInf_le bK ⟨⟨hs.1, hs.2.trans mK.1.2⟩, (not_le.mp hc).le⟩
  rw [← le_antisymm this hs.2, eq] at hc
  exact hc le_rfl

/-- Last departure from a level. -/
theorem last_hit {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hb : ρ ≤ f b) {s₀ : ℝ}
    (h₀ : s₀ ∈ Icc a b) (low : f s₀ ≤ ρ) :
    ∃ τ ∈ Icc s₀ b, f τ = ρ ∧ ∀ s ∈ Icc τ b, ρ ≤ f s := by
  have hg : ContinuousOn (fun s => f (-s)) (Icc (-b) (-a)) :=
    hf.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨τ, hτ, h1, h2⟩ := first_hit (ρ := ρ) hg (by simpa using hb) (s₀ := -s₀)
    ⟨by linarith [h₀.2], by linarith [h₀.1]⟩ (by simpa using low)
  refine ⟨-τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, h1, fun s hs => ?_⟩
  simpa using h2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Two doors outside the device, on a line with it, and a signal between them that beats light
crossing the same straight distance in empty flat space: it leaves `A` at `tA`, reaches `B = A + d u` at `tB`, and `tB - tA < d`. -/
structure Shortcut (le : ℝ × E → ℝ × E → Prop) (ρ : ℝ) (tA tB d : ℝ) (A u : E) : Prop where
  unit : ‖u‖ = 1
  before : ∀ s : ℝ, 0 ≤ s → ρ ≤ ‖A - s • u‖
  after : ∀ s : ℝ, 0 ≤ s → ρ ≤ ‖A + d • u + s • u‖
  signal : le (tA, A) (tB, A + d • u)
  early : tB - tA < d

variable {tA tB d : ℝ} {A u : E}

/-- **One long trip.**  Start `N` further back and aim `N` further on.  The fastest route uses the device,
within a time window that does not depend on `N`, and makes the whole head start there. -/
theorem long_trip (W : World le ll ρ c) (hc : 0 < c) (S : Shortcut le ρ tA tB d A u) {N : ℝ}
    (hN : 0 ≤ N) : ∃ (x : ℝ → E) (σ τ τ' : ℝ),
      Route le x (tA - N) σ ∧ (∀ s t, tA - N ≤ s → s ≤ t → t ≤ σ → ¬ ll (s, x s) (t, x t)) ∧
      tA - ‖A‖ - ρ ≤ τ ∧ τ ≤ τ' ∧ τ' ≤ tB + ‖A + d • u‖ + ρ ∧ tA - N ≤ τ ∧ τ' ≤ σ ∧
      tA - ‖A‖ - ρ + (N - ‖A + d • u‖ - ρ) ≤ σ ∧ ‖x τ‖ = ρ ∧ ‖x τ'‖ = ρ ∧
      τ' - τ + (d - (tB - tA)) ≤ ⟪x τ' - x τ, u⟫ := by
  set B := A + d • u
  set p : ℝ × E := (tA - N, A - N • u)
  set y : E := B + N • u
  have pA : le p (tA, A) := by
    have := W.light (tA - N) (A - N • u) u N S.unit hN fun s hs => by
      have := S.before (N - s) (by linarith [hs.2])
      rwa [sub_smul, sub_sub_eq_add_sub, add_sub_right_comm] at this
    simpa using this
  have By : le (tB, B) (tB + N, y) := W.light tB B u N S.unit hN fun s hs => S.after s hs.1
  -- the earliest arrival
  set K := {t : ℝ | le p (t, y)}
  have cK : IsClosed K := W.closed.preimage (by fun_prop : Continuous fun t : ℝ => (p, ((t, y) : ℝ × E)))
  have nK : tB + N ∈ K := W.trans _ _ _ (W.trans _ _ _ pA S.signal) By
  have bK : BddBelow K := ⟨tA - N, fun t ht => by
    have := (norm_nonneg _).trans (W.speed _ _ ht)
    have := nonneg_of_mul_nonneg_right this hc
    simp only [p] at this; linarith⟩
  have mK : le p (sInf K, y) := cK.csInf_mem ⟨_, nK⟩ bK
  have σle : sInf K ≤ tB + N := csInf_le bK nK
  set σ := sInf K
  have noll : ¬ ll p (σ, y) := fun h => by
    have o : IsOpen {t : ℝ | ll p (t, y)} :=
      W.isOpen.preimage (by fun_prop : Continuous fun t : ℝ => (p, ((t, y) : ℝ × E)))
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp o σ h
    have : σ - ε / 2 ∈ K := W.ll_le _ _ (hb (by
      rw [Metric.mem_ball, Real.dist_eq, show σ - ε / 2 - σ = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith))
    linarith [csInf_le bK this]
  obtain ⟨x, xa, xσ, hx⟩ := W.route _ _ mK
  simp only [p] at xa xσ hx
  have aσ : tA - N ≤ σ := by
    have := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (W.speed _ _ mK)) hc
    simp only [p] at this; linarith
  have disp : x σ - x (tA - N) = (d + 2 * N) • u := by
    rw [xa, xσ]; simp only [y, B]; module
  have inner_disp : ⟪x σ - x (tA - N), u⟫ = d + 2 * N := by
    rw [disp, real_inner_smul_left, real_inner_self_eq_norm_sq, S.unit]; ring
  -- it cannot stay outside
  obtain ⟨s₀, hs₀, low⟩ : ∃ s ∈ Icc (tA - N) σ, ‖x s‖ < ρ := by
    by_contra hcon
    push Not at hcon
    have h1 := W.flat x _ _ aσ hx hcon
    have h2 := real_inner_le_norm (x σ - x (tA - N)) u
    rw [inner_disp, S.unit, mul_one] at h2
    linarith [S.early]
  have cx := (continuousOn W hx).norm
  have ga : ρ ≤ ‖x (tA - N)‖ := by rw [xa]; exact S.before N hN
  have gσ : ρ ≤ ‖x σ‖ := by rw [xσ]; exact S.after N hN
  obtain ⟨τ, hτ, eτ, oτ⟩ := first_hit cx ga hs₀ low.le
  obtain ⟨τ', hτ', eτ', oτ'⟩ := last_hit cx gσ hs₀ low.le
  have f1 := W.flat x _ _ hτ.1 (fun s t h1 h2 h3 => hx s t h1 h2 (h3.trans (hτ.2.trans hs₀.2))) oτ
  have f2 := W.flat x _ _ hτ'.2 (fun s t h1 h2 h3 => hx s t ((hs₀.1.trans hτ'.1).trans h1) h2 h3) oτ'
  have nu : ‖N • u‖ = N := by rw [norm_smul, S.unit, Real.norm_of_nonneg hN, mul_one]
  have n1 : N - ‖A‖ - ρ ≤ ‖x τ - x (tA - N)‖ := by
    have h1 := norm_sub_norm_le (x (tA - N)) (x τ)
    have h2 : N - ‖A‖ ≤ ‖x (tA - N)‖ := by
      rw [xa, norm_sub_rev]; have := norm_sub_norm_le (N • u) A; rwa [nu] at this
    rw [norm_sub_rev] at h1; linarith
  have n2 : N - ‖B‖ - ρ ≤ ‖x σ - x τ'‖ := by
    have h1 := norm_sub_norm_le (x σ) (x τ')
    have h2 : N - ‖B‖ ≤ ‖x σ‖ := by
      rw [xσ]; simp only [y]
      have := norm_sub_norm_le (N • u) (-B)
      rw [nu, norm_neg, sub_neg_eq_add, add_comm (N • u)] at this; exact this
    linarith
  have i1 := real_inner_le_norm (x τ - x (tA - N)) u
  have i2 := real_inner_le_norm (x σ - x τ') u
  rw [S.unit, mul_one] at i1 i2
  have split : ⟪x σ - x (tA - N), u⟫
      = ⟪x τ - x (tA - N), u⟫ + ⟪x τ' - x τ, u⟫ + ⟪x σ - x τ', u⟫ := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  rw [inner_disp] at split
  refine ⟨x, σ, τ, τ', hx, fun s t h1 h2 h3 h => noll ?_, by linarith, hτ.2.trans hτ'.1, by linarith,
    hτ.1, hτ'.2, by linarith [hτ.2.trans hτ'.1], eτ, eτ', by linarith⟩
  have e1 := hx _ s le_rfl h1 (h2.trans h3)
  have e2 := hx t _ (h1.trans h2) h3 le_rfl
  rw [xa] at e1; rw [xσ] at e2
  exact W.push _ _ _ _ e1 h e2

/-- **Beating flat-space light forces a route that is fastest for ever.**  It runs from the endless past
to the endless future.  Nothing on it could have arrived with time to spare, so at any place outside the device
nothing sent from the route arrives sooner than the route does.  It goes inside the device, and between entering and leaving
it gains at least the full head start `d - (tB - tA)`. -/
theorem forever_route [FiniteDimensional ℝ E] (W : World le ll ρ c) (hc : 0 < c)
    (S : Shortcut le ρ tA tB d A u) : ∃ γ : ℝ → E,
      (∀ s t, s ≤ t → le (s, γ s) (t, γ t) ∧ ¬ ll (s, γ s) (t, γ t)) ∧
      (∀ s t t', s ≤ t → ρ ≤ ‖γ t‖ → le (s, γ s) (t', γ t) → t ≤ t') ∧
      ∃ τ τ', τ ≤ τ' ∧ ‖γ τ‖ = ρ ∧ ‖γ τ'‖ = ρ ∧ (∃ s ∈ Icc τ τ', ‖γ s‖ < ρ) ∧
        τ' - τ + (d - (tB - tA)) ≤ ⟪γ τ' - γ τ, u⟫ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  choose x σ τ τ' hx fast hL hττ hR haτ hτσ hσ e1 e2 gain using
    fun n : ℕ => long_trip W hc S (N := n) n.cast_nonneg
  set L := tA - ‖A‖ - ρ
  set R := tB + ‖A + d • u‖ + ρ
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  -- each time lies on the route once the trip is long enough
  have inside : ∀ t : ℝ, ∀ᶠ n : ℕ in (U : Filter ℕ), t ∈ Icc (tA - n) (σ n) := fun t => by
    refine hU ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (max (tA - t) (t - L + ‖A + d • u‖ + ρ))
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := (le_max_left _ _).trans hm
    have h3 := (le_max_right _ _).trans hm
    exact ⟨by linarith, by linarith [hσ n]⟩
  have mτ : ∀ n : ℕ, τ n ∈ Icc (tA - n) (σ n) := fun n => ⟨haτ n, (hττ n).trans (hτσ n)⟩
  have mτ' : ∀ n : ℕ, τ' n ∈ Icc (tA - n) (σ n) := fun n => ⟨(haτ n).trans (hττ n), hτσ n⟩
  -- the limiting route, place by place
  have lim : ∀ t : ℝ, ∃ z, Tendsto (fun n => x n t) U (𝓝 z) := fun t => by
    have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), x n t ∈ Metric.closedBall (0 : E) (ρ + c * (|t - L| + |t - R|)) := by
      filter_upwards [inside t] with n hn
      rw [mem_closedBall_zero_iff]
      have h1 := lipschitz W (hx n) (mτ n) hn
      have h2 : |t - τ n| ≤ |t - L| + |t - R| := by
        rcases le_total t (τ n) with h | h
        · rw [abs_of_nonpos (by linarith)]
          have := neg_abs_le (t - R); have := abs_nonneg (t - L)
          linarith [hττ n, hR n]
        · rw [abs_of_nonneg (by linarith)]
          have := le_abs_self (t - L); have := abs_nonneg (t - R)
          linarith [hL n]
      have h3 := norm_le_norm_add_norm_sub (x n (τ n)) (x n t)
      rw [norm_sub_rev] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 hc.le
      rw [e1 n] at h3; linarith
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : E) _).ultrafilter_le_nhds
      (U.map fun n => x n t) (le_principal_iff.mpr hb)
    exact ⟨z, hz⟩
  choose γ hγ using lim
  have cpt : ∀ f : ℕ → ℝ, (∀ n : ℕ, f n ∈ Icc L R) → ∃ z, Tendsto f U (𝓝 z) := fun f hf => by
    obtain ⟨z, -, hz⟩ := (isCompact_Icc (a := L) (b := R)).ultrafilter_le_nhds (U.map f)
      (le_principal_iff.mpr (Eventually.of_forall hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ Icc L R))
    exact ⟨z, hz⟩
  obtain ⟨θ, hθ⟩ := cpt τ fun n => ⟨hL n, (hττ n).trans (hR n)⟩
  obtain ⟨θ', hθ'⟩ := cpt τ' fun n => ⟨(hL n).trans (hττ n), hR n⟩
  have along : ∀ (f : ℕ → ℝ) (z : ℝ), (∀ n : ℕ, f n ∈ Icc (tA - n) (σ n)) → Tendsto f U (𝓝 z) →
      Tendsto (fun n => x n (f n)) U (𝓝 (γ z)) := fun f z hf hz => by
    have h0 : Tendsto (fun n => x n (f n) - x n z) U (𝓝 0) := by
      have h1 : Tendsto (fun n => c * |f n - z|) U (𝓝 0) := by
        have : Tendsto (fun n => c * |f n - z|) U (𝓝 (c * |z - z|)) :=
          ((hz.sub_const z).abs).const_mul c
        simpa using this
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [inside z] with n hn using lipschitz W (hx n) hn (hf n)
    simpa using h0.add (hγ z)
  have lθ := along τ θ mτ hθ
  have lθ' := along τ' θ' mτ' hθ'
  have hle : θ ≤ θ' := le_of_tendsto_of_tendsto' hθ hθ' hττ
  have g : θ' - θ + (d - (tB - tA)) ≤ ⟪γ θ' - γ θ, u⟫ :=
    le_of_tendsto_of_tendsto' ((hθ'.sub hθ).add_const _)
      (((by fun_prop : Continuous fun z : E => ⟪z, u⟫).tendsto _).comp (lθ'.sub lθ)) gain
  suffices main : ∀ s t, s ≤ t → le (s, γ s) (t, γ t) ∧ ¬ ll (s, γ s) (t, γ t) by
    refine ⟨γ, main, fun s t t' hst out h => ?_, θ, θ', hle,
      tendsto_nhds_unique lθ.norm (by simp only [e1]; exact tendsto_const_nhds),
      tendsto_nhds_unique lθ'.norm (by simp only [e2]; exact tendsto_const_nhds), ?_, g⟩
    · by_contra hc
      exact (main s t hst).2 (W.push _ _ _ _ h (W.wait t' t _ out (not_le.mp hc)) (main t t le_rfl).1)
    · by_contra hc
      push Not at hc
      have h1 := W.flat γ θ θ' hle (fun s t _ h _ => (main s t h).1) hc
      have h2 := real_inner_le_norm (γ θ' - γ θ) u
      rw [S.unit, mul_one] at h2
      linarith [S.early]
  intro s t hst
  have pair : Tendsto (fun n => (((s, x n s), (t, x n t)) : (ℝ × E) × (ℝ × E))) U
      (𝓝 ((s, γ s), (t, γ t))) :=
    (tendsto_const_nhds.prodMk_nhds (hγ s)).prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hγ t))
  constructor
  · refine W.closed.mem_of_tendsto pair ?_
    filter_upwards [inside s, inside t] with n hs ht using hx n s t hs.1 hst ht.2
  · intro h
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((pair.eventually (W.isOpen.mem_nhds h)).and (inside s)).and
      (inside t)).exists
    exact fast n s t h2.1 hst h3.2 h1

/-- In particular that route itself beats flat-space light, between entering and leaving the device. -/
theorem forever_route_early [FiniteDimensional ℝ E] (W : World le ll ρ c) (hc : 0 < c)
    (S : Shortcut le ρ tA tB d A u) : ∃ γ : ℝ → E,
      (∀ s t, s ≤ t → le (s, γ s) (t, γ t) ∧ ¬ ll (s, γ s) (t, γ t)) ∧
      ∃ τ τ', τ ≤ τ' ∧ τ' - τ < ‖γ τ' - γ τ‖ := by
  obtain ⟨γ, h, -, τ, τ', h1, -, -, -, g⟩ := forever_route W hc S
  refine ⟨γ, h, τ, τ', h1, ?_⟩
  have := real_inner_le_norm (γ τ' - γ τ) u
  rw [S.unit, mul_one] at this
  linarith [S.early]

end Warp.Forever
