import Trunk.Reach

/-!
# Level 1: which events can influence which

Imports only the trunk.  A causal structure is only a relation: `r p q` means "`p` can influence `q`".
Not assumed: transitivity, reflexivity, absence of time loops, dimension, topology, continuity,
or that events form a set of any particular size.  Where one of these is needed it is a named
hypothesis.  Excluded middle is not assumed either; the one place Lean uses it is inside the
integer arithmetic of the worked example `drift_is_still`.
-/

namespace Warp.Causal

universe u v

variable {E : Sort u} {E₀ : Sort v}

/-- Every influence in `r` is already possible in `b`. -/
def Within (r b : E → E → Prop) : Prop := ∀ p q, r p q → b p q

/-! ## Faster than light is a comparison -/

/-- `r` beats `b` **under the identification `f`** of events of one world with events of the
other.  The identification is an input, not something nature supplies. -/
def Beats (r : E → E → Prop) (b : E₀ → E₀ → Prop) (f : E → E₀) : Prop :=
  ∃ p q, r p q ∧ ¬ b (f p) (f q)

/-- `r` beats `b` under every identification that `Adm` admits.  Choosing `Adm` is exactly the
content of the phrase "faster than light"; it stays symbolic here. -/
def RobustlyBeats (Adm : (E → E₀) → Prop) (r : E → E → Prop) (b : E₀ → E₀ → Prop) : Prop :=
  ∀ f, Adm f → Beats r b f

/-- Under an identification that carries influence to influence, nothing is beaten. -/
theorem not_beats_of_preserves {r : E → E → Prop} {b : E₀ → E₀ → Prop} {f : E → E₀}
    (h : ∀ p q, r p q → b (f p) (f q)) : ¬ Beats r b f :=
  fun ⟨p, q, hr, hb⟩ => hb (h p q hr)

/-- So a robust speed-up requires that no admissible identification carries influence to
influence.  In particular nothing robustly beats a relabelled copy of itself. -/
theorem RobustlyBeats.not_preserves {Adm : (E → E₀) → Prop} {r : E → E → Prop}
    {b : E₀ → E₀ → Prop} (h : RobustlyBeats Adm r b) {f : E → E₀} (hf : Adm f) :
    ¬ ∀ p q, r p q → b (f p) (f q) :=
  fun hp => not_beats_of_preserves hp (h f hf)

/-- Admitting fewer identifications makes the claim weaker. -/
theorem RobustlyBeats.mono {Adm Adm' : (E → E₀) → Prop} {r : E → E → Prop}
    {b : E₀ → E₀ → Prop} (h : RobustlyBeats Adm r b) (ha : ∀ f, Adm' f → Adm f) :
    RobustlyBeats Adm' r b :=
  fun f hf => h f (ha f hf)

/-! ### No choice of `Adm` is ever needed

`Beats r b` is itself a condition on identifications: the exact set of those under which `r` is
faster.  Results can be stated about that set, and any choice of `Adm` made afterwards. -/

/-- A robust speed-up for `Adm` says exactly that `Adm` lies inside the set `Beats r b`. -/
theorem robustlyBeats_iff_subset {Adm : (E → E₀) → Prop} {r : E → E → Prop}
    {b : E₀ → E₀ → Prop} : RobustlyBeats Adm r b ↔ ∀ f, Adm f → Beats r b f := Iff.rfl

/-- The set is exactly the identifications that fail to carry influence to influence.
Excluded middle is needed for this, so it is an explicit hypothesis. -/
theorem beats_iff_not_preserves (em : ∀ a : Prop, a ∨ ¬ a) {r : E → E → Prop}
    {b : E₀ → E₀ → Prop} {f : E → E₀} :
    Beats r b f ↔ ¬ ∀ p q, r p q → b (f p) (f q) := by
  refine ⟨fun h hp => not_beats_of_preserves hp h, fun h => ?_⟩
  refine (em (Beats r b f)).elim id fun hn => (h fun p q hr => ?_).elim
  exact (em (b (f p) (f q))).elim id fun hb => (hn ⟨p, q, hr, hb⟩).elim

/-- The set does not depend on how events are named: relabelling the first world by `g` just
composes identifications with `g`.  Only surjectivity of `g` is needed. -/
theorem beats_relabel {E' : Sort v} (g : E' → E) (hg : ∀ p, ∃ p', g p' = p)
    (r : E → E → Prop) (b : E₀ → E₀ → Prop) (f : E → E₀) :
    Beats (fun p q => r (g p) (g q)) b (fun p => f (g p)) ↔ Beats r b f := by
  constructor
  · intro ⟨p, q, hr, hb⟩
    exact ⟨g p, g q, hr, hb⟩
  · intro ⟨p, q, hr, hb⟩
    obtain ⟨p', rfl⟩ := hg p
    obtain ⟨q', rfl⟩ := hg q
    exact ⟨p', q', hr, hb⟩

/-- "Does not beat" gives back "within" only if influence in `b` satisfies double-negation
elimination.  Classical logic would hide this hypothesis. -/
theorem within_of_not_beats {r b : E → E → Prop} (dne : ∀ p q, ¬¬ b p q → b p q)
    (h : ¬ Beats r b id) : Within r b :=
  fun p q hr => dne p q fun hb => h ⟨p, q, hr, hb⟩

/-! ## Two fake speed-ups

Both compare a world with a relabelled copy of ITSELF.  They show that the identification
cannot be left implicit. -/

/-- Light cones in one space and one time dimension over the integers, seen from a frame in
which everything drifts by 2 units of space per unit of time.  Events are `(time, place)`. -/
def Drift (p q : Int × Int) : Prop :=
  -(q.1 - p.1) ≤ (q.2 - p.2) - 2 * (q.1 - p.1) ∧ (q.2 - p.2) - 2 * (q.1 - p.1) ≤ q.1 - p.1

/-- The same light cones without the drift. -/
def Still (p q : Int × Int) : Prop := -(q.1 - p.1) ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ q.1 - p.1

/-- Changing coordinates turns one exactly into the other: they are the same world. -/
theorem drift_is_still (p q : Int × Int) :
    Drift p q ↔ Still (p.1, p.2 - 2 * p.1) (q.1, q.2 - 2 * q.1) := by
  unfold Drift Still; dsimp only; omega

/-- Yet identifying events by coordinate name makes it look faster than light. -/
theorem drift_fakes_speedup : Beats Drift Still id :=
  ⟨(0, 0), (1, 3), by unfold Drift; decide, by unfold Still; decide⟩

/-- Two stations, `false` and `true`, each with its own clock.  Signals take 5 ticks between
them when the second clock has been set back by `s`. -/
def Stations (s : Int) (p q : Bool × Int) : Prop :=
  match p.1, q.1 with
  | false, false => p.2 ≤ q.2
  | true, true => p.2 ≤ q.2
  | false, true => p.2 + 5 ≤ q.2 + s
  | true, false => p.2 + s + 5 ≤ q.2

/-- At each station separately, the two worlds agree completely. -/
theorem stations_agree_locally (s : Int) (c : Bool) (t t' : Int) :
    Stations s (c, t) (c, t') ↔ Stations 0 (c, t) (c, t') := by
  cases c <;> exact Iff.rfl

/-- Resetting the second clock turns one into the other: they are the same world. -/
theorem stations_relabel (s : Int) (p q : Bool × Int) :
    Stations s p q ↔ Stations 0 (p.1, bif p.1 then p.2 + s else p.2)
      (q.1, bif q.1 then q.2 + s else q.2) := by
  obtain ⟨c, t⟩ := p; obtain ⟨c', t'⟩ := q
  cases c <;> cases c' <;> simp [Stations] <;> omega

/-- Yet it looks faster than light.  Agreement near each station is not enough: how the two
clocks are synchronized is a further input. -/
theorem clock_setting_fakes_speedup : Beats (Stations 3) (Stations 0) id :=
  ⟨(false, 0), (true, 2), show (0 : Int) + 5 ≤ 2 + 3 by decide,
    show ¬ (0 : Int) + 5 ≤ 2 + 0 by decide⟩

/-- The definition is not empty: a world with an influence that a world without any cannot
imitate is a robust speed-up, under every identification. -/
theorem robustlyBeats_nontrivial :
    RobustlyBeats (fun _ => True) (fun _ _ : Bool => True) (fun _ _ : Bool => False) :=
  fun _ _ => ⟨true, true, trivial, id⟩

/-! ## What transitivity buys -/

open Trunk (Chain)

/-- **Transitivity is exactly what makes "no local speed-up" imply "no global speed-up".**
This is an equivalence, so here the hypothesis is necessary, not merely used. -/
theorem local_to_global_iff_trans (b : E → E → Prop) :
    (∀ s, Within s b → Within (Chain s) b) ↔ ∀ p q t, b p q → b q t → b p t := by
  constructor
  · intro h p q t hpq hqt
    exact h b (fun _ _ h => h) p t (.cons hpq (.step hqt))
  · intro ht s hs p q hc
    induction hc with
    | step h => exact hs _ _ h
    | cons h _ ih => exact ht _ _ _ (hs _ _ h) ih

/-- **No return to the past**, the trunk theorem read for spacetime: if a clock never runs
backwards along an influence, no chain of influences reaches an earlier reading. -/
theorem no_return {influences : E → E → Prop} (clock : E → Int)
    (h : ∀ p q, influences p q → clock p ≤ clock q) {p q : E} (hq : clock q < clock p) :
    ¬ Chain influences p q :=
  Trunk.unreachable (le := (· ≤ ·)) (fun _ _ _ => Int.le_trans) clock h (Int.not_le.mpr hq)

end Warp.Causal
