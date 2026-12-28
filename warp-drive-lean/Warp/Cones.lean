import Warp.Causal

/-!
# Level 2: directions of motion and light cones

No imports beyond level 1.

* `T x`: the possible directions of motion at the event `x`.  Any type, varying with `x`.
* `P`: the possible paths.  `src`, `tgt` are the ends of a path; `pos` and `vel` are where it is
  and which way it is going at parameter `t : I`.
* `C x`: the directions at `x` allowed by the light cone.  Any condition at all.

Not assumed: smoothness, continuity, linearity of `T x`, that a cone is convex or even a cone,
that `I` is an interval or is ordered, or that `vel` is a derivative of `pos`.
-/

namespace Warp.Cones

universe u v w x

variable {E : Sort u} {T : E → Sort v} {P : Sort w} {I : Sort x}
  (src tgt : P → E) (pos : P → I → E) (vel : ∀ γ t, T (pos γ t))

/-- The level 1 structure produced by a cone field: `p` influences `q` if an allowed path joins
them. -/
def Reach (C : ∀ x, T x → Prop) (p q : E) : Prop :=
  ∃ γ, src γ = p ∧ tgt γ = q ∧ ∀ t, C _ (vel γ t)

/-- Wider cones allow at least as much influence. -/
theorem reach_mono {C C₀ : ∀ x, T x → Prop} (h : ∀ x d, C x d → C₀ x d) :
    Causal.Within (Reach src tgt pos vel C) (Reach src tgt pos vel C₀) :=
  fun _ _ ⟨γ, hs, ht, hC⟩ => ⟨γ, hs, ht, fun t => h _ _ (hC t)⟩

/-- **Every speed-up needs tipped light cones.**  If `q` is out of reach for the comparison
cones `C₀`, then every path that gets there breaks out of `C₀` somewhere. -/
theorem leaves_comparison_cones {C₀ : ∀ x, T x → Prop} {p q : E}
    (h : ¬ Reach src tgt pos vel C₀ p q) (γ : P) (hs : src γ = p) (ht : tgt γ = q) :
    ¬ ∀ t, C₀ _ (vel γ t) :=
  fun hC => h ⟨γ, hs, ht, hC⟩

/-- The same fact for the whole world: beating `C₀` forces `C` outside `C₀`. -/
theorem cones_not_within_of_beats {C C₀ : ∀ x, T x → Prop}
    (h : Causal.Beats (Reach src tgt pos vel C) (Reach src tgt pos vel C₀) id) :
    ¬ ∀ x d, C x d → C₀ x d :=
  fun hw => Causal.not_beats_of_preserves (f := id) (reach_mono src tgt pos vel hw) h

/-- The converse fails: widening the cones need not speed anything up.  Here the only path
never points in the newly allowed direction. -/
theorem wider_cones_need_not_beat :
    ∃ C C₀ : Unit → Bool → Prop, (¬ ∀ x d, C x d → C₀ x d) ∧
      ¬ Causal.Beats
        (Reach (fun _ : Unit => ()) (fun _ => ()) (fun _ (_ : Unit) => ()) (fun _ _ => true) C)
        (Reach (fun _ : Unit => ()) (fun _ => ()) (fun _ (_ : Unit) => ()) (fun _ _ => true) C₀)
        id :=
  ⟨fun _ _ => True, fun _ d => d = true, fun h => Bool.noConfusion (h () false trivial),
    fun ⟨_, _, _, h⟩ => h ⟨(), rfl, rfl, fun _ => rfl⟩⟩

end Warp.Cones
