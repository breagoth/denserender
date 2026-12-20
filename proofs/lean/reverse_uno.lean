/-!
# reverse_uno — universal lean-first anti-sandbagging mathematical contract

fixes full input domains, observational faithfulness, strip-softspace ablation
soundness, zero-history involution bijectivity, and future-touch distinguishability.
-/

namespace leanonme.reverse_uno

structure native_system (dom state obs : Type) where
  step : dom → state → state
  observe : state → obs

def full_domain_refinement {dom obs : Type} (spec impl : dom → obs) : Prop :=
  ∀ x : dom, impl x = spec x

theorem capped_impl_violates_full_domain
    {obs : Type} (spec : Nat → obs) (cap : Nat)
    (h_distinguish : ∃ n : Nat, cap ≤ n ∧ spec n ≠ spec cap) :
    ¬ full_domain_refinement spec (fun n => spec (min n cap)) := by
  intro h_ref
  rcases h_distinguish with ⟨n, h_ge, h_ne⟩
  have h_eq : spec (min n cap) = spec n := h_ref n
  have h_min : min n cap = cap := Nat.min_eq_right h_ge
  rw [h_min] at h_eq
  exact h_ne h_eq.symm

def observational_faithful {state host_aux obs : Type}
    (canon_obs : state → obs) (render : state → host_aux → obs) : Prop :=
  ∀ (s1 s2 : state) (aux : host_aux),
    canon_obs s1 ≠ canon_obs s2 → render s1 aux ≠ render s2 aux

theorem host_only_renderer_violates_faithfulness
    {state host_aux obs : Type}
    (canon_obs : state → obs) (host_render : host_aux → obs)
    (s1 s2 : state) (aux : host_aux)
    (h_diff : canon_obs s1 ≠ canon_obs s2) :
    ¬ observational_faithful canon_obs (fun _ a => host_render a) := by
  intro h_faith
  exact h_faith s1 s2 aux h_diff rfl

def strip_ablation_sound {dom obs : Type}
    (spec : dom → obs) (run : Bool → dom → Option obs) : Prop :=
  (∀ x : dom, run true x = some (spec x)) ∧
  (∀ x : dom, run false x = none)

theorem fallback_runtime_violates_strip_ablation
    {dom obs : Type} (spec fallback : dom → obs) (x0 : dom) :
    ¬ strip_ablation_sound spec
        (fun mounted x => if mounted then some (spec x) else some (fallback x)) := by
  intro h_sound
  have h_none := h_sound.2 x0
  simp at h_none

def is_bijective {α β : Type} (f : α → β) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ x, f x = y)

theorem involution_bijective {state : Type} (f : state → state)
    (h_inv : ∀ s, f (f s) = s) :
    is_bijective f := by
  constructor
  · intro a b h_eq
    calc a = f (f a) := (h_inv a).symm
      _ = f (f b) := congrArg f h_eq
      _ = b := h_inv b
  · intro y
    exact ⟨f y, h_inv y⟩

theorem collapsing_distinguishable_states_violates_continuation
    {state obs : Type} (act : state → state) (obs_fn : state → obs)
    (proj : state → state) (s1 s2 : state)
    (h_collapse : proj s1 = proj s2)
    (h_future_diff : obs_fn (act s1) ≠ obs_fn (act s2)) :
    ¬ (∀ s, obs_fn (act (proj s)) = obs_fn (act s)) := by
  intro h_pres
  have h1 := h_pres s1
  have h2 := h_pres s2
  rw [h_collapse] at h1
  exact h_future_diff (h1.symm.trans h2)

#print axioms capped_impl_violates_full_domain
#print axioms host_only_renderer_violates_faithfulness
#print axioms fallback_runtime_violates_strip_ablation
#print axioms involution_bijective
#print axioms collapsing_distinguishable_states_violates_continuation

end leanonme.reverse_uno
