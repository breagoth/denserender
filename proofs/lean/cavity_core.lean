import jolt_spec

/-!
# cavity_core — mandatory reversible particle-cavity carrier and anti-hijack theorems

binds every lean-first specification directly to one concrete reversible particle
cavity (`pass_h_carrier` + `pbit` coordinate + `liquidlight` signed optical
exchange + `softshell` reactive node overlay on one shared generation). proves
that generic `List` `.tail` undo, irreversible key-overwrite stores, and
decoupled host dispatchers cannot inhabit a lawful `cavity_transition`.
-/

namespace leanonme.cavity_core

open leanonme.jolt_spec

/-- concrete unified reversible cavity binding soft(er)space, liquidlight, and softshell
    to one committed generation and signed phase with zero exterior history bytes. -/
structure unified_cavity where
  particle : pass_h_carrier
  trit : n3a_trit
  pbit_bank : Nat
  pbit_offset : Nat
  n2_overlay : pass_h_carrier
  n5_branch : pass_h_carrier
  light_accum : Int
  shell_cell : pass_h_carrier
  cavity_gen : UInt64
  light_gen : UInt64
  shell_gen : UInt64
  signed_phase : Int
  exterior_history_bytes : Nat
  deriving DecidableEq, Repr

/-- invariant tying soft(er)space, liquidlight, and softshell to one committed generation
    with zero exterior history storage. -/
def cavity_confined (s : unified_cavity) : Prop :=
  s.light_gen = s.cavity_gen ∧
  s.shell_gen = s.cavity_gen ∧
  s.exterior_history_bytes = 0

/-- every lawful transition in any lean model must inhabit `cavity_transition`, proving
    exact two-sided invertibility inside the cavity with zero exterior history bytes. -/
structure cavity_transition where
  fwd : unified_cavity → unified_cavity
  rev : unified_cavity → unified_cavity
  h_left_inv : ∀ s, rev (fwd s) = s
  h_right_inv : ∀ s, fwd (rev s) = s
  h_preserves_confinement : ∀ s, cavity_confined s → cavity_confined (fwd s)

/-- exact reversible n2 xor + liquidlight signed accumulator + softshell cell overlay step
    advancing all three subsystems on one committed generation and signed phase. -/
def coupled_step_fwd (dp dshell : pass_h_carrier) (dlight dphase : Int) (dgen : UInt64)
    (s : unified_cavity) : unified_cavity :=
  { s with
    particle := pass_h_involution s.particle dp
    n2_overlay := pass_h_involution s.n2_overlay dp
    light_accum := s.light_accum + dlight
    shell_cell := pass_h_involution s.shell_cell dshell
    cavity_gen := s.cavity_gen + dgen
    light_gen := s.light_gen + dgen
    shell_gen := s.shell_gen + dgen
    signed_phase := s.signed_phase + dphase }

def coupled_step_rev (dp dshell : pass_h_carrier) (dlight dphase : Int) (dgen : UInt64)
    (s : unified_cavity) : unified_cavity :=
  { s with
    particle := pass_h_involution s.particle dp
    n2_overlay := pass_h_involution s.n2_overlay dp
    light_accum := s.light_accum - dlight
    shell_cell := pass_h_involution s.shell_cell dshell
    cavity_gen := s.cavity_gen - dgen
    light_gen := s.light_gen - dgen
    shell_gen := s.shell_gen - dgen
    signed_phase := s.signed_phase - dphase }

/-- theorem c0: the coupled pass-h + liquidlight + softshell step is an exact
    two-sided reversible `cavity_transition` preserving confinement with 0 history bytes. -/
def coupled_cavity_transition (dp dshell : pass_h_carrier) (dlight dphase : Int) (dgen : UInt64) :
    cavity_transition where
  fwd := coupled_step_fwd dp dshell dlight dphase dgen
  rev := coupled_step_rev dp dshell dlight dphase dgen
  h_left_inv := by
    intro s
    cases s
    simp [coupled_step_fwd, coupled_step_rev, pass_h_involution_exact]
  h_right_inv := by
    intro s
    cases s
    simp [coupled_step_fwd, coupled_step_rev, pass_h_involution_exact]
  h_preserves_confinement := by
    intro s h
    rcases h with ⟨hl, hs, hz⟩
    refine ⟨?_, ?_, hz⟩
    · simp [coupled_step_fwd, hl]
    · simp [coupled_step_fwd, hs]

/-- theorem c1 (anti-hijack: refutes generic list `.tail` undo / list-based continuation):
    `List.tail` maps distinct states `[]` and `[x]` to identical output `[]`, so no inverse
    exists and no list-tail continuation can inhabit a reversible cavity transition. -/
theorem list_tail_undo_not_injective {α : Type} (x : α) :
    ¬ (∃ inv : List α → List α, ∀ xs : List α, inv xs.tail = xs) := by
  rintro ⟨inv, h_inv⟩
  have h0 : inv ([] : List α) = [] := h_inv []
  have h1 : inv ([] : List α) = [x] := h_inv [x]
  have h_eq : ([] : List α) = [x] := h0.symm.trans h1
  cases h_eq

/-- theorem c2 (anti-hijack: refutes irreversible conventional key-overwrite stores):
    replacing the stored value at key `k` with `v` (`fun q => if q == k then v else s q`)
    collapses distinct prior states `fun _ => v1` and `fun _ => v2` (`v1 ≠ v2`), so no
    inverse exists without exterior history. -/
theorem overwrite_store_not_injective {key_ty val_ty : Type} [DecidableEq key_ty]
    (k : key_ty) (v v1 v2 : val_ty) (h_ne : v1 ≠ v2) :
    let write_fn := fun (s : key_ty → val_ty) (q : key_ty) => if q = k then v else s q
    ¬ (∃ inv : (key_ty → val_ty) → (key_ty → val_ty),
        ∀ s : key_ty → val_ty, inv (write_fn s) = s) := by
  intro write_fn
  rintro ⟨inv, h_inv⟩
  let s1 : key_ty → val_ty := fun q => if q = k then v1 else v
  let s2 : key_ty → val_ty := fun q => if q = k then v2 else v
  have h_same : write_fn s1 = write_fn s2 := by
    funext q
    by_cases hq : q = k
    · simp [write_fn, hq]
    · simp [write_fn, s1, s2, hq]
  have h_s12 : s1 = s2 := by
    calc s1 = inv (write_fn s1) := (h_inv s1).symm
      _ = inv (write_fn s2) := congrArg inv h_same
      _ = s2 := h_inv s2
  have h_at_k := congrFun h_s12 k
  simp [s1, s2] at h_at_k
  exact h_ne h_at_k

/-- theorem c3 (anti-hijack: refutes decoupled host renderers or standalone dispatchers):
    if an operation advances `cavity_gen` without advancing `light_gen` or `shell_gen`
    by the same delta, it breaks `cavity_confined`. -/
theorem decoupled_generation_breaks_confinement (s : unified_cavity) (dgen : UInt64)
    (h_conf : cavity_confined s) (h_nz : dgen ≠ 0) :
    ¬ cavity_confined { s with cavity_gen := s.cavity_gen + dgen } := by
  rintro ⟨hl, _, _⟩
  have h_eq : s.cavity_gen + dgen = s.cavity_gen := by
    simpa [h_conf.1] using hl.symm
  have h_sub : (s.cavity_gen + dgen) - s.cavity_gen = s.cavity_gen - s.cavity_gen :=
    congrArg (fun x => x - s.cavity_gen) h_eq
  apply h_nz
  apply UInt64.eq_of_toBitVec_eq
  have hbv := congrArg UInt64.toBitVec h_sub
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.sub_self] at hbv
  rw [BitVec.add_comm, BitVec.add_sub_cancel] at hbv
  simpa using hbv

#print axioms coupled_cavity_transition
#print axioms list_tail_undo_not_injective
#print axioms overwrite_store_not_injective
#print axioms decoupled_generation_breaks_confinement

end leanonme.cavity_core
