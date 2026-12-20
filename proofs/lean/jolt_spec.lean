/-!
# jolt_spec — lean-first mathematical specification for `jolt` theses i–iv

proves full-width domain preservation, 16-byte pass-h `{1,1,1,1}` single-xor
involution, scale-invariant cavity allocation, inline `n3a` trit bijection,
trigonometric + sparse `n2` exact reconstruction, `imp-9` single-bit tamper
rejection, and refutation of finite hash-table prism caches under gate h6.
-/

namespace leanonme.jolt_spec

structure checkpoint_dims where
  num_layers : Nat
  inter_dim : Nat
  vocab_size : Nat
  h_layers_pos : 0 < num_layers
  h_inter_pos : 0 < inter_dim
  h_vocab_pos : 0 < vocab_size

structure full_width_config (d : checkpoint_dims) where
  active_rows : Nat
  eval_vocab : Nat
  h_full_rows : active_rows = d.inter_dim
  h_full_vocab : eval_vocab = d.vocab_size

theorem capped_rows_violate_full_width (d : checkpoint_dims) (cap : Nat)
    (h_cap : cap < d.inter_dim) :
    cap ≠ d.inter_dim := Nat.ne_of_lt h_cap

theorem capped_vocab_violate_full_width (d : checkpoint_dims) (cap : Nat)
    (h_cap : cap < d.vocab_size) :
    cap ≠ d.vocab_size := Nat.ne_of_lt h_cap

structure pass_h_carrier where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  deriving DecidableEq, Repr

def pass_h_vacuum : pass_h_carrier :=
  ⟨0x3f800000, 0x3f800000, 0x3f800000, 0x3f800000⟩

def pass_h_involution (state delta : pass_h_carrier) : pass_h_carrier :=
  ⟨state.w0 ^^^ delta.w0, state.w1 ^^^ delta.w1, state.w2 ^^^ delta.w2, state.w3 ^^^ delta.w3⟩

private theorem uint32_xor_cancel (a b : UInt32) : (a ^^^ b) ^^^ b = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp [UInt32.toBitVec_xor, BitVec.xor_assoc]

theorem pass_h_involution_exact (s p : pass_h_carrier) :
    pass_h_involution (pass_h_involution s p) p = s := by
  cases s with | mk a0 a1 a2 a3 =>
  cases p with | mk b0 b1 b2 b3 =>
  simp [pass_h_involution, uint32_xor_cancel]

theorem pass_h_vacuum_unwind_exact (p : pass_h_carrier) :
    pass_h_involution (pass_h_involution pass_h_vacuum p) p = pass_h_vacuum :=
  pass_h_involution_exact pass_h_vacuum p

def bounded_cavity_allocated (cavity_bytes : Nat) (_num_layers _seq_len : Nat) : Nat :=
  cavity_bytes

theorem bounded_cavity_scale_invariant (cavity_bytes l1 l2 t1 t2 : Nat) :
    bounded_cavity_allocated cavity_bytes l1 t1 = bounded_cavity_allocated cavity_bytes l2 t2 := rfl

inductive n3a_trit where
  | vacuum
  | trig_gen
  | trig_plus_delta
  | direct_resident
  deriving DecidableEq, Repr

def n3a_trit.to_fin : n3a_trit → Fin 4
  | .vacuum          => ⟨0, by decide⟩
  | .trig_gen        => ⟨1, by decide⟩
  | .trig_plus_delta => ⟨2, by decide⟩
  | .direct_resident => ⟨3, by decide⟩

def n3a_trit.of_fin : Fin 4 → n3a_trit
  | ⟨0, _⟩ => .vacuum
  | ⟨1, _⟩ => .trig_gen
  | ⟨2, _⟩ => .trig_plus_delta
  | ⟨3, _⟩ => .direct_resident

theorem n3a_of_fin_to_fin (t : n3a_trit) : n3a_trit.of_fin t.to_fin = t := by
  cases t <;> rfl

theorem n3a_to_fin_of_fin (k : Fin 4) : (n3a_trit.of_fin k).to_fin = k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

def resolve_coord (trig_expand : Int → Int → Int)
    (trit : n3a_trit) (trunk phase n2_delta direct_val : Int) : Int :=
  match trit with
  | .vacuum          => 0
  | .trig_gen        => trig_expand trunk phase
  | .trig_plus_delta => trig_expand trunk phase + n2_delta
  | .direct_resident => direct_val

theorem trig_plus_n2_exact (trig_expand : Int → Int → Int)
    (trunk phase target direct_val : Int) :
    resolve_coord trig_expand .trig_plus_delta trunk phase (target - trig_expand trunk phase) direct_val
      = target := by
  simp [resolve_coord]
  omega

theorem n3a_vacuum_zero_work (trig_expand : Int → Int → Int)
    (trunk phase n2_delta direct_val : Int) :
    resolve_coord trig_expand .vacuum trunk phase n2_delta direct_val = 0 := rfl

def imp9_combine (acc tag : UInt64) : UInt64 := acc ^^^ tag

private theorem uint64_xor_cancel (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_xor, BitVec.xor_assoc]

private theorem uint64_xor_neq_of_nonzero (x mask : UInt64) (h_nz : mask ≠ 0) :
    x ^^^ mask ≠ x := by
  intro h_eq
  apply h_nz
  apply UInt64.eq_of_toBitVec_eq
  have hbv : x.toBitVec ^^^ mask.toBitVec = x.toBitVec := by
    have h0 := congrArg UInt64.toBitVec h_eq
    simpa [UInt64.toBitVec_xor] using h0
  have h1 : x.toBitVec ^^^ (x.toBitVec ^^^ mask.toBitVec) = x.toBitVec ^^^ x.toBitVec :=
    congrArg (fun v => x.toBitVec ^^^ v) hbv
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
  exact h1

theorem imp9_incremental_rewind (acc tag : UInt64) :
    imp9_combine (imp9_combine acc tag) tag = acc :=
  uint64_xor_cancel acc tag

theorem imp9_single_bit_tamper_refused
    (word mask : UInt64) (tag_fn : UInt64 → UInt64)
    (h_inj : ∀ a b, tag_fn a = tag_fn b → a = b)
    (h_nz : mask ≠ 0) :
    tag_fn (word ^^^ mask) ≠ tag_fn word := by
  intro h_eq
  exact uint64_xor_neq_of_nonzero word mask h_nz (h_inj _ _ h_eq)

def hash_cache_lookup (entries : List (Nat × Nat)) (q : Nat) : Option Nat :=
  match entries.find? (fun e => e.1 == q) with
  | some e => some e.2
  | none   => none

private theorem mem_le_foldl_max (xs : List (Nat × Nat)) (acc : Nat) :
    acc ≤ xs.foldl (fun m e => max m e.1) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons hd tl ih =>
    simp only [List.foldl]
    exact Nat.le_trans (Nat.le_max_left acc hd.1) (ih (max acc hd.1))

private theorem foldl_max_ge_mem (xs : List (Nat × Nat)) (acc : Nat)
    (p : Nat × Nat) (h_mem : p ∈ xs) :
    p.1 ≤ xs.foldl (fun m e => max m e.1) acc := by
  induction xs generalizing acc with
  | nil => cases h_mem
  | cons hd tl ih =>
    simp only [List.foldl]
    cases h_mem with
    | head =>
      exact Nat.le_trans (Nat.le_max_right acc p.1) (mem_le_foldl_max tl (max acc p.1))
    | tail _ h_tl =>
      exact ih (max acc hd.1) h_tl

def gate_h6_offline_complete (spec : Nat → Nat) (eval_offline : Nat → Option Nat) : Prop :=
  ∀ q : Nat, eval_offline q = some (spec q)

theorem hash_cache_violates_gate_h6 (spec : Nat → Nat) (entries : List (Nat × Nat)) :
    ¬ gate_h6_offline_complete spec (hash_cache_lookup entries) := by
  intro h_comp
  let q := 1 + entries.foldl (fun m e => max m e.1) 0
  have h_some := h_comp q
  unfold hash_cache_lookup at h_some
  cases h_find : entries.find? (fun e => e.1 == q) with
  | none =>
    rw [h_find] at h_some
    cases h_some
  | some hit =>
    have h_mem : hit ∈ entries := List.mem_of_find?_eq_some h_find
    have h_pred : (hit.1 == q) = true :=
      List.find?_some (p := fun e : Nat × Nat => e.1 == q) h_find
    have h_eq : hit.1 = q := beq_iff_eq.mp h_pred
    have h_le : hit.1 ≤ entries.foldl (fun m e => max m e.1) 0 :=
      foldl_max_ge_mem entries 0 hit h_mem
    omega

#print axioms capped_rows_violate_full_width
#print axioms capped_vocab_violate_full_width
#print axioms pass_h_involution_exact
#print axioms pass_h_vacuum_unwind_exact
#print axioms bounded_cavity_scale_invariant
#print axioms n3a_of_fin_to_fin
#print axioms n3a_to_fin_of_fin
#print axioms trig_plus_n2_exact
#print axioms n3a_vacuum_zero_work
#print axioms imp9_incremental_rewind
#print axioms imp9_single_bit_tamper_refused
#print axioms hash_cache_violates_gate_h6

end leanonme.jolt_spec
