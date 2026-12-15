import ForShor.Extensions.W1.Proofs.Run
import ForShor.Extensions.VE2.WinRelabel

/-! The ideal primitive has a ket formula only below N. For deferred measurement
we need blocks commuting with the address on *all* states. Realize the block on
the clean subspace by three ordinary XOR lookups (temporary L1, scratch L5).
These are witnesses to block diagonality, not part of either execution. -/
namespace Shor.VE2.IdealCF
open W1 W1.Chain W1.Frame W1.Step W1.Lookup

variable {η : ℝ} (B : ChainBase η)

def clean {Basis : Type*} [RegEncoding Basis] (b : Basis) : Prop :=
  RegEncoding.toNat B.env.data.active b < B.env.N ∧
  RegEncoding.toNat B.L1 b = 0 ∧ RegEncoding.toNat B.L5 b = 0

def away (q : ℕ) : Prop :=
  q ∉ B.env.data.active.qubits ∧ q ∉ B.L1.qubits ∧ q ∉ B.L5.qubits

private theorem d1 : B.env.data.active.qubits.Disjoint B.L1.qubits :=
  fun _ hd h => B.L_data (List.mem_append_left _ h) (List.mem_append_left _ hd)

private theorem d5 : B.env.data.active.qubits.Disjoint B.L5.qubits :=
  fun _ hd h => B.L_data (List.mem_append_right _ h) (List.mem_append_left _ hd)

private def mul (N c x : ℕ) := c * x % N

private noncomputable def undo (N c y : ℕ) := by
  classical
  exact if h : ∃ x, x < N ∧ mul N c x = y then h.choose else 0

private theorem undo_lt {N : ℕ} (hN : 0 < N) (c y : ℕ) : undo N c y < N := by
  unfold undo
  split
  · next h => exact h.choose_spec.1
  · exact hN

private theorem undo_mul {N c x : ℕ} (hc : Nat.Coprime c N) (hx : x < N) :
    undo N c (mul N c x) = x := by
  have h : ∃ z, z < N ∧ mul N c z = mul N c x := ⟨x, hx, rfl⟩
  rw [undo, dite_eq_left h]
  have he : c * h.choose ≡ c * x [MOD N] := h.choose_spec.2
  exact (he.cancel_left_of_coprime hc.symm).eq_of_lt_of_lt h.choose_spec.1 hx

/-- `(x,0) → (x,y) → (y,y) → (y,0)` where `y = c*x mod N`. -/
noncomputable def block (c : ℕ) : Gate :=
  lookupGate B.env.data.active B.L1 B.L5 (mul B.env.N c) ;;
  lookupGate B.L1 B.env.data.active B.L5 (fun y => undo B.env.N c y ^^^ y) ;;
  lookupGate B.env.data.active B.L1 B.L5 id

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem block_ket {c : ℕ} (hc : Nat.Coprime c B.env.N) (b : qs.Basis) (hb : clean B b) :
    qs.eval (block B c) (qs.ket b) = qs.ket (RegEncoding.writeNat B.env.data.active
      (mul B.env.N c (RegEncoding.toNat B.env.data.active b)) b) := by
  have hN : 0 < B.env.N := lt_trans zero_lt_one B.env.modulus_gt_one
  have hcap := B.env.data_capacity
  have hs : ASize B.L1 = ASize B.env.data.active := congrArg (2 ^ ·) B.L1_width
  have hw : B.env.data.active.width ≤ B.L5.width + 1 := by rw [B.L5_width]; exact Nat.le_succ _
  have hw' : B.L1.width ≤ B.L5.width + 1 := by rw [B.L1_width, B.L5_width]; exact Nat.le_succ _
  have hmul : ∀ x, mul B.env.N c x < ASize B.L1 := by
    intro x
    rw [hs]
    exact lt_of_lt_of_le (Nat.mod_lt _ hN) hcap
  have hundo : ∀ y < 2 ^ B.L1.width, undo B.env.N c y ^^^ y < ASize B.env.data.active := by
    intro y hy
    exact xor_lt_ASize _ (lt_of_lt_of_le (undo_lt hN c y) hcap) (by rw [← hs]; exact hy)
  obtain ⟨hx, ht, ha⟩ := hb
  rw [block, Frame.eval_seq, Frame.eval_seq,
    eval_lookupGate_ket _ _ _ _ (d1 B) (d5 B) B.L15 hw (fun x _ => hmul x) _ ha,
    eval_lookupGate_ket _ _ _ _ (d1 B).symm B.L15 (d5 B) hw' hundo _
      (by rw [toNat_xorWrite_disjoint (List.Disjoint.symm B.L15), ha]),
    eval_lookupGate_ket _ _ _ _ (d1 B) (d5 B) B.L15 hw (fun x hx => by rw [hs]; exact hx) _
      (by rw [toNat_xorWrite_disjoint (d5 B).symm, toNat_xorWrite_disjoint (List.Disjoint.symm B.L15), ha])]
  simp only [xorWrite, ht, Nat.zero_xor, RegEncoding.toNat_writeNat_of_lt _ _ _ (hmul _),
    undo_mul hc hx, toNat_writeNat_disjoint (d1 B), Nat.xor_xor_cancel_left, id_eq]
  have hy := hmul (RegEncoding.toNat B.env.data.active b)
  rw [hs] at hy
  rw [RegEncoding.toNat_writeNat_of_lt _ _ _ hy, toNat_writeNat_disjoint (d1 B).symm,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (hmul _), Nat.xor_self,
    RegEncoding.writeNat_comm_of_disjoint B.L1 _ (d1 B).symm, writeNat_overwrite_same_reg,
    ← ht, RegEncoding.writeNat_toNat]

theorem block_preserves {c : ℕ} (hc : Nat.Coprime c B.env.N) (φ : qs.State)
    (h : CleanClosure (clean B) φ) : CleanClosure (clean B) (qs.eval (block B c) φ) := by
  refine cc_map (evalL _) (fun b hb => ?_) h
  rw [evalL_apply, block_ket B hc b hb]
  have hy : mul B.env.N c (RegEncoding.toNat B.env.data.active b) < B.env.N :=
    Nat.mod_lt _ (lt_trans zero_lt_one B.env.modulus_gt_one)
  apply CleanClosure.ket
  rw [clean, RegEncoding.toNat_writeNat_of_lt _ _ _ (lt_of_lt_of_le hy B.env.data_capacity),
    toNat_writeNat_disjoint (d1 B).symm, toNat_writeNat_disjoint (d5 B).symm]
  exact ⟨hy, hb.2⟩

variable [LowerGateClass qs] [MeasureClass qs]

private theorem lookup_off (A L anc : Reg) (T : ℕ → ℕ) (Q : List ℕ)
    (ha : ∀ q ∈ A.qubits, q ∉ Q) (hl : ∀ q ∈ L.qubits, q ∉ Q)
    (hs : ∀ q ∈ anc.qubits, q ∉ Q) (hw : A.width ≤ anc.width + 1) (hp : 0 < A.width) :
    ActsOff qs (lookupGate A L anc T) Q := by
  have avoids := n45_lookupGates_avoids A L anc T Q ha hl hs hw hp
  rw [lookupGate, ite_eq_right (ne_of_gt hp)]
  apply sf_N3_actsOff_of_frame
  · apply sf_seqList_noIdeal
    intro g hg
    have h := avoids g hg
    cases g <;> first | rfl | exact h.elim
  · intro q hq hmem
    obtain ⟨g, hg, hgq⟩ := sf_seqList_support _ _ hmem
    have h := avoids g hg
    cases g <;> try exact h.elim
    all_goals
      simp only [Gate.support, Gate.writes, Gate.reads, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, Avoids] at h hgq
      first | subst q; exact h hq | rcases hgq with rfl | rfl | rfl <;> tauto

theorem block_off (c : ℕ) (Q : List ℕ) (hq : ∀ q ∈ Q, away B q) : ActsOff qs (block B c) Q := by
  have hd : ∀ q ∈ B.env.data.active.qubits, q ∉ Q := fun q h e => (hq q e).1 h
  have ht : ∀ q ∈ B.L1.qubits, q ∉ Q := fun q h e => (hq q e).2.1 h
  have ha : ∀ q ∈ B.L5.qubits, q ∉ Q := fun q h e => (hq q e).2.2 h
  have hw : B.env.data.active.width ≤ B.L5.width + 1 := by rw [B.L5_width]; exact Nat.le_succ _
  have hw' : B.L1.width ≤ B.L5.width + 1 := by rw [B.L1_width, B.L5_width]; exact Nat.le_succ _
  have hp : 0 < regSize B.env.data.active := by
    by_contra! hn
    have h := lt_of_lt_of_le B.env.modulus_gt_one B.env.data_capacity
    rw [ASize, Nat.eq_zero_of_le_zero hn, pow_zero] at h
    exact lt_irrefl _ h
  have hp' : 0 < B.L1.width := by rwa [B.L1_width]
  unfold block
  repeat' apply WindowEq.actsOff_seq
  · exact lookup_off _ _ _ _ _ hd ht ha hw hp
  · exact lookup_off _ _ _ _ _ ht hd ha hw' hp'
  · exact lookup_off _ _ _ _ _ hd ht ha hw hp

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem clean_free (Q : List ℕ) (hq : ∀ q ∈ Q, away B q) : Unconstrained qs (clean B) Q := by
  intro q hm b hb
  obtain ⟨hd, ht, ha⟩ := hq q hm
  rw [clean, toNat_flipB hd, toNat_flipB ht, toNat_flipB ha]
  exact hb

omit [LowerGateClass qs] in
/-- A physical or virtual window can use the same data-only blocks. -/
theorem diagonal (s : W1.Setup η) (hd : s.env.data.active = B.env.data.active)
    (hn : s.env.N = B.env.N) : BlockDiagOn qs (clean B) s.A s.idealWindow (fun v => block B (s.K v)) := by
  intro φ hφ
  induction hφ with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [eval_add, map_add, ih₁, ih₂, Finset.sum_add_distrib]
  | smul a _ ih => simp only [eval_smul, map_smul, ih, Finset.smul_sum]
  | ket b hb =>
    have hx : RegEncoding.toNat s.env.data.active b < s.env.N := by rw [hd, hn]; exact hb.1
    have hc : Nat.Coprime (s.K (RegEncoding.toNat s.A b)) B.env.N := by rw [← hn]; exact s.K_coprime _
    rw [Finset.sum_eq_single (RegEncoding.toNat s.A b)]
    · rw [MeasureClass.measProj_ket, ite_eq_left rfl, block_ket B hc b hb, W1.Setup.idealWindow,
        s.ideal_prefix b hx _ le_rfl, mul, W1.Setup.K, Finset.prod_filter, hd, hn, Nat.mod_mul_mod]
    · intro v _ hv
      rw [MeasureClass.measProj_ket, ite_eq_right (Ne.symm hv), Frame.eval_zero]
    · exact fun hn' => absurd (Finset.mem_range.mpr (RegEncoding.toNat_lt_ASize s.A b)) hn'

end Shor.VE2.IdealCF

#print axioms Shor.VE2.IdealCF.block_off
#print axioms Shor.VE2.IdealCF.block_preserves
#print axioms Shor.VE2.IdealCF.diagonal
