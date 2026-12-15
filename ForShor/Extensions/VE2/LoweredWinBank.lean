import ForShor.Extensions.VE2.LoweredWinFrames
import ForShor.Extensions.VE2.ScratchReadout
import ForShor.Extensions.VE2.Proofs.QroamConj

/-! Entry and exit of Q1's actual compact window. Only scratch is clean;
the address, data, carry and work may have arbitrary values. -/
namespace Shor.VE2.Native.RunLayout
open W1.Pieces W1.Frame

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis]

private theorem scratch_sub (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    R.scratchWires S i ⊆ R.pgBits (S i) := by
  intro q hq
  simp only [scratchWires, auxScratch, pgBits, List.mem_append, List.mem_cons] at hq ⊢
  tauto

private theorem Linked.pg_cat_free (h : R.Linked S) (hi : i < R.sched.length) :
    (R.pgBits (S i)).Disjoint R.cat.qubits := by
  intro q hq hc
  have w := h.window i hi
  have hp : q ∉ R.hp.qubits := fun hm =>
    (List.nodup_append.mp h.shape.nodup).2.2 _ (List.mem_append_left _ (List.mem_append_right _ hc)) _ hm rfl
  apply h.separation hi (List.mem_append_left _ hc)
  rw [pgBits, w.bank, w.flag] at hq
  simp only [compactWires, privateWires, List.mem_append, List.mem_cons] at hq ⊢
  tauto

private theorem Linked.pg_write_cat (h : R.Linked S) (hi : i < R.sched.length) (f : ℕ → ℕ)
    (b : qs.Basis) (k : ℕ) (hb : R.pgScratch (S i) qs f b) :
    R.pgScratch (S i) qs f (RegEncoding.writeNat R.cat k b) :=
  pgScratch_reads R (S i) f b _ (fun q hq => agree_writeNat R.cat k b q (h.pg_cat_free hi hq)) hb

private theorem Linked.pg_write_bank (h : R.Linked S) (hi : i < R.sched.length) {f g : ℕ → ℕ}
    (b : qs.Basis) (hb : R.pgScratch (S i) qs f b)
    (hv : g (RegEncoding.toNat (S i).w.A b) < ASize (S i).bank) :
    R.pgScratch (S i) qs g (RegEncoding.writeNat (S i).bank (g (RegEncoding.toNat (S i).w.A b)) b) := by
  have w := h.window i hi
  obtain ⟨u⟩ := w.signed
  have hp : R.hp.qubits.Disjoint (S i).bank.qubits := fun _ hq hbk =>
    h.separation hi (List.mem_append_right _ hq) (by simp [compactWires, hbk])
  have hf : R.flag ∉ (S i).bank.qubits := by
    rw [w.flag]
    exact fun hq => (S i).bank_own _ hq own_f
  unfold pgScratch Setup.U4Clean at hb ⊢
  rw [w.bank, RegEncoding.toNat_writeNat_of_lt _ _ _ hv,
    W1.Lookup.toNat_writeNat_disjoint (S i).bank_A.symm,
    W1.Lookup.toNat_writeNat_disjoint hp, RegEncoding.bit_writeNat_out _ _ _ _ hf,
    W1.Lookup.toNat_writeNat_disjoint (S i).bank_anc.symm,
    RegEncoding.bit_writeNat_out _ _ _ _ (S i).fq_bank,
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).acc) (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).pad) (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).car) (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1)]
  exact ⟨hb.1, rfl, hb.2.2⟩

private theorem Linked.erase_ket (h : R.Linked S) (hi : i < R.sched.length) (b : qs.Basis)
    (hb : R.pgScratch (S i) qs (S i).B b) : (S i).sf_P qs b := by
  refine ⟨?_, hb.2.2.2.1, hb.2.2.2.2.1⟩
  rw [← (h.window i hi).bank]
  exact hb.2.1

private theorem lease_zero {b : qs.Basis} {r : Reg} (hp : RegEncoding.toNat R.hp b = 0)
    (hr : r.qubits ⊆ R.hp.qubits) : RegEncoding.toNat r b = 0 :=
  W1.Setup.toNat_zero_of_bits r fun q hq => W1.Setup.bits_zero_of_toNat_zero _ hp q (hr hq)

variable [LowerGateClass qs]

/-- The clean inputs of both lookup implementations (`aLk_of`'s final argument). -/
theorem Linked.win_lookup_domain (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 1 φ) : CleanClosure (fun b => RegEncoding.toNat (S i).bank b = 0 ∧
      RegEncoding.toNat (R.hp.take (R.sched.getD i 0 - R.k - 1)) b = 0 ∧
      RegEncoding.toNat (S i).w.anc b = 0) φ := by
  rw [R.winInv_empty S i 1 (by decide)] at hφ
  have hc := Prep.cc (h.pg_write_cat hi (fun _ => 0)) hφ
  rw [← (h.window i hi).bank]
  exact W1.Step.cc_mono (fun _ hb => ⟨hb.2.1, lease_zero hb.1 (fun _ ht => List.mem_of_mem_take ht),
    hb.2.2.2.1⟩) hc

theorem Linked.win_p11z (_h : R.Linked S) (_hi : i < R.sched.length) :
    R.winInv qs S i 12 0 := Boundary.zero R S i

/-- The loaded state meets P19's domain and both native erase leases (`WinHyp.aE`). -/
theorem Linked.win_aE (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 11 φ) :
    CleanClosure (fun b => (S i).sf_P qs b ∧ RegEncoding.toNat (R.eOh (R.sched.getD i 0)) b = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) b = 0) φ := by
  rw [R.winInv_loaded S i 11 (by decide)] at hφ
  have hc := Prep.cc (h.pg_write_cat hi (S i).B) hφ
  exact W1.Step.cc_mono (fun b hb => ⟨h.erase_ket hi b hb,
    lease_zero hb.1 (fun _ ht => List.mem_of_mem_take ht),
    lease_zero hb.1 (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))⟩) hc

variable [GateSemanticsFacts qs] [MeasureClass qs]

private theorem boundary_H {r : Reg} (hd : ∀ q ∈ r.qubits, q ∉ R.cat.qubits ∧ q ∉ R.scratchWires S i)
    {φ : qs.State} (hφ : R.Boundary qs S i φ) : R.Boundary qs S i (qs.eval (H_reg r) φ) := by
  refine GradFrame.Prepared.gate (Q := R.Scratch qs S i) (H_reg_noIdeal r) ?_ ?_ hφ
  · intro q hq hm
    simp only [Gate.support, H_reg_reads, List.append_nil] at hm
    exact (hd q (H_reg_writes _ hm)).1 hq
  · intro x y he
    rw [scratch_iff, scratch_iff]
    exact forall_congr' fun q => forall_congr' fun hq => by
      rw [he q (fun hw => (hd q (H_reg_writes _ hw)).2 hq)]

private theorem Linked.boundary_work (h : R.Linked S) (hi : i < R.sched.length)
    {φ : qs.State} (hφ : R.Boundary qs S i φ) : R.Boundary qs S i (qs.eval (S i).w.GH φ) := by
  refine boundary_H (r := (S i).w.env.work.active) ?_ hφ
  intro q hq
  have hw : q ∈ (S i).workQ ++ (S i).dcQ := List.mem_append_left _ (List.mem_reverse.mpr hq)
  exact ⟨fun hc => h.pg_disjoint hi (List.mem_append_left _ hc) hw,
    fun hs => h.pg_disjoint hi (List.mem_append_right _ (scratch_sub R S i hs)) hw⟩

theorem Linked.win_p0 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 0 φ) :
    R.winInv qs S i 1 (qs.eval (S i).w.GH (qs.eval (H_reg (S i).w.A) φ)) := by
  refine h.boundary_work hi (boundary_H ?_ hφ)
  intro q hq
  rw [← (h.window i hi).addr] at hq
  exact h.pool_free hi (List.mem_of_mem_take hq)

theorem Linked.win_p12 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 12 φ) : R.winInv qs S i 13 (qs.eval (Gate.adj (S i).w.GH) φ) := by
  have he : qs.eval (Gate.adj (S i).w.GH) φ = qs.eval (S i).w.GH φ := by
    conv_lhs => rw [← Hreg_invol (S i).w.env.work.active φ]
    exact GateSemanticsCore.eval_adj_apply _ _
  rw [he]
  exact h.boundary_work hi hφ

-- The ket laws are conditional. Apply them to each catalyst summand, where
-- the input predicate still holds, and keep the unprepared output as witness.
omit [MeasureClass qs] in
private theorem Linked.bank_step (h : R.Linked S) (hi : i < R.sched.length)
    (G : Gate) (f g : ℕ → ℕ)
    (fit : ∀ b : qs.Basis, g (RegEncoding.toNat (S i).w.A b) < ASize (S i).bank)
    (ket : ∀ b : qs.Basis, R.pgScratch (S i) qs f b → qs.eval G (qs.ket b) =
      qs.ket (RegEncoding.writeNat (S i).bank (g (RegEncoding.toNat (S i).w.A b)) b))
    {φ : qs.State} (hφ : Prep qs R.cat (R.pgScratch (S i) qs f) φ) :
    Prep qs R.cat (R.pgScratch (S i) qs g) (qs.eval G φ) := by
  have hd : (S i).bank.qubits.Disjoint R.cat.qubits := fun _ hb hc =>
    h.separation hi (List.mem_append_left _ hc) (by simp [compactWires, hb])
  have ha : (S i).w.A.qubits.Disjoint R.cat.qubits := fun _ hq hc =>
    h.separation hi (List.mem_append_left _ hc) (by simp [compactWires, hq])
  obtain ⟨χ, hχ, rfl⟩ := hφ
  refine ⟨qs.eval G χ, ?_⟩
  induction hχ with
  | zero =>
    simp only [QSemantics.eval_zero, MGate.lowGate_evalL_zero_state, and_true]
    exact .zero
  | add _ _ x y =>
    simp only [LowerGateClass.evalL_add, QSemantics.eval_add, x.2, y.2, and_true]
    exact .add x.1 y.1
  | smul a _ x =>
    simp only [LowerGateClass.evalL_smul, QSemantics.eval_smul, x.2, and_true]
    exact .smul a x.1
  | ket b hb =>
    have hz : RegEncoding.toNat R.cat (RegEncoding.writeNat (S i).bank
        (g (RegEncoding.toNat (S i).w.A b)) b) = 0 :=
      (W1.Lookup.toNat_writeNat_disjoint hd.symm _ b).trans hb.1
    rw [ket b hb.2]
    refine ⟨.ket _ ⟨hz, h.pg_write_bank hi b hb.2 (fit b)⟩, ?_⟩
    rw [Reference.ve_p8_prep qs R.cat b hb.1, Reference.ve_p8_prep qs R.cat _ hz]
    unfold Grad.gradState
    rw [Grad.sf_eval_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [QSemantics.eval_smul, ket _ (h.pg_write_cat hi f b k hb.2),
      W1.Lookup.toNat_writeNat_disjoint ha, RegEncoding.writeNat_comm_of_disjoint _ R.cat hd]

/-- P5 lookup, retaining the full bank/address correlation. -/
theorem Linked.win_p1 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 1 φ) : R.winInv qs S i 2 (qs.eval (S i).qroamG φ) := by
  rw [R.winInv_empty S i 1 (by decide)] at hφ
  rw [R.winInv_loaded S i 2 (by decide)]
  refine h.bank_step hi _ (fun _ => 0) (S i).B ?_ ?_ hφ
  · intro b
    rw [(S i).sf_N1_junk qs b]
    exact (S i).sf_J_lt qs b
  · intro b hb
    rw [(S i).sf_N1_junk qs b]
    apply (S i).sf_N2a qs b
    rw [Setup.sf_Z0, ← (h.window i hi).bank]
    exact ⟨hb.2.1, hb.2.2.2.1⟩

/-- P19 uncompute on the loaded domain, with the branch scalar left arbitrary. -/
theorem Linked.win_p11 (h : R.Linked S) (hi : i < R.sched.length) (a : ℂ) (φ : qs.State)
    (hφ : R.winInv qs S i 11 φ) : R.winInv qs S i 12 (a • qs.eval (Gate.adj (S i).qroamG) φ) := by
  rw [R.winInv_loaded S i 11 (by decide)] at hφ
  rw [R.winInv_empty S i 12 (by decide)]
  exact Boundary.smul a (h.bank_step hi _ (S i).B (fun _ => 0) (fun _ => by simp [ASize])
    (fun b hb => (S i).sf_N3_adj qs b (h.erase_ket hi b hb)) hφ)

#print axioms Linked.win_p0
#print axioms Linked.win_p1
#print axioms Linked.win_lookup_domain
#print axioms Linked.win_aE
#print axioms Linked.win_p11
#print axioms Linked.win_p11z
#print axioms Linked.win_p12
end Shor.VE2.Native.RunLayout
