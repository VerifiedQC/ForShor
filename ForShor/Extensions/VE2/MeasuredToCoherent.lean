import ForShor.Extensions.VE2.WinStep
import ForShor.Extensions.VE2.LowFrameProof
import ForShor.Extensions.VE2.Proofs.EraseStep
import ForShor.Extensions.W1.Proofs.Success

/-! VE-P26. Record-preserving reduction of the measured window. We keep the actual
bank/address relation and clean workspace together through step 8. No predicate
agreement is required of the incoming flag, even on bad Fourier indices. -/

open Shor Shor.W1 Shor.W1.Frame Shor.W1.Step Shor.VE2.GradQFT Shor.VE2.Leaf

namespace Shor.VE2.Setup
namespace P26

variable {η : ℝ} (s : Setup η) {qs : QSemantics} [RegEncoding qs.Basis]

private def protectedBits : List ℕ :=
  s.fq :: (s.bank.qubits ++ s.w.A.qubits ++ s.w.anc.qubits ++
    s.acc.qubits ++ s.pad.qubits ++ s.car.qubits)

private theorem outside (u : U4Inst s) {q : ℕ} (h : q ∈ protectedBits s) : ¬ s.w.own q := by
  simp only [protectedBits, List.mem_cons, List.mem_append] at h
  rcases h with rfl | (((((hb | ha) | hc) | hx) | hy) | hz)
  · exact s.fq_own
  · exact s.bank_own _ hb
  · exact s.w.A_not_own ha
  · exact s.w.anc_not_own hc
  · exact (u.ws_out _ (by simp [hx])).1
  · exact (u.ws_out _ (by simp [hy])).1
  · exact (u.ws_out _ (by simp [hz])).1

private def Inv (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) : Prop :=
  s.sf_P qs b ∧ s.U4Clean qs b

private def Before (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.bank b = 0 ∧ s.sf_Q qs b ∧ s.U4Clean qs b

private theorem stable {b c : qs.Basis}
    (h : ∀ q ∈ protectedBits s, RegEncoding.bit q c = RegEncoding.bit q b) :
    (Before s qs b ↔ Before s qs c) ∧ (Inv s qs b ↔ Inv s qs c) := by
  have ht : ∀ R : Reg, R.qubits ⊆ protectedBits s →
      RegEncoding.toNat R c = RegEncoding.toNat R b := fun R hR =>
    toNat_congr R fun q hq => h q (hR hq)
  unfold Before Inv sf_P sf_Q U4Clean
  rw [h s.fq (by simp [protectedBits]), ht s.bank (by intro q hq; simp [protectedBits, hq]),
    ht s.w.A (by intro q hq; simp [protectedBits, hq]),
    ht s.w.anc (by intro q hq; simp [protectedBits, hq]),
    ht s.acc (by intro q hq; simp [protectedBits, hq]),
    ht s.pad (by intro q hq; simp [protectedBits, hq]),
    ht s.car (by intro q hq; simp [protectedBits, hq])]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

private theorem load (u : U4Inst s) {φ : qs.State} (h : φ ∈ s.ValidSpan qs) :
    CleanClosure (Inv s qs) (qs.eval s.qroamG (qs.eval s.w.GH φ)) := by
  have gh := s.w.piece_GH 0
  have h0 : CleanClosure (Before s qs) (qs.eval s.w.GH φ) := by
    refine cleanClosure_eval _ gh.1 (fun b c ha => ?_) ?_
    · exact (stable s (qs := qs) (b := b) (c := c) fun q hq =>
        ha q fun hw => outside s u hq (gh.2.1 q hw).own).1
    · exact cc_mono (P := s.Valid qs) (fun _ hv =>
        ⟨hv.2.1, ⟨hv.1.2.2, hv.2.2.1⟩, hv.2.2.2⟩) (cc_of_mem_span h)
  refine cc_map (evalL s.qroamG) (fun b hb => ?_) h0
  have hi : s.Ahi.qubits ⊆ s.w.A.qubits := by rw [s.A_split]; exact List.subset_append_right _ _
  have lo : s.Alo.qubits ⊆ s.w.A.qubits := by rw [s.A_split]; exact List.subset_append_left _ _
  have hw := s.sf_N1_width
  have ht : ∀ v, s.w.Tj v < 2 ^ s.Wd := fun v => s.w.Tj_ASize v
  have he := QROAM.sf_qroamKet qs s.Ahi s.Alo s.bank s.w.anc s.Wd s.w.Tj s.Alo_Ahi.symm
    (fun _ hq => s.bank_A.symm (hi hq)) (fun _ hq => s.w.A_anc (hi hq))
    (fun _ hq => s.bank_A.symm (lo hq)) (fun _ hq => s.w.A_anc (lo hq))
    s.bank_anc s.bank_width (by have := s.w.anc_width; omega) ht b hb.1 hb.2.1.1
  rw [← s.sf_N1_junk qs b] at he
  have hlt : s.B (RegEncoding.toNat s.w.A b) < ASize s.bank := by
    rw [ASize, regSize, s.bank_width, s.sf_N1_junk qs b]
    exact QROAM.sf_digit_lt s.Wd (fun j => s.w.Tj (RegEncoding.toNat s.Ahi b * 2 ^ s.Alo.width +
      QROAM.permOf s.Alo.width (RegEncoding.toNat s.Alo b) j)) _ (fun _ _ => ht _)
  rw [evalL_apply, qroamG, he]
  refine CleanClosure.ket _ ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ hlt, Lookup.toNat_writeNat_disjoint s.bank_A.symm]
  · rw [Lookup.toNat_writeNat_disjoint s.bank_anc.symm]; exact hb.2.1.1
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ s.fq_bank]; exact hb.2.1.2
  · unfold U4Clean
    rw [Lookup.toNat_writeNat_disjoint (show s.acc.qubits.Disjoint s.bank.qubits from
          fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
        Lookup.toNat_writeNat_disjoint (show s.pad.qubits.Disjoint s.bank.qubits from
          fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
        Lookup.toNat_writeNat_disjoint (show s.car.qubits.Disjoint s.bank.qubits from
          fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1)]
    exact hb.2.2

/- A vector fixed by the one-bit projectors is in the span of kets with those bits.
   The induction filters a finite ket expansion; no basis finiteness is needed. -/
omit [GateSemanticsFacts qs] [LowerGateClass qs] in
private theorem fixedBits (b : qs.Basis) (φ : qs.State) (S : List ℕ)
    (h : ∀ q ∈ S, MeasureClass.measProj (qubitReg q) (if RegEncoding.bit q b then 1 else 0) φ = φ) :
    CleanClosure (fun c => ∀ q ∈ S, RegEncoding.bit q c = RegEncoding.bit q b) φ := by
  induction S with
  | nil =>
    exact qs.state_induction (fun ψ => CleanClosure (fun c => ∀ q ∈ ([] : List ℕ),
      RegEncoding.bit q c = RegEncoding.bit q b) ψ) .zero (fun _ _ => CleanClosure.add)
      (fun a _ => CleanClosure.smul a) (fun c => .ket c (by simp)) φ
  | cons q S ih =>
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [← h q List.mem_cons_self]
    refine cc_map (MeasureClass.measProj (qs := qs) (qubitReg q)
      (if RegEncoding.bit q b then 1 else 0)).toLinearMap (fun c hc => ?_) ht
    change CleanClosure _ (MeasureClass.measProj (qubitReg q) _ (qs.ket c))
    rw [Shor.Readout.measProj_qubitReg_ket]
    by_cases heq : RegEncoding.bit q c = RegEncoding.bit q b
    · rw [heq, ite_eq_left rfl]
      refine CleanClosure.ket _ ?_
      intro p hp
      rcases List.mem_cons.mp hp with he | hp
      · exact he.symm ▸ heq
      · exact hc _ hp
    · cases hx : RegEncoding.bit q c <;> cases hy : RegEncoding.bit q b <;>
        simp [hx, hy] at heq ⊢ <;> exact CleanClosure.zero

private theorem lowKeep {G : LowGate} (hoff : Compose.SiteOff qs G (protectedBits s))
    {φ : qs.State} (h : CleanClosure (Inv s qs) φ) :
    CleanClosure (Inv s qs) (LowerGateClass.evalL G φ) := by
  refine cc_map (sf_evalLin G) (fun b hb => ?_) h
  refine cc_mono (fun c hc => (stable s (qs := qs) (b := b) (c := c) hc).2.mp hb)
    (fixedBits b (LowerGateClass.evalL G (qs.ket b)) _ ?_)
  intro q hq
  rw [(hoff q hq _).1, Shor.Readout.measProj_qubitReg_ket, ite_eq_left rfl]

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem siteKeep {G : LowGate} {D : DiagPhase qs}
    (he : ∀ φ, LowerGateClass.evalL G φ = D.op φ) {φ : qs.State} (h : CleanClosure (Inv s qs) φ) :
    CleanClosure (Inv s qs) (LowerGateClass.evalL G φ) := by
  refine cc_map (sf_evalLin G) (fun b hb => ?_) h
  change CleanClosure _ (LowerGateClass.evalL G (qs.ket b))
  rw [he, D.op_ket]
  exact .smul _ (.ket _ hb)

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem flagWrite (u : U4Inst s) (b : qs.Basis) (v : ℕ) :
    Inv s qs b ↔ Inv s qs (RegEncoding.writeNat (qubitReg s.w.flag) v b) := by
  refine (stable s (qs := qs) ?_).2
  intro q hq
  exact RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg fun e =>
    outside s u hq (Or.inr (Or.inr (Or.inr e))))

private def pred4 (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) : Bool :=
  U4.u4Pred s.w.env.N (regSize s.w.env.work.active) s.g
    (RegEncoding.toNat (s.w.env.data.grow 1).active b) (RegEncoding.toNat s.w.env.work.active b)

private theorem u4 (u : U4Inst s) (hall : s.U4StepAllClaim qs)
    (hs : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs))
    (ψ : MState qs) (h : ∀ r, CleanClosure (Inv s qs) (ψ r)) :
    (u4X s.L s.w.flag s.sU4 s.sU4_classical).eval ψ =
      (auxFlag s.w.flag).eval ((MGateX.unitary s.sU4).eval ψ) ∧
    ∀ r, CleanClosure (Inv s qs) ((MGateX.unitary s.sU4).eval ψ r) := by
  have hk : ∀ b, Inv s qs b → qs.eval s.sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg s.w.flag)
        (if RegEncoding.bit s.w.flag b = pred4 s qs b then 0 else 1) b) := by
    intro b hb
    rw [hs b hb.2]
    change qs.ket (RegEncoding.writeNat _ (if RegEncoding.bit s.w.flag b then
      (if pred4 s qs b then 0 else 1) else (if pred4 s qs b then 1 else 0)) b) = _
    cases RegEncoding.bit s.w.flag b <;> cases pred4 s qs b <;> rfl
  constructor
  · refine hall (pred4 s qs) (Inv s qs) (fun b v => (flagWrite s u b v).mp) ?_ hk ψ h
    intro b v
    have hout := u.flag_out
    simp only [List.mem_append] at hout
    have hd : (s.w.env.data.grow 1).active.qubits.Disjoint (qubitReg s.w.flag).qubits := by
      intro q hq hq'
      simp [qubitReg, Reg.singleton] at hq'
      subst q
      tauto
    have hw : s.w.env.work.active.qubits.Disjoint (qubitReg s.w.flag).qubits := by
      intro q hq hq'
      simp [qubitReg, Reg.singleton] at hq'
      subst q
      tauto
    unfold pred4
    rw [Lookup.toNat_writeNat_disjoint hd, Lookup.toNat_writeNat_disjoint hw]
  · intro r
    refine cc_map (evalL s.sU4) (fun b hb => ?_) (h r)
    rw [evalL_apply, hk b hb]
    exact .ket _ ((flagWrite s u _ _).mp hb)

/- Record lemmas. A reset appends exactly one bit; on the empty output record
both sides vanish. We commute the whole slot, including its Hadamard. -/
omit [LowerGateClass qs] in
private theorem resetComm {F : qs.State →ₗ[ℂ] qs.State} {q : ℕ}
    (hoff : MapActsOff qs F [q]) (o : Bool) (φ : qs.State) :
    F (measureResetBranch q o φ) = measureResetBranch q o (F φ) := by
  cases o
  · exact ((hoff q List.mem_cons_self φ).1 0).symm
  · change F (qs.eval (Gate.X q) (MeasureClass.measProj (qubitReg q) 1 φ)) =
      qs.eval (Gate.X q) (MeasureClass.measProj (qubitReg q) 1 (F φ))
    rw [(hoff q List.mem_cons_self φ).1, (hoff q List.mem_cons_self _).2.1]

private theorem flagLow {G : LowGate} {q : ℕ} (hoff : Compose.SiteOff qs G [q]) (ψ : MState qs) :
    (lowX G).eval ((auxFlag q).eval ψ) = (auxFlag q).eval ((lowX G).eval ψ) := by
  funext r
  let F : qs.State →ₗ[ℂ] qs.State := sf_evalLin G
  by_cases hr : r = []
  · subst r
    exact F.map_zero
  · simp only [auxFlag, lowX, MGateX.eval, dite_eq_right hr]
    exact (resetComm (F := F) hoff _ _).trans
      (congrArg (measureResetBranch q _) (hoff q List.mem_cons_self _).2.2.symm)

private theorem resetGate {G : Gate} {q : ℕ} (hoff : ActsOff qs G [q]) (ψ : MState qs) :
    (MGateX.unitary G).eval ((MGateX.measureReset q).eval ψ) =
      (MGateX.measureReset q).eval ((MGateX.unitary G).eval ψ) := by
  funext r
  by_cases hr : r = []
  · subst r
    exact Frame.eval_zero G
  · simp only [MGateX.eval, dite_eq_right hr]
    exact resetComm (F := evalL G) hoff _ _

private theorem listGate {G : Gate} {l : List ℕ} (hoff : ActsOff qs G l) (ψ : MState qs) :
    (MGateX.unitary G).eval ((measureList l).eval ψ) =
      (measureList l).eval ((MGateX.unitary G).eval ψ) := by
  induction l generalizing ψ with
  | nil =>
    funext r
    simp only [measureList, eval_unitary, Frame.eval_id]
  | cons q l ih =>
    have hq : ActsOff qs G [q] := by
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact hoff _ List.mem_cons_self
    rw [measureList, Shor.VE2.eval_seq, Shor.VE2.eval_seq,
      ih (fun p hp => hoff p (List.mem_cons_of_mem _ hp)), resetGate hq]

private theorem unprepare (ψ : MState qs) :
    (MGateX.unitary (Gate.adj s.w.GH)).eval ((auxBank s.bank).eval ((auxFlag s.w.flag).eval ψ)) =
      (auxBank s.bank).eval ((auxFlag s.w.flag).eval ((MGateX.unitary (Gate.adj s.w.GH)).eval ψ)) := by
  let G := Gate.adj s.w.GH
  have ho : ActsOff qs G (s.w.flag :: s.bank.qubits) := by
    refine sf_N3_actsOff_of_frame qs G _ (s.w.piece_GH 0).1 ?_
    intro q hq hs
    change q ∈ (H_reg s.w.env.work.active).writes ++ (H_reg s.w.env.work.active).reads at hs
    rw [Pieces.H_reg_reads, List.append_nil] at hs
    have hw := s.w.work_owned (Pieces.H_reg_writes _ hs)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact s.w.flag_not_work hw
    · exact s.bank_own _ hq (Or.inr (Or.inl hw))
  have hb : ActsOff qs G s.bank.qubits := fun q hq => ho q (List.mem_cons_of_mem _ hq)
  have hf : ActsOff qs G [s.w.flag] := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ho _ List.mem_cons_self
  have hH : ∀ χ : MState qs, (MGateX.unitary G).eval ((MGateX.unitary (H_reg s.bank)).eval χ) =
      (MGateX.unitary (H_reg s.bank)).eval ((MGateX.unitary G).eval χ) := fun χ =>
    funext fun r => WindowEq.eval_comm_Hreg hb s.bank (fun _ h => h) (χ r)
  unfold auxBank auxFlag
  simp only [Shor.VE2.eval_seq]
  rw [listGate hb, hH, resetGate hf]
  exact congrArg (fun χ => (measureList s.bank.qubits).eval ((MGateX.unitary (H_reg s.bank)).eval
    ((MGateX.measureReset s.w.flag).eval χ))) (funext fun r => (hf _ List.mem_cons_self (ψ r)).2.2.symm)

/- On the loaded-bank span the inverse lookup only clears the bank. In each
flag outcome its write commutes with the reset and preserves the sign bit. -/
private theorem flagBranch (u : U4Inst s) (o : Bool) {φ : qs.State} (h : CleanClosure (Inv s qs) φ) :
    CleanClosure (s.sf_P qs) (measureResetBranch s.w.flag o (qs.eval (Gate.H s.w.flag) φ)) ∧
    qs.eval (Gate.adj s.qroamG) (measureResetBranch s.w.flag o (qs.eval (Gate.H s.w.flag) φ)) =
      measureResetBranch s.w.flag o (qs.eval (Gate.H s.w.flag) (qs.eval (Gate.adj s.qroamG) φ)) := by
  induction h with
  | zero =>
    rw [Frame.eval_zero, measureResetBranch_zero, Frame.eval_zero, Frame.eval_zero, measureResetBranch_zero]
    exact ⟨.zero, rfl⟩
  | ket b hb =>
    have h0 : s.sf_P qs (sf_setq s.w.flag 0 b) := ((flagWrite s u b 0).mp hb).1
    have hf : s.w.flag ∉ s.bank.qubits := fun hq => s.bank_own _ hq Pieces.own_f
    have hd : (qubitReg s.w.flag).qubits.Disjoint s.bank.qubits := by
      intro q hq
      simp [qubitReg, Reg.singleton] at hq
      exact hq.symm ▸ hf
    have hc : sf_setq s.w.flag 0 (RegEncoding.writeNat s.bank 0 b) =
        RegEncoding.writeNat s.bank 0 (sf_setq s.w.flag 0 b) :=
      RegEncoding.writeNat_comm_of_disjoint _ _ hd _ _ _
    rw [sf4_mrb_H_ket, s.sf_N3_adj qs b hb.1, sf4_mrb_H_ket,
      RegEncoding.bit_writeNat_out _ _ _ _ hf, hc]
    cases o
    · exact ⟨.smul _ (.ket _ h0), (Frame.eval_smul _ _ _).trans
        (congrArg (sf_c • ·) (s.sf_N3_adj qs _ h0))⟩
    · refine ⟨.smul _ (.smul _ (.ket _ h0)), ?_⟩
      simp only [ite_true, Frame.eval_smul, s.sf_N3_adj qs _ h0]
  | add _ _ ih ih' =>
    simp only [Frame.eval_add, Shor.Readout.measureResetBranch_add_loc, ih.2, ih'.2]
    exact ⟨.add ih.1 ih'.1, trivial⟩
  | smul a _ ih =>
    simp only [Frame.eval_smul, Shor.Readout.measureResetBranch_smul_loc, ih.2]
    exact ⟨.smul a ih.1, trivial⟩

private theorem erase (u : U4Inst s) (he : s.EraseStepClaim qs) (k : ℕ) (ψ : MState qs)
    (hk : ∀ r : Record, r.length ≠ k → ψ r = 0) (h : ∀ r, CleanClosure (Inv s qs) (ψ r)) :
    (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval ((auxFlag s.w.flag).eval ψ) =
      (auxBank s.bank).eval ((auxFlag s.w.flag).eval ((MGateX.unitary (Gate.adj s.qroamG)).eval ψ)) := by
  have hp : ∀ r, CleanClosure (s.sf_P qs) ((auxFlag s.w.flag).eval ψ r) := by
    intro r
    by_cases hr : r = []
    · subst r; exact CleanClosure.zero
    · simp only [auxFlag, MGateX.eval, dite_eq_right hr]
      exact (flagBranch s u _ (h _)).1
  rw [he (k + 1) _ (eval_support (auxFlag s.w.flag) hk) hp, Shor.VE2.eval_seq]
  apply congrArg (auxBank s.bank).eval
  funext r
  by_cases hr : r = []
  · subst r; exact Frame.eval_zero _
  · simp only [auxFlag, MGateX.eval, dite_eq_right hr]
    exact (flagBranch s u _ (h _)).2

private def prior (s : Setup η) : MGateX :=
  .seq (.unitary s.w.GH) <| .seq (.unitary s.qroamG) <| .seq (lowX s.site1) <|
  .seq (lowX (LowGate.adj (pgQFT s.workQ s.p))) <| .seq (lowX (pgQFT s.dcQ s.p)) <|
  .seq (lowX s.site2) <| .seq (lowX (LowGate.adj (pgQFT s.dcQ s.p))) (.unitary s.w.G3)

private theorem pgOff {L Q : List ℕ}
    (h : ∀ q ∈ Q, q ∉ L) : Compose.SiteOff qs (pgQFT L s.p) Q :=
  fun q hq => fragOff _ (sf_Frag_pgQFT _ _) q fun hm => h q hq (pgWires _ _ _ hm)

private theorem workMiss (u : U4Inst s) : ∀ q ∈ protectedBits s, q ∉ s.workQ := by
  intro q hq hw
  exact outside s u hq (Pieces.own_wa (List.mem_reverse.mp hw))

private theorem priorInv (u : U4Inst s) {D1 D2 : DiagPhase qs}
    (h1 : ∀ φ, LowerGateClass.evalL s.site1 φ = D1.op φ)
    (h2 : ∀ φ, LowerGateClass.evalL s.site2 φ = D2.op φ)
    (ψ : MState qs) (hψ : ∀ r, ψ r ∈ s.ValidSpan qs) (r : Record) :
    CleanClosure (Inv s qs) ((prior s).eval ψ r) := by
  have hd : ∀ q ∈ protectedBits s, q ∉ s.dcQ := fun q hq h =>
    outside s u hq (Or.inl (s.w.dataGrow_owned (List.mem_reverse.mp h)))
  have adj : ∀ L, (∀ q ∈ protectedBits s, q ∉ L) →
      Compose.SiteOff qs (LowGate.adj (pgQFT L s.p)) (protectedBits s) :=
    fun _ h q hq => fragAdjOff _ (sf_Frag_pgQFT _ _) q fun hm => h q hq (pgWires _ _ _ hm)
  have g := s.w.piece_G3 0
  refine cleanClosure_eval s.w.G3 g.1 (fun b c hag => ?_) ?_
  · exact (stable s (qs := qs) (b := b) (c := c) fun q hq =>
      hag q fun hm => outside s u hq (g.2.1 q hm).own).2
  · exact lowKeep s (adj _ hd) (siteKeep s h2 (lowKeep s (pgOff s hd)
      (lowKeep s (adj _ (workMiss s u)) (siteKeep s h1 (load s u (hψ r))))))

end P26

open P26

/-- VE-P26 measured-to-coherent equality. `MeasuredToCoherentClaim` binds the
signed instance. The two measured steps suffice on the full valid span. -/
theorem measuredToCoherent {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (he : s.EraseStepClaim qs) (hall : s.U4StepAllClaim qs) : s.MeasuredToCoherentClaim qs := by
  intro u _ _ _ D1 D2 D5 h1 h2 h5 hs hoff k ψ hk hψ
  obtain ⟨hu, hi⟩ := P26.u4 s u hall hs ((prior s).eval ψ) (priorInv s u h1 h2 ψ hψ)
  let χ := (MGateX.unitary s.sU4).eval ((prior s).eval ψ)
  let F := pgQFT s.workQ s.p
  let ξ := (lowX s.site5).eval ((lowX F).eval χ)
  have hξ : ∀ r, CleanClosure (P26.Inv s qs) (ξ r) := fun r =>
    siteKeep s h5 (lowKeep s (pgOff s (workMiss s u)) (hi r))
  have hk' : ∀ r : Record, r.length ≠ k → ξ r = 0 :=
    eval_support (.seq (prior s) (.seq (.unitary s.sU4) (.seq (lowX F) (lowX s.site5)))) hk
  have hF : Compose.SiteOff qs F [s.w.flag] := by
    apply pgOff s
    intro q hq hm
    rw [List.mem_singleton.mp hq] at hm
    exact s.w.flag_not_work (s.w.work_owned (List.mem_reverse.mp hm))
  have hS : Compose.SiteOff qs s.site5 [s.w.flag] := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hoff _ (by simp) _ List.mem_cons_self
  change (MGateX.unitary (Gate.adj s.w.GH)).eval
    ((eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval
      ((lowX s.site5).eval ((lowX F).eval
        ((u4X s.L s.w.flag s.sU4 s.sU4_classical).eval ((prior s).eval ψ))))) = _
  rw [hu, flagLow hF, flagLow hS, P26.erase s u he k ξ hk' hξ]
  exact unprepare s ((MGateX.unitary (Gate.adj s.qroamG)).eval ξ)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.measuredToCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.measuredToCoherent
