import ForShor.Extensions.VE2.RevGate
import ForShor.Extensions.VE2.WinAssembly
import ForShor.Extensions.W1.Proofs.RunLow

/-!
# VE-P25(a): domains of the three diagonal comparisons on the exact path

Keep W1's lookup ancillas and signs clean together with the signed-U4 workspace.
The exact Fourier maps can be any witnesses of their specifications: only the
register written by each ket summand matters here.
-/

open Shor Shor.W1 Shor.W1.Frame Shor.W1.Step Shor.W1.Pieces Shor.VE2.GradQFT

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) {qs : QSemantics} [RegEncoding qs.Basis]

private def PathClean (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) : Prop :=
  s.w.AF b ∧ s.U4Clean qs b

private abbrev Writable := Wr s.w.env.data s.w.env.work s.w.env.scratch s.w.flag

private theorem workspace_agree {S : List ℕ}
    (hoff : ∀ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits, q ∉ S)
    {b b' : qs.Basis} (h : Agree S b b') : s.U4Clean qs b ↔ s.U4Clean qs b' := by
  unfold U4Clean
  rw [agree_toNat (r := s.acc) (fun q hq => hoff q (by simp [hq])) h,
    agree_toNat (r := s.pad) (fun q hq => hoff q (by simp [hq])) h,
    agree_toNat (r := s.car) (fun q hq => hoff q (by simp [hq])) h]

private theorem path_write (u : U4Inst s) {r : Reg} (hr : ∀ q ∈ r.qubits, s.Writable q)
    {b : qs.Basis} (hb : s.PathClean qs b) (v : ℕ) :
    s.PathClean qs (RegEncoding.writeNat r v b) := by
  have h := agree_writeNat r v b
  refine ⟨⟨?_, fun q hq => ?_⟩, ?_⟩
  · exact (agree_toNat (r := s.w.anc) (fun q hq hw => s.w.anc_not_own hq (hr q hw).own) h).symm.trans hb.1.1
  · exact (h q fun hw => (s.w.freshQ_free hq).1 (hr q hw)).trans (hb.1.2 q hq)
  · exact (s.workspace_agree (fun q hq hw => (u.ws_out q hq).1 (hr q hw).own) h).mp hb.2

private theorem writable_rev {r : Reg} (hr : ∀ q ∈ r.qubits, s.Writable q) :
    ∀ q ∈ (revReg r).qubits, s.Writable q := fun q hq => hr q (List.mem_reverse.mp hq)

private theorem path_qft (u : U4Inst s) {r : Reg} (hr : ∀ q ∈ r.qubits, s.Writable q)
    (U : QFTRevOp qs r) {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (U.op ψ) := by
  let F : qs.State →ₗ[ℂ] qs.State := ⟨⟨U.op, U.op_add⟩, U.op_smul⟩
  refine cc_map F (fun b hb => ?_) h
  change CleanClosure _ (U.op (qs.ket b))
  rw [U.op_ket]
  refine CleanClosure.smul _ (Finset.sum_induction _ _ (fun _ _ => CleanClosure.add) CleanClosure.zero ?_)
  exact fun y _ => CleanClosure.smul _ (CleanClosure.ket _ (s.path_write u hr hb y.val))

private theorem path_iqft (u : U4Inst s) {r : Reg} (hr : ∀ q ∈ r.qubits, s.Writable q)
    (V : QFTRevInvOp qs r) {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (V.op ψ) := by
  let F : qs.State →ₗ[ℂ] qs.State := ⟨⟨V.op, V.op_add⟩, V.op_smul⟩
  refine cc_map F (fun b hb => ?_) h
  change CleanClosure _ (V.op (qs.ket b))
  rw [V.op_ket]
  refine CleanClosure.smul _ (Finset.sum_induction _ _ (fun _ _ => CleanClosure.add) CleanClosure.zero ?_)
  exact fun x _ => CleanClosure.smul _ (CleanClosure.ket _ (s.path_write u (s.writable_rev hr) hb x.val))

variable [GateSemanticsFacts qs]

private theorem path_piece (u : U4Inst s) {G : Gate} (hG : s.w.piece 0 G)
    {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (qs.eval G ψ) := by
  refine Low.cc_inter (s.w.piece_AF hG (cc_mono (fun _ hb => hb.1) h)) ?_
  exact cleanClosure_eval G hG.1 (fun _ _ => s.workspace_agree
    (fun q hq hw => (u.ws_out q hq).1 (hG.2.1 q hw).own)) (cc_mono (fun _ hb => hb.2) h)

private theorem path_rev (u : U4Inst s) {r : Reg} (hr : ∀ q ∈ r.qubits, s.Writable q)
    {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (qs.eval (revGate r) ψ) := by
  refine cc_map (evalL (revGate r)) (fun b hb => ?_) h
  rw [evalL_apply, revGate_ket qs]
  exact CleanClosure.ket _ (s.path_write u (s.writable_rev hr) hb _)

private theorem path_lookup (u : U4Inst s) {ψ : qs.State} (hψ : ψ ∈ s.ValidSpan qs) :
    CleanClosure (s.PathClean qs) (qs.eval s.qroamG (qs.eval s.w.GH ψ)) := by
  have hv : CleanClosure (s.Valid qs) ψ := cc_of_mem_span hψ
  have hG := s.w.piece_GH 0
  have hp := s.path_piece u hG (cc_mono (fun _ hb =>
    ⟨⟨hb.1.2.2, s.w.fresh_of_good hb.1.1.1.2.1 hb.1.1.1.2.2.2.1⟩, hb.2.2.2⟩) hv)
  have hbank : CleanClosure (fun b => RegEncoding.toNat s.bank b = 0) (qs.eval s.w.GH ψ) := by
    refine cleanClosure_eval _ hG.1 (fun _ _ h => ?_) (cc_mono (fun _ hb => hb.2.1) hv)
    rw [agree_toNat (s.w.piece_not_writes hG s.bank_own) h]
  refine cc_map (evalL s.qroamG) (fun b hb => ?_) (Low.cc_inter hp hbank)
  have hi : ∀ q ∈ s.Ahi.qubits, q ∈ s.w.A.qubits := by
    rw [s.A_split]; exact fun _ h => List.mem_append_right _ h
  have lo : ∀ q ∈ s.Alo.qubits, q ∈ s.w.A.qubits := by
    rw [s.A_split]; exact fun _ h => List.mem_append_left _ h
  have hw : s.Ahi.width ≤ s.w.anc.width + 1 := by
    apply le_trans _ s.w.anc_width
    simp [Reg.width, s.A_split]
  rw [evalL_apply, qroamG, Reference.ve_p5_main qs _ _ _ _ _ _ s.Alo_Ahi.symm
    (fun q hq hk => s.bank_A hk (hi q hq)) (fun q hq => s.w.A_anc (hi q hq))
    (fun q hq hk => s.bank_A hk (lo q hq)) (fun q hq => s.w.A_anc (lo q hq))
    s.bank_anc s.bank_width hw (fun v => s.w.Tj_ASize v) b hb.2 hb.1.1.1]
  refine CleanClosure.ket _ ⟨⟨?_, fun q hq => ?_⟩, ?_⟩
  · rw [Lookup.toNat_writeNat_disjoint s.bank_anc.symm]; exact hb.1.1.1
  · have ho : s.w.own q := by
      rcases hq with hd | hw
      · exact own_dr (List.mem_of_mem_drop (List.mem_of_mem_take hd))
      · exact own_wr (List.mem_of_mem_take hw)
    rw [RegEncoding.bit_writeNat_out _ _ _ _ (fun hk => s.bank_own q hk ho)]
    exact hb.1.1.2 q hq
  · exact (s.workspace_agree (fun q hq => (u.ws_out q hq).2.2.2.1) (agree_writeNat s.bank _ b)).mp hb.1.2

private theorem path_u1 (u : U4Inst s) (hw : ∀ q ∈ s.w.env.work.active.qubits, s.Writable q)
    {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (qs.eval (revGate s.w.env.work.active ;; s.w.U1g ;;
      revGate s.w.env.work.active) ψ) := by
  simp only [GateSemanticsCore.eval_seq]
  apply s.path_rev u hw
  refine cc_map (evalL s.w.U1g) (fun b hb => ?_) (s.path_rev u hw h)
  rw [evalL_apply, W1.Setup.U1g, W1.Setup.ptpGate_ket]
  exact CleanClosure.smul _ (CleanClosure.ket b hb)

private theorem path_pp (u : U4Inst s) (hd : ∀ q ∈ (s.w.env.data.grow 1).active.qubits, s.Writable q)
    (a : Angle) {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    let Rd := revGate (s.w.env.data.grow 1).active
    CleanClosure (s.PathClean qs) (qs.eval (Rd ;; Gate.PhaseProdUsing a s.w.env.work.active
      (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;; Rd) ψ) := by
  simp only [GateSemanticsCore.eval_seq]
  apply s.path_rev u hd
  refine cleanClosure_eval _ rfl (fun b b' he => ?_) (s.path_rev u hd h)
  have heq : b' = b := RegEncoding.basis_ext _ _ (fun q => he q (by change q ∉ ([] : List ℕ); simp))
  rw [heq]

private theorem path_u4 (u : U4Inst s)
    (hU4 : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs))
    {ψ : qs.State} (h : CleanClosure (s.PathClean qs) ψ) :
    CleanClosure (s.PathClean qs) (qs.eval s.sU4 ψ) := by
  refine cc_map (evalL s.sU4) (fun b hb => ?_) h
  rw [evalL_apply, hU4 b hb.2]
  refine CleanClosure.ket _ (s.path_write u (r := qubitReg s.w.flag) (fun q hq => ?_) hb _)
  exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hq))))

/-- Input spans at steps 3, 6 and 11, in `DiagOnSpanClaim` order. The phase gates are
exactly those in `middleG`; the path uses QROAM, including its other bank words. -/
theorem exactPathSpans (u : U4Inst s)
    (hU4 : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs))
    (Vw : QFTRevInvOp qs s.workQR) (Ud : QFTRevOp qs s.dcQR)
    (Vd : QFTRevInvOp qs s.dcQR) (Uw : QFTRevOp qs s.workQR)
    {ψ : qs.State} (hψ : ψ ∈ s.ValidSpan qs) :
    let Rw := revGate s.w.env.work.active
    let Rd := revGate (s.w.env.data.grow 1).active
    let PP := Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
      s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace
    let x3 := qs.eval s.qroamG (qs.eval s.w.GH ψ)
    let x6 := Ud.op (Vw.op (qs.eval (Rw ;; s.w.U1g ;; Rw) x3))
    let x11 := Uw.op (qs.eval s.sU4 (qs.eval s.w.G3 (Vd.op (qs.eval (Rd ;; PP ;; Rd) x6))))
    x3 ∈ Submodule.span ℂ {φ | ∃ b, s.w.AF b ∧ φ = qs.ket b} ∧
    x6 ∈ Submodule.span ℂ {φ | ∃ b, s.w.env.circuit_workspace.step2Workspace.Clean b ∧ φ = qs.ket b} ∧
    x11 ∈ Submodule.span ℂ {φ | ∃ b, s.w.AF b ∧ φ = qs.ket b} := by
  have hw : ∀ q ∈ s.w.env.work.active.qubits, s.Writable q := fun _ h => Or.inr (Or.inr (Or.inl h))
  have hd : ∀ q ∈ (s.w.env.data.grow 1).active.qubits, s.Writable q := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have h3 := s.path_lookup u hψ
  have h4 := s.path_u1 u hw h3
  have h5 := s.path_iqft u (s.writable_rev hw) Vw h4
  have h6 := s.path_qft u (s.writable_rev hd) Ud h5
  refine ⟨mem_span_of_cc (cc_mono (fun _ hb => hb.1) h3), mem_span_of_cc (cc_mono ?_ h6), ?_⟩
  · intro b hb
    exact ⟨W1.Setup.toNat_zero_of_bits _ (fun q hq => hb.1.2 q (Or.inr hq)),
      W1.Setup.toNat_zero_of_bits _ (fun q hq => hb.1.2 q (Or.inl hq))⟩
  · have h7 := s.path_pp u hd ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active)) h6
    have h8 := s.path_iqft u (s.writable_rev hd) Vd h7
    have h9 := s.path_piece u (s.w.piece_G3 0) h8
    have h10 := s.path_u4 u hU4 h9
    have h11 := s.path_qft u (s.writable_rev hw) Uw h10
    exact mem_span_of_cc (cc_mono (fun _ hb => hb.1) h11)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.exactPathSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.exactPathSpans
