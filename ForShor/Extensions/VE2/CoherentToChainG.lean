/-
Handoff (lane ve, uncommitted): VE-P25, the telescope instance `CoherentToChainGClaim`. Intended path:
ForShor/Extensions/VE2/CoherentToChainG.lean. Inputs: `Tele.telescope` (ve), `diagOnSpan` (ve),
`exactPathSpans` (VE-P25a), `step3/6/11_ket` (VE-P25b), `middleQFT4/5/7/10` (VE-P25c), VE-P18 C2/C3, and
VE-P22/VE-P24 as hypotheses (`QroamConjClaim`, `MiddleActsOffClaim`).
-/
import ForShor.Extensions.VE2.WinCoherentAsm
import ForShor.Extensions.VE2.Telescope
import ForShor.Extensions.VE2.ExactPathSpans
import ForShor.Extensions.VE2.PhaseKets
import ForShor.Extensions.VE2.MiddleQFT
import ForShor.Extensions.VE2.DiagOnSpan
import ForShor.Extensions.VE2.Proofs.QFTLayers
import ForShor.Extensions.VE2.Proofs.GradQFT

open Shor Shor.W1 Shor.W1.Frame Shor.W1.Step Shor.VE2.Leaf Shor.VE2.GradQFT

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [LowerGateClass qs] [MeasureClass qs] in
theorem tc_eval_sub (G : Gate) (x y : qs.State) : qs.eval G (x - y) = qs.eval G x - qs.eval G y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, QSemantics.eval_add, ← neg_one_smul ℂ y, QSemantics.eval_smul, neg_one_smul]

/-- An exact gate step (`A = E = eval G`, no phase, no error). -/
noncomputable def gStep (G : Gate) : Tele.Step qs.State := ⟨qs.eval G, qs.eval G, 1, 0⟩

omit [LowerGateClass qs] [MeasureClass qs] in
theorem good_gStep (G : Gate) {l : List (Tele.Step qs.State)} {x : qs.State}
    (h : Tele.Good l (qs.eval G x)) : Tele.Good (gStep qs G :: l) x :=
  ⟨QSemantics.eval_add qs G, QSemantics.eval_smul qs G, norm_eval_gate G, by simp [gStep], norm_eval_gate G x,
    by simp [gStep], h⟩

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem adj_iso {L : LowGate} (hL : sf_IsoFrag L) (x : qs.State) :
    ‖LowerGateClass.evalL (LowGate.adj L) x‖ = ‖x‖ := by
  obtain ⟨ξ, rfl⟩ := sf_Surj_Frag (qs := qs) hL x
  rw [LowerGateClass.evalL_adj_apply, sf_norm_evalL_IsoFrag hL]

/-- **VE-P25: the telescope instance.** -/
theorem coherentToChainG (hQC : s.QroamConjClaim qs) (hMid : s.MiddleActsOffClaim qs) :
    s.CoherentToChainGClaim qs := by
  intro u η1 η2 η5 D1 D2 D5 h1 h2 h5 w1 w2 w5 hU4 ψ hψ
  obtain ⟨Vw, -⟩ := (qftRevBuild qs s.workQR).2
  obtain ⟨Uw, -⟩ := (qftRevBuild qs s.workQR).1
  obtain ⟨Ud, -⟩ := (qftRevBuild qs s.dcQR).1
  obtain ⟨Vd, -⟩ := (qftRevBuild qs s.dcQR).2
  obtain ⟨h3, h6, h11⟩ := s.exactPathSpans u hU4 Vw Ud Vd Uw hψ
  set Rw := revGate s.w.env.work.active
  set Rd := revGate (s.w.env.data.grow 1).active
  set PP := Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
      (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
    s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace
  set ew := census s.workQR.width s.p
  set ed := census s.dcQR.width s.p
  have hew : ew = census s.workQ.length s.p := rfl
  have hed : ed = census s.dcQ.length s.p := rfl
  -- the 13 steps
  let st3 : Tele.Step qs.State := ⟨D1.op, qs.eval (Rw ;; s.w.U1g ;; Rw), 1, 2 * Real.pi * (η1 : ℝ)⟩
  let st4 : Tele.Step qs.State := ⟨LowerGateClass.evalL (LowGate.adj (pgQFT s.workQR.qubits s.p)), Vw.op,
    Complex.exp (((-(Real.pi * ew) : ℝ) : ℂ) * Complex.I), Real.pi * ew⟩
  let st5 : Tele.Step qs.State := ⟨LowerGateClass.evalL (pgQFT s.dcQR.qubits s.p), Ud.op,
    Complex.exp (((Real.pi * ed : ℝ) : ℂ) * Complex.I), Real.pi * ed⟩
  let st6 : Tele.Step qs.State := ⟨D2.op, qs.eval (Rd ;; PP ;; Rd), 1, 2 * Real.pi * (η2 : ℝ)⟩
  let st7 : Tele.Step qs.State := ⟨LowerGateClass.evalL (LowGate.adj (pgQFT s.dcQR.qubits s.p)), Vd.op,
    Complex.exp (((-(Real.pi * ed) : ℝ) : ℂ) * Complex.I), Real.pi * ed⟩
  let st10 : Tele.Step qs.State := ⟨LowerGateClass.evalL (pgQFT s.workQR.qubits s.p), Uw.op,
    Complex.exp (((Real.pi * ew : ℝ) : ℂ) * Complex.I), Real.pi * ew⟩
  let st11 : Tele.Step qs.State := ⟨D5.op, qs.eval (Rw ;; s.w.U5g ;; Rw), 1, 2 * Real.pi * (η5 : ℝ)⟩
  let l : List (Tele.Step qs.State) := [gStep qs s.w.GH, gStep qs s.qroamG, st3, st4, st5, st6, st7,
    gStep qs s.w.G3, gStep qs s.sU4, st10, st11, gStep qs (Gate.adj s.qroamG), gStep qs (Gate.adj s.w.GH)]
  -- the actual chain is the coherent window
  have hA : Tele.runA l ψ = (s.winC).eval (MState.init ψ) [] := by
    simp only [l, Tele.runA, gStep, st3, st4, st5, st6, st7, st10, st11, winC, MGateX.eval, lowX, MState.init,
      ite_true, h1, h2, h5]
    rfl
  -- the exact chain is `chainG`
  have hE : Tele.runE l ψ = qs.eval s.chainG ψ := by
    have hφ : qs.eval s.w.GH ψ ∈ Submodule.span ℂ {φ | ∃ b : qs.Basis, RegEncoding.toNat s.bank b = 0 ∧
        RegEncoding.toNat s.w.anc b = 0 ∧ φ = qs.ket b} := by
      have hcc : CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.bank b = 0 ∧
          RegEncoding.toNat s.w.anc b = 0) (qs.eval s.w.GH ψ) := by
        refine cleanClosure_eval s.w.GH (s.w.piece_GH 0).1 (fun b b' hb => ?_) ?_
        · have hbk : ∀ q ∈ s.bank.qubits, q ∉ s.w.GH.writes := fun q hq hw =>
            s.bank_own q hq (Pieces.Wr.own ((s.w.piece_GH 0).2.1 q hw))
          have han : ∀ q ∈ s.w.anc.qubits, q ∉ s.w.GH.writes := fun q hq hw =>
            s.w.anc_not_own hq (Pieces.Wr.own ((s.w.piece_GH 0).2.1 q hw))
          rw [Lookup.toNat_eq_of_bits s.bank (fun i hi => hb _ (hbk _ (Lookup.qAt_mem _ hi))),
            Lookup.toNat_eq_of_bits s.w.anc (fun i hi => hb _ (han _ (Lookup.qAt_mem _ hi)))]
        · refine cc_mono (fun b hb => ⟨hb.2.1, hb.1.2.2⟩) (cc_of_mem_span hψ)
      refine Submodule.span_mono ?_ (mem_span_of_cc hcc)
      rintro φ ⟨b, hb, h⟩
      exact ⟨b, hb.1, hb.2, h⟩
    have hmid := hMid u
    have hc := hQC (Frame.evalL s.middleG) hmid.1 hmid.2 _ hφ
    simp only [l, Tele.runE, gStep, st3, st4, st5, st6, st7, st10, st11]
    rw [s.middleQFT4 qs Vw, s.middleQFT5 qs Ud, s.middleQFT7 qs Vd, s.middleQFT10 qs Uw]
    have hm : ∀ x, Frame.evalL s.middleG x = qs.eval s.middleG x := fun _ => rfl
    simp only [hm] at hc
    simp only [middleG, chainG, Frame.eval_seq] at hc ⊢
    rw [hc]
  have hphase : Tele.phase l = 1 := by
    simp only [l, Tele.phase, gStep, st3, st4, st5, st6, st7, st10, st11, one_mul, mul_one]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  have herr : Tele.err l = s.approxBudget η1 η2 η5 := by
    simp only [l, Tele.err, gStep, st3, st4, st5, st6, st7, st10, st11, approxBudget, ← hew, ← hed]
    push_cast; ring
  -- the step hypotheses along the exact path
  have hg : Tele.Good l ψ := by
    dsimp only [l, st3, st4, st5, st6, st7, st10, st11]
    refine good_gStep qs _ (good_gStep qs _ ?_)
    refine ⟨D1.op_add, D1.op_smul, QFTLayers.sf_diag_isometry D1, by simp, norm_eval_gate _ _, ?_, ?_⟩
    · simpa using diagOnSpan qs D1 _ η1 s.w.AF (Frame.evalL (Rw ;; s.w.U1g ;; Rw)) (fun b _ => w1 b)
        (s.step3_ket qs) _ h3
    refine ⟨LowerGateClass.evalL_add _, LowerGateClass.evalL_smul _, adj_iso qs (sf_Frag_pgQFT _ _), by
      rw [Complex.norm_exp_ofReal_mul_I], by dsimp only; rw [s.middleQFT4 qs Vw]; exact norm_eval_gate _ _,
      Reference.ve_p18_adj qs s.workQR s.p s.p_ge Vw _, ?_⟩
    refine ⟨LowerGateClass.evalL_add _, LowerGateClass.evalL_smul _, sf_norm_evalL_IsoFrag (sf_Frag_pgQFT _ _),
      by rw [Complex.norm_exp_ofReal_mul_I], by dsimp only; rw [s.middleQFT5 qs Ud]; exact norm_eval_gate _ _,
      Reference.ve_p18_trunc qs s.dcQR s.p s.p_ge Ud _, ?_⟩
    refine ⟨D2.op_add, D2.op_smul, QFTLayers.sf_diag_isometry D2, by simp, norm_eval_gate _ _, ?_, ?_⟩
    · simpa using diagOnSpan qs D2 _ η2 s.w.env.circuit_workspace.step2Workspace.Clean
        (Frame.evalL (Rd ;; PP ;; Rd)) (fun b _ => w2 b) (s.step6_ket qs) _ h6
    refine ⟨LowerGateClass.evalL_add _, LowerGateClass.evalL_smul _, adj_iso qs (sf_Frag_pgQFT _ _), by
      rw [Complex.norm_exp_ofReal_mul_I], by dsimp only; rw [s.middleQFT7 qs Vd]; exact norm_eval_gate _ _,
      Reference.ve_p18_adj qs s.dcQR s.p s.p_ge Vd _, ?_⟩
    refine good_gStep qs _ (good_gStep qs _ ?_)
    refine ⟨LowerGateClass.evalL_add _, LowerGateClass.evalL_smul _, sf_norm_evalL_IsoFrag (sf_Frag_pgQFT _ _),
      by rw [Complex.norm_exp_ofReal_mul_I], by dsimp only; rw [s.middleQFT10 qs Uw]; exact norm_eval_gate _ _,
      Reference.ve_p18_trunc qs s.workQR s.p s.p_ge Uw _, ?_⟩
    refine ⟨D5.op_add, D5.op_smul, QFTLayers.sf_diag_isometry D5, by simp, norm_eval_gate _ _, ?_, ?_⟩
    · simpa using diagOnSpan qs D5 _ η5 s.w.AF (Frame.evalL (Rw ;; s.w.U5g ;; Rw)) (fun b _ => w5 b)
        (s.step11_ket qs) _ h11
    exact good_gStep qs _ (good_gStep qs _ trivial)
  have ht := Tele.telescope hg
  rw [hA, hE, hphase, herr, one_smul] at ht
  exact ht

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.coherentToChainG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.coherentToChainG
