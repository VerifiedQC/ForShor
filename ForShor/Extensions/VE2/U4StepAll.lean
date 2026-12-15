/-
Provenance (VE-2, V4'': the measured U4 reset on every clean state; by hand). Strengthens VE-P20's `U4StepClaim`
(promoted `Proofs/U4Step`): the flag need not equal the predicate. IF's instrument (H, measure+reset, on outcome 1
the correction `X;H;sU4;H;X`) equals `sU4` followed by the ideal flag slot on every `Clean` state: both outcome
branches carry the sign `(−1)^{h ⊕ f}`. Reuses VE-P20's lemmas `sf4_mrb_H_ket`, `sf4_corr_w0`.
-/
import ForShor.Extensions.VE2.Proofs.U4Step

/-! # `U4StepAllClaim`, stated and proved -/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

section Gen

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem u4all_ket_case (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (o : Bool) (b : qs.Basis) (hb : Clean b) :
    LowerGateClass.evalL (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id)
      (measureResetBranch q o (qs.eval (Gate.H q) (qs.ket b))) =
    measureResetBranch q o (qs.eval (Gate.H q) (qs.eval sU4 (qs.ket b))) := by
  have hs : qs.eval sU4 (qs.ket b) =
      qs.ket (sf_setq q (if RegEncoding.bit q b = f b then 0 else 1) b) := h3 b hb
  rw [hs, sf4_mrb_H_ket, sf4_mrb_H_ket, sf_setq_setq']
  have hbit : RegEncoding.bit q (sf_setq q (if RegEncoding.bit q b = f b then 0 else 1) b) =
      xor (RegEncoding.bit q b) (f b) := by
    split_ifs with h
    · rw [sf_bit_setq_self q 0 (by norm_num)]; rw [h]; simp
    · rw [sf_bit_setq_self q 1 (by norm_num)]
      cases hq : RegEncoding.bit q b <;> cases hf : f b <;> simp_all
  rw [hbit]
  cases o with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [LowerGateClass.evalL_id]
  | true =>
    simp only [ite_true]
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul,
      sf4_corr_w0 (qs := qs) L hL q sU4 hU f Clean h1 h2 h3 b hb]
    cases RegEncoding.bit q b <;> cases f b <;> simp

theorem u4all_closure_case (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (o : Bool) (φ : qs.State) (hφ : CleanClosure Clean φ) :
    LowerGateClass.evalL (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id)
      (measureResetBranch q o (qs.eval (Gate.H q) φ)) =
    measureResetBranch q o (qs.eval (Gate.H q) (qs.eval sU4 φ)) := by
  induction hφ with
  | zero =>
    have h := LowerGateClass.evalL_smul (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id) (0 : ℂ) (0 : qs.State)
    simp only [zero_smul] at h
    simp [Shor.VE2.measureResetBranch_zero, h]
  | ket b hb => exact u4all_ket_case L hL q sU4 hU f Clean h1 h2 h3 o b hb
  | add hψ hχ ihψ ihχ =>
    rw [QSemantics.eval_add, Shor.Readout.measureResetBranch_add_loc, LowerGateClass.evalL_add,
      ihψ, ihχ, QSemantics.eval_add, QSemantics.eval_add,
      Shor.Readout.measureResetBranch_add_loc]
  | smul a hψ ih =>
    rw [QSemantics.eval_smul, Shor.Readout.measureResetBranch_smul_loc, LowerGateClass.evalL_smul,
      ih, QSemantics.eval_smul, QSemantics.eval_smul, Shor.Readout.measureResetBranch_smul_loc]

theorem u4all_eval (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (ψ : MState qs) (hψ : ∀ r, CleanClosure Clean (ψ r)) :
    (u4X L q sU4 hU).eval ψ = (MGateX.seq (.unitary sU4) (auxFlag q)).eval ψ := by
  funext r
  rcases List.eq_nil_or_concat r with rfl | ⟨r', o, rfl⟩
  · simp [MGateX.eval, u4X, auxFlag]
  · have key := u4all_closure_case (qs := qs) L hL q sU4 hU f Clean h1 h2 h3 o (ψ r') (hψ r')
    simp only [List.concat_eq_append] at *
    simp [MGateX.eval, u4X, auxFlag]
    cases o <;> simp at key ⊢ <;> exact key

end Gen

namespace Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **The U4 step on every clean state.** As `U4StepClaim`, without the hypothesis that the flag equals `f`. -/
def U4StepAllClaim : Prop :=
  ∀ (f : qs.Basis → Bool) (Clean : qs.Basis → Prop),
    (∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg s.w.flag) v b)) →
    (∀ b v, f (RegEncoding.writeNat (qubitReg s.w.flag) v b) = f b) →
    (∀ b, Clean b → qs.eval s.sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg s.w.flag)
        (if RegEncoding.bit s.w.flag b = f b then 0 else 1) b)) →
    ∀ (ψ : MState qs), (∀ r, CleanClosure Clean (ψ r)) →
      (u4X s.L s.w.flag s.sU4 s.sU4_classical).eval ψ =
        (MGateX.seq (.unitary s.sU4) (auxFlag s.w.flag)).eval ψ

theorem u4StepAll : s.U4StepAllClaim qs := by
  intro f Clean h1 h2 h3 ψ hψ
  exact u4all_eval s.L s.L_adm s.w.flag s.sU4 s.sU4_classical f Clean h1 h2 h3 ψ hψ

end Setup

end Shor.VE2

/-- info: 'Shor.VE2.Setup.u4StepAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.u4StepAll
