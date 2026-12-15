import Mathlib.Data.Nat.Bitwise
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Correctness
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Lowerable
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Compilation
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec.Readiness
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanSemanticsRule

namespace Shor
open Gate
open Operations

/-!
# Phase-Product Plan Semantics

This file defines the semantic readiness predicate for lowering plans and proves
the core interpreter theorem: evaluating the low-level circuit selected by a
ready plan agrees with the high-level gate stored in that plan. It also proves
the one-step semantic facts for compiled signed and controlled signed recursive
phase-product nodes.
-/

/-! =========================================================
    Correctness Of One Compiled Recursive Step

    These lemmas identify the low-level interpreter for a single compiled signed
    or controlled signed phase-product plan with the corresponding high-level
    gate.
========================================================= -/

/-- A compiled signed recursive phase-product gate evaluates to its source signed phase product. -/
lemma eval_compiledSignedPhaseGate_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (k : ℕ)
    (hk : 1 < k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hInterp : GoodToomCookPoints k pts hpts)
    (ops : Prog k)
    (hC : ProgConsumesPtsSafe (k := k) (by omega) State.start_state ops pts)
    (hRun : run? ops State.start_state = some State.start_state)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z k)
    (hlayout : layout.Valid)
    (ψ : qs.State)
    (hclean : CleanWorkspaceState qs (initSignedLayoutState layout) (scanNeededWidths x z ops) ψ) :
    qs.eval (compiledSignedPhaseGate k hk pts hpts ops phi x z layout) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ := by
  unfold compiledSignedPhaseGate
  rw [cramerCoeffFromPtsWidth_eq_phaseCoeffFromPtsWidth pts hpts hInterp]
  apply eval_compileOpsToSignedGate_correct
    (qs := qs) (k := k) (hk := hk) (phi := phi) (x := x) (z := z) (layout := layout) (hlayout := hlayout)
    (pts := pts) (hpts := hpts) (hInterp := hInterp) (ψ := ψ) (ops := ops) (hC := hC)
    (run_ops_start_state := hRun)
  exact hclean

/-- A compiled controlled signed recursive phase-product gate evaluates to its source controlled gate. -/
lemma eval_compiledCSignedPhaseGate_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (k : ℕ)
    (hk : 1 < k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hInterp : GoodToomCookPoints k pts hpts)
    (ops : Prog k)
    (hC : ProgConsumesPtsSafe (k := k) (by omega) State.start_state ops pts)
    (hRun : run? ops State.start_state = some State.start_state)
    (ctrl : ℕ)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z k)
    (hlayout : layout.Valid)
    (hctrl : layout.ControlDisjoint ctrl)
    (ψ : qs.State)
    (hclean : CleanWorkspaceState qs (initSignedLayoutState layout) (scanNeededWidths x z ops) ψ) :
    qs.eval (compiledCSignedPhaseGate k hk pts hpts ops ctrl phi x z layout) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ := by
  unfold compiledCSignedPhaseGate
  rw [cramerCoeffFromPtsWidth_eq_phaseCoeffFromPtsWidth pts hpts hInterp]
  apply eval_compileOpsToCSignedGate_correct
    (qs := qs) (k := k) (hk := hk) (ctrl := ctrl) (phi := phi) (x := x) (z := z)
    (layout := layout) (hlayout := hlayout) (hctrl := hctrl) (pts := pts) (hpts := hpts) (hInterp := hInterp)
    (ops := ops) (hC := hC) (hRun := hRun) (ψ := ψ)
  exact hclean

/-! =========================================================
    Plan-Directed Interpreter Correctness

    The main induction follows the structure of a lowering plan. Each
    constructor is interpreted by the low-level evaluator and compared with the
    high-level gate it implements; recursive nodes use readiness to discharge
    the child call.
========================================================= -/

/-- Correctness of the recursive lowering-plan interpreter under the semantic readiness predicate. -/
lemma evalL_lowerGateRec_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    (hP : P.Admissible)
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) :
    ∀ ψ : qs.State,
      PhaseLoweringReady qs plan ψ →
      LowerGateClass.evalL (qs := qs) (lowerGateRec plan) ψ = qs.eval U ψ := by
  induction plan with
  | id initSize =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) LowGate.id ψ = qs.eval Gate.id ψ
      calc
        LowerGateClass.evalL (qs := qs) LowGate.id ψ = ψ := LowerGateClass.evalL_id (qs := qs) ψ
        _ = qs.eval Gate.id ψ := (qs.eval_id ψ).symm
  | seq left right ihLeft ihRight =>
      intro ψ hready
      change
        PhaseLoweringReady qs left ψ ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
        at hready
      rcases hready with ⟨hleft, hright⟩
      change
        LowerGateClass.evalL (qs := qs) (LowGate.seq (lowerGateRec left) (lowerGateRec right)) ψ
          = qs.eval _ ψ
      rw [LowerGateClass.evalL_seq]
      rw [ihRight _ hright]
      rw [ihLeft _ hleft]
      exact (qs.eval_seq _ _ ψ).symm
  | H initSize qbit =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.H qbit) ψ = qs.eval (Gate.H qbit) ψ
      exact LowerGateClass.evalL_H (qs := qs) qbit ψ
  | X initSize qbit =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.X qbit) ψ = qs.eval (Gate.X qbit) ψ
      exact LowerGateClass.evalL_X (qs := qs) qbit ψ
  | ShiftL initSize r n =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.ShiftL r n) ψ = qs.eval (Gate.ShiftL r n) ψ
      exact LowerGateClass.evalL_shiftL (qs := qs) r n ψ
  | ShiftR initSize r n =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.ShiftR r n) ψ = qs.eval (Gate.ShiftR r n) ψ
      exact LowerGateClass.evalL_shiftR (qs := qs) r n ψ
  | Negate initSize r =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.Negate r) ψ = qs.eval (Gate.Negate r) ψ
      exact LowerGateClass.evalL_negate (qs := qs) r ψ
  | AddScaled initSize dst src negSrc shift =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.AddScaled dst src negSrc shift) ψ
          = qs.eval (Gate.AddScaled dst src negSrc shift) ψ
      exact LowerGateClass.evalL_addScaled (qs := qs) dst src negSrc shift ψ
  | zeroExtend initSize r n =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.zeroExtend r n) ψ = qs.eval (Gate.zeroExtend r n) ψ
      exact LowerGateClass.evalL_zeroExtend (qs := qs) r n ψ
  | signExtend initSize r n =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.signExtend r n) ψ = qs.eval (Gate.signExtend r n) ψ
      exact LowerGateClass.evalL_signExtend (qs := qs) r n ψ
  | zeroDealloc initSize r n =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.zeroDealloc r n) ψ = qs.eval (Gate.zeroDealloc r n) ψ
      exact LowerGateClass.evalL_zeroDealloc (qs := qs) r n ψ
  | signDealloc initSize r n =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.signDealloc r n) ψ = qs.eval (Gate.signDealloc r n) ψ
      exact LowerGateClass.evalL_signDealloc (qs := qs) r n ψ
  | RadixReverse initSize r m =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.RadixReverse r m) ψ
          = qs.eval (Gate.RadixReverse r m) ψ
      exact LowerGateClass.evalL_radixReverse (qs := qs) r m ψ
  | signedBase phi x z =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.Naive_SignedPhaseProd phi x z) ψ
          = qs.eval (Gate.SignedPhaseProd phi x z) ψ
      exact LowerGateClass.evalL_naive_signedPhaseProd (qs := qs) phi x z ψ
  | signedStep phi x z T layout child ihChild =>
      intro ψ hready
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        PhaseLoweringReady qs child ψ
        at hready
      rcases hready with ⟨⟨hT, -, hlayout, -⟩, hclean, hchild⟩
      -- The table this node uses is admissible because the policy is, and the
      -- readiness facts say the policy chose it here.
      obtain ⟨hInterp, hC, hRun⟩ := hP.of_choose hT
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.SignedPhaseProd phi x z) ψ
      calc
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
            = qs.eval (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) ψ :=
          ihChild ψ hchild
        _ = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
          eval_compiledSignedPhaseGate_correct_by (R := P.widthRule) qs T.k T.hk T.pts T.hpts hInterp T.ops hC hRun
            phi x z layout hlayout ψ hclean
  | cSignedBase ctrl phi x z =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.Naive_CSignedPhaseProd ctrl phi x z) ψ
          = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ
      exact LowerGateClass.evalL_naive_csignedPhaseProd (qs := qs) ctrl phi x z ψ
  | cSignedStep ctrl phi x z T layout child ihChild =>
      intro ψ hready
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        PhaseLoweringReady qs child ψ
        at hready
      rcases hready with ⟨⟨⟨hT, -, hlayout, -⟩, hctrl⟩, hclean, hchild⟩
      obtain ⟨hInterp, hC, hRun⟩ := hP.of_choose hT
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ
      calc
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
            = qs.eval (compiledCSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops ctrl phi x z layout) ψ :=
          ihChild ψ hchild
        _ = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
          eval_compiledCSignedPhaseGate_correct_by (R := P.widthRule) qs T.k T.hk T.pts T.hpts hInterp T.ops hC hRun
            ctrl phi x z layout hlayout hctrl ψ hclean
  | signedVia phi x z x' z' child ihChild =>
      intro ψ hready
      obtain ⟨hchild, hsame⟩ := hready
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.SignedPhaseProd phi x z) ψ
      rw [ihChild ψ hchild]
      clear hchild
      induction hsame with
      | zero => rw [qs.eval_zero, qs.eval_zero]
      | ket b h =>
          rw [PhaseSemantics.eval_SignedPhaseProd_ket, PhaseSemantics.eval_SignedPhaseProd_ket,
            h.1, h.2]
      | add _ _ ih1 ih2 => rw [qs.eval_add, qs.eval_add, ih1, ih2]
      | smul a _ ih => rw [qs.eval_smul, qs.eval_smul, ih]
  | cSignedVia ctrl phi x z x' z' child ihChild =>
      intro ψ hready
      obtain ⟨hchild, hsame⟩ := hready
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ
      rw [ihChild ψ hchild]
      clear hchild
      induction hsame with
      | zero => rw [qs.eval_zero, qs.eval_zero]
      | ket b h =>
          rw [PhaseSemantics.eval_CSignedPhaseProd_ket, PhaseSemantics.eval_CSignedPhaseProd_ket,
            h.1, h.2]
      | add _ _ ih1 ih2 => rw [qs.eval_add, qs.eval_add, ih1, ih2]
      | smul a _ ih => rw [qs.eval_smul, qs.eval_smul, ih]
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t =>
      intro ψ _
      change LowerGateClass.evalL (qs := qs) (LowGate.CNOT c t) ψ = qs.eval (Gate.CNOT c t) ψ
      exact LowerGateClass.evalL_CNOT (qs := qs) c t ψ
  | Toffoli initSize c₁ c₂ t =>
      intro ψ _
      change
        LowerGateClass.evalL (qs := qs) (LowGate.Toffoli c₁ c₂ t) ψ = qs.eval (Gate.Toffoli c₁ c₂ t) ψ
      exact LowerGateClass.evalL_Toffoli (qs := qs) c₁ c₂ t ψ
  | signedBy phi x z G child ihChild => intro _ h; exact False.elim h
  | cSignedBy ctrl phi x z G child ihChild => intro _ h; exact False.elim h

end Shor
