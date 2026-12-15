import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanSemantics
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanBuilders
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec.Cleanliness

namespace Shor
open Gate
open Operations

/-!
# Phase-Product Lowering Linearity
This file contains the semantic closure lemmas used to lift basis-level
readiness and cleanliness proofs to arbitrary quantum states. It proves that
phase products preserve clean recursive workspace and that recursive-plan
evaluation and readiness respect zero, addition, and scalar multiplication.
-/

/-! =========================================================
    Cleanliness Preservation And Linear Closure
    Phase products act by phases on basis states, so they preserve recursive
    workspace-clean predicates. The rest of this file shows that low-level
    evaluation and readiness are closed under the vector-space operations used
    by the quantum semantics.
========================================================= -/

/-- A signed phase product preserves recursive workspace cleanliness. -/
lemma eval_SignedPhaseProd_preserves_recursiveWorkspaceClean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (phi : Angle)
    (x z : ExtReg)
    {ψ : qs.State}
    (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.SignedPhaseProd phi x z) ψ) := by
  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact CleanClosure.zero
  | ket b hcleanBasis =>
      rw [PhaseSemantics.eval_SignedPhaseProd_ket]
      exact CleanClosure.smul _ (CleanClosure.ket b hcleanBasis)
  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact CleanClosure.add ihψ ihφ
  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact CleanClosure.smul a ihψ
/-- A ready policy plan preserves recursive workspace cleanliness after
low-level evaluation. -/
lemma Policy.signedPlan_preserves_clean_of_ready
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (phi : Angle)
    (x z : ExtReg)
    (ψ : qs.State)
    (hclean : RecursiveWorkspaceCleanState qs x z ψ)
    (hready : PhaseLoweringReady qs (Policy.signedPlan P phi x z) ψ)
    (hP : P.Admissible) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec (Policy.signedPlan P phi x z)) ψ) := by
  have heval :
      LowerGateClass.evalL (qs := qs)
        (lowerGateRec (Policy.signedPlan P phi x z)) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
    evalL_lowerGateRec_correct (qs := qs) hP (Policy.signedPlan P phi x z) ψ hready
  rw [heval]
  exact eval_SignedPhaseProd_preserves_recursiveWorkspaceClean qs phi x z hclean

/-- A ready standard plan preserves recursive workspace cleanliness after
low-level evaluation: the constant-policy instance of the lemma above. -/
lemma standardSignedPhaseLoweringPlan_preserves_clean_of_ready
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (k : ℕ)
    (hk : 1 < k)
    (phi : Angle)
    (x z : ExtReg)
    (ops : Prog k)
    {pts : List Point}
    {hpts : pts.length = q k}
    (ψ : qs.State)
    (hclean : RecursiveWorkspaceCleanState qs x z ψ)
    (hready :
      PhaseLoweringReady qs (standardSignedPhaseLoweringPlan k hk phi x z ops pts hpts) ψ)
    (hInterp : GoodToomCookPoints k pts hpts)
    (hC :
      ProgConsumesPtsSafe (k := k) (by omega) State.start_state ops pts)
    (hRun : run? ops State.start_state = some State.start_state) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec (standardSignedPhaseLoweringPlan k hk phi x z ops pts hpts)) ψ) :=
  Policy.signedPlan_preserves_clean_of_ready qs
    (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) phi x z ψ hclean hready
    (ShorLoweringPolicy.constPolicy_admissible ⟨hInterp, hC, hRun⟩)

/-- Low-level evaluation of a recursive plan maps the zero state to zero. -/
lemma evalL_lowerGateRec_zero
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) :
    LowerGateClass.evalL (qs := qs) (lowerGateRec plan) 0 = 0 := by
  exact LowerGateClass.evalL_zero (qs := qs) (lowerGateRec plan)

/-- A valid plan is ready on the zero state. -/
lemma PhaseLoweringReady.zero
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    (hv : plan.Valid) :
    PhaseLoweringReady qs plan 0 := by
  induction plan with
  | id initSize =>
      trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringReady qs left 0
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) 0)
      constructor
      · exact ihLeft hv.1
      · rw [evalL_lowerGateRec_zero]
        exact ihRight hv.2
  | H initSize qbit =>
      trivial
  | X initSize qbit =>
      trivial
  | ShiftL initSize r n =>
      trivial
  | ShiftR initSize r n =>
      trivial
  | Negate initSize r =>
      trivial
  | AddScaled initSize dst src negSrc shift =>
      trivial
  | zeroExtend initSize r n =>
      trivial
  | signExtend initSize r n =>
      trivial
  | zeroDealloc initSize r n =>
      trivial
  | signDealloc initSize r n =>
      trivial
  | RadixReverse initSize r m =>
      trivial
  | signedBase phi x z =>
      trivial
  | signedStep
      phi x z T layout child ihChild =>
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) 0
          ∧
        PhaseLoweringReady qs child 0
      exact ⟨hv.1, CleanClosure.zero, ihChild hv.2⟩
  | cSignedBase ctrl phi x z =>
      trivial
  | cSignedStep
      ctrl phi x z T layout child ihChild =>
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) 0
          ∧
        PhaseLoweringReady qs child 0
      exact ⟨hv.1, CleanClosure.zero, ihChild hv.2⟩
  | signedVia phi x z x' z' child ihChild => exact False.elim hv
  | cSignedVia ctrl phi x z x' z' child ihChild => exact False.elim hv
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => trivial
  | Toffoli initSize c₁ c₂ t => trivial
  | signedBy phi x z G child ihChild => exact False.elim hv
  | cSignedBy ctrl phi x z G child ihChild => exact False.elim hv

/-- Low-level evaluation of a recursive plan is additive. -/
lemma evalL_lowerGateRec_add
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    (ψ φ : qs.State) :
    LowerGateClass.evalL (qs := qs) (lowerGateRec plan) (ψ + φ)
      = LowerGateClass.evalL (qs := qs) (lowerGateRec plan) ψ
        + LowerGateClass.evalL (qs := qs) (lowerGateRec plan) φ := by
  exact LowerGateClass.evalL_add (qs := qs) (lowerGateRec plan) ψ φ

/-- Readiness is closed under addition of states. -/
lemma PhaseLoweringReady.add
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    {ψ φ : qs.State}
    (hψ : PhaseLoweringReady qs plan ψ)
    (hφ : PhaseLoweringReady qs plan φ) :
    PhaseLoweringReady qs plan (ψ + φ) := by
  induction plan generalizing ψ φ with
  | id initSize =>
      trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringReady qs left ψ
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
        at hψ
      change
        PhaseLoweringReady qs left φ
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) φ)
        at hφ
      rcases hψ with ⟨hψLeft, hψRight⟩
      rcases hφ with ⟨hφLeft, hφRight⟩
      change
        PhaseLoweringReady qs left (ψ + φ)
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) (ψ + φ))
      constructor
      · exact ihLeft hψLeft hφLeft
      · rw [evalL_lowerGateRec_add]
        exact ihRight hψRight hφRight
  | H initSize qbit =>
      trivial
  | X initSize qbit =>
      trivial
  | ShiftL initSize r n =>
      trivial
  | ShiftR initSize r n =>
      trivial
  | Negate initSize r =>
      trivial
  | AddScaled initSize dst src negSrc shift =>
      trivial
  | zeroExtend initSize r n =>
      trivial
  | signExtend initSize r n =>
      trivial
  | zeroDealloc initSize r n =>
      trivial
  | signDealloc initSize r n =>
      trivial
  | RadixReverse initSize r m =>
      trivial
  | signedBase phase x z =>
      trivial
  | signedStep
      phase x z T layout child ihChild =>
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringReady qs child ψ
        at hψ
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) φ
          ∧
        PhaseLoweringReady qs child φ
        at hφ
      rcases hψ with ⟨hok, hψClean, hψChild⟩
      rcases hφ with ⟨-, hφClean, hφChild⟩
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (ψ + φ)
          ∧
        PhaseLoweringReady qs child (ψ + φ)
      exact ⟨hok, CleanClosure.add hψClean hφClean, ihChild hψChild hφChild⟩
  | cSignedBase ctrl phase x z =>
      trivial
  | cSignedStep
      ctrl phase x z T layout child ihChild =>
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringReady qs child ψ
        at hψ
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) φ
          ∧
        PhaseLoweringReady qs child φ
        at hφ
      rcases hψ with ⟨hok, hψClean, hψChild⟩
      rcases hφ with ⟨-, hφClean, hφChild⟩
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (ψ + φ)
          ∧
        PhaseLoweringReady qs child (ψ + φ)
      exact ⟨hok, CleanClosure.add hψClean hφClean, ihChild hψChild hφChild⟩
  | signedVia phase x z x' z' child ihChild =>
      exact ⟨ihChild hψ.1 hφ.1, CleanClosure.add hψ.2 hφ.2⟩
  | cSignedVia ctrl phase x z x' z' child ihChild =>
      exact ⟨ihChild hψ.1 hφ.1, CleanClosure.add hψ.2 hφ.2⟩
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t =>
      trivial
  | Toffoli initSize c₁ c₂ t =>
      trivial
  | signedBy phase x z G child ihChild => exact False.elim hψ
  | cSignedBy ctrl phase x z G child ihChild => exact False.elim hψ

/-- Low-level evaluation of a recursive plan commutes with scalar multiplication. -/
lemma evalL_lowerGateRec_smul
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    (a : ℂ)
    (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (lowerGateRec plan) (a • ψ)
      = a • LowerGateClass.evalL (qs := qs) (lowerGateRec plan) ψ := by
  exact LowerGateClass.evalL_smul (qs := qs) (lowerGateRec plan) a ψ

/-- Readiness is closed under scalar multiplication. -/
lemma PhaseLoweringReady.smul
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    (a : ℂ)
    {ψ : qs.State}
    (hψ : PhaseLoweringReady qs plan ψ) :
    PhaseLoweringReady qs plan (a • ψ) := by
  induction plan generalizing ψ with
  | id initSize =>
      trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringReady qs left ψ
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
        at hψ
      rcases hψ with ⟨hLeft, hRight⟩
      change
        PhaseLoweringReady qs left (a • ψ)
          ∧
        PhaseLoweringReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) (a • ψ))
      constructor
      · exact ihLeft hLeft
      · rw [evalL_lowerGateRec_smul]
        exact ihRight hRight
  | H initSize qbit =>
      trivial
  | X initSize qbit =>
      trivial
  | ShiftL initSize r n =>
      trivial
  | ShiftR initSize r n =>
      trivial
  | Negate initSize r =>
      trivial
  | AddScaled initSize dst src negSrc shift =>
      trivial
  | zeroExtend initSize r n =>
      trivial
  | signExtend initSize r n =>
      trivial
  | zeroDealloc initSize r n =>
      trivial
  | signDealloc initSize r n =>
      trivial
  | RadixReverse initSize r m =>
      trivial
  | signedBase phase x z =>
      trivial
  | signedStep
      phase x z T layout child ihChild =>
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringReady qs child ψ
        at hψ
      rcases hψ with ⟨hok, hClean, hChild⟩
      change
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (a • ψ)
          ∧
        PhaseLoweringReady qs child (a • ψ)
      exact ⟨hok, CleanClosure.smul a hClean, ihChild hChild⟩
  | cSignedBase ctrl phase x z =>
      trivial
  | cSignedStep
      ctrl phase x z T layout child ihChild =>
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringReady qs child ψ
        at hψ
      rcases hψ with ⟨hok, hClean, hChild⟩
      change
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (a • ψ)
          ∧
        PhaseLoweringReady qs child (a • ψ)
      exact ⟨hok, CleanClosure.smul a hClean, ihChild hChild⟩
  | signedVia phase x z x' z' child ihChild =>
      exact ⟨ihChild hψ.1, CleanClosure.smul a hψ.2⟩
  | cSignedVia ctrl phase x z x' z' child ihChild =>
      exact ⟨ihChild hψ.1, CleanClosure.smul a hψ.2⟩
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t =>
      trivial
  | Toffoli initSize c₁ c₂ t =>
      trivial
  | signedBy phase x z G child ihChild => exact False.elim hψ
  | cSignedBy ctrl phase x z G child ihChild => exact False.elim hψ

end Shor
