import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Linearity
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec.OffersReadiness

/-!
# Plan semantics under per-call readiness

`PlanSemantics.lean` and `Linearity.lean` restated for `PhaseLoweringOffersReady`
(`Spec/OffersReadiness.lean`): the interpreter theorem and closure of readiness under addition
and scalar multiplication. The proofs are upstream's, case for case; the one difference is that a
recursive step learns its table's admissibility from `P.Offers T`
(`ShorLoweringPolicy.Admissible.of_offers`) where upstream learns it from `P.choose`.
-/

namespace Shor
open Gate
open Operations

/-- Transport per-call readiness across an equality of high-level gates in a plan type. -/
lemma PhaseLoweringOffersReady.cast_gate_mpr
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [LowerGateClass qs]
    [GateSemanticsFacts qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U V : Gate}
    (h : V = U)
    (plan : PhaseLoweringPlan P initSize U)
    {ψ : qs.State}
    (hready : PhaseLoweringOffersReady qs plan ψ) :
    PhaseLoweringOffersReady qs
      (Eq.mpr (congrArg (PhaseLoweringPlan P initSize) h) plan) ψ := by
  subst V
  exact hready

/-- `evalL_lowerGateRec_correct` under `PhaseLoweringOffersReady`: the step's table need only be
one the policy offers. -/
lemma evalL_lowerGateRec_correct_offers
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
      PhaseLoweringOffersReady qs plan ψ →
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
        PhaseLoweringOffersReady qs left ψ ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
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
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        PhaseLoweringOffersReady qs child ψ
        at hready
      rcases hready with ⟨⟨hT, -, hlayout, -⟩, hclean, hchild⟩
      -- The table this node uses is admissible because the policy is, and the
      -- readiness facts say the policy offers it.
      obtain ⟨hInterp, hC, hRun⟩ := hP.of_offers hT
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
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        PhaseLoweringOffersReady qs child ψ
        at hready
      rcases hready with ⟨⟨⟨hT, -, hlayout, -⟩, hctrl⟩, hclean, hchild⟩
      obtain ⟨hInterp, hC, hRun⟩ := hP.of_offers hT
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
  | signedBy phi x z G child ihChild =>
      intro ψ hready
      obtain ⟨hchild, hsame⟩ := hready
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.SignedPhaseProd phi x z) ψ
      rw [ihChild ψ hchild]
      exact hsame
  | cSignedBy ctrl phi x z G child ihChild =>
      intro ψ hready
      obtain ⟨hchild, hsame⟩ := hready
      change
        LowerGateClass.evalL (qs := qs) (lowerGateRec child) ψ
          = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ
      rw [ihChild ψ hchild]
      exact hsame

/-- Readiness is closed under addition of states. -/
lemma PhaseLoweringOffersReady.add
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    {ψ φ : qs.State}
    (hψ : PhaseLoweringOffersReady qs plan ψ)
    (hφ : PhaseLoweringOffersReady qs plan φ) :
    PhaseLoweringOffersReady qs plan (ψ + φ) := by
  induction plan generalizing ψ φ with
  | id initSize =>
      trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringOffersReady qs left ψ
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
        at hψ
      change
        PhaseLoweringOffersReady qs left φ
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) φ)
        at hφ
      rcases hψ with ⟨hψLeft, hψRight⟩
      rcases hφ with ⟨hφLeft, hφRight⟩
      change
        PhaseLoweringOffersReady qs left (ψ + φ)
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) (ψ + φ))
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
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringOffersReady qs child ψ
        at hψ
      change
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) φ
          ∧
        PhaseLoweringOffersReady qs child φ
        at hφ
      rcases hψ with ⟨hok, hψClean, hψChild⟩
      rcases hφ with ⟨-, hφClean, hφChild⟩
      change
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (ψ + φ)
          ∧
        PhaseLoweringOffersReady qs child (ψ + φ)
      exact ⟨hok, CleanClosure.add hψClean hφClean, ihChild hψChild hφChild⟩
  | cSignedBase ctrl phase x z =>
      trivial
  | cSignedStep
      ctrl phase x z T layout child ihChild =>
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringOffersReady qs child ψ
        at hψ
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) φ
          ∧
        PhaseLoweringOffersReady qs child φ
        at hφ
      rcases hψ with ⟨hok, hψClean, hψChild⟩
      rcases hφ with ⟨-, hφClean, hφChild⟩
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (ψ + φ)
          ∧
        PhaseLoweringOffersReady qs child (ψ + φ)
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
  | signedBy phase x z G child ihChild =>
      exact ⟨ihChild hψ.1 hφ.1, by rw [qs.eval_add, qs.eval_add, hψ.2, hφ.2]⟩
  | cSignedBy ctrl phase x z G child ihChild =>
      exact ⟨ihChild hψ.1 hφ.1, by rw [qs.eval_add, qs.eval_add, hψ.2, hφ.2]⟩

/-- Readiness is closed under scalar multiplication. -/
lemma PhaseLoweringOffersReady.smul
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
    (hψ : PhaseLoweringOffersReady qs plan ψ) :
    PhaseLoweringOffersReady qs plan (a • ψ) := by
  induction plan generalizing ψ with
  | id initSize =>
      trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringOffersReady qs left ψ
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
        at hψ
      rcases hψ with ⟨hLeft, hRight⟩
      change
        PhaseLoweringOffersReady qs left (a • ψ)
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) (a • ψ))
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
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringOffersReady qs child ψ
        at hψ
      rcases hψ with ⟨hok, hClean, hChild⟩
      change
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (a • ψ)
          ∧
        PhaseLoweringOffersReady qs child (a • ψ)
      exact ⟨hok, CleanClosure.smul a hClean, ihChild hChild⟩
  | cSignedBase ctrl phase x z =>
      trivial
  | cSignedStep
      ctrl phase x z T layout child ihChild =>
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ
          ∧
        PhaseLoweringOffersReady qs child ψ
        at hψ
      rcases hψ with ⟨hok, hClean, hChild⟩
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) (a • ψ)
          ∧
        PhaseLoweringOffersReady qs child (a • ψ)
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
  | signedBy phase x z G child ihChild =>
      exact ⟨ihChild hψ.1, by rw [qs.eval_smul, qs.eval_smul, hψ.2]⟩
  | cSignedBy ctrl phase x z G child ihChild =>
      exact ⟨ihChild hψ.1, by rw [qs.eval_smul, qs.eval_smul, hψ.2]⟩

end Shor
