import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# Body builders whose recursion is indexed by checkpoint

A recursive step of a table of arity `k` contains `q k = 2k - 1` phase-product
*checkpoints*: the `phaseProduct i` operations of the table, numbered
`l : Fin (q k)` in program order by `annotatePhaseTermsAux`. Each acts on a
register slot `i : Fin k`.

The builders in `Statement.lean` (`planCompileAnnotatedOpsToSignedGateAux`,
`Policy.stepPlan` and their controlled twins) hand the callback the slot `i`
only, so the plan used at a checkpoint can depend on the slot and not on which
checkpoint it is. The builders here hand it the checkpoint `l` as well. They
produce a plan for the *same* gate, and with a callback that ignores `l` they
are the old builders (`..._eq_L` below), so nothing upstream changes.
-/

namespace Shor

open Gate Operations

/-- Plan for the annotated body circuit, using `recurse l i` at checkpoint `l`
(which acts on register slot `i`). -/
def planCompileAnnotatedOpsToSignedGateAuxL
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i))) :
    ∀ annotatedOps : List (AnnotatedOp k),
      PhaseLoweringPlan P initSize
        (compileAnnotatedOpsToSignedGateAux k hk phi phaseCoeff st annotatedOps)
  | [] =>
      PhaseLoweringPlan.id initSize
  | ⟨op, phaseTerm?⟩ :: rest =>
      let tail :=
        planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize phi phaseCoeff st recurse rest
      match op with
      | .shiftL i n =>
          PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftL initSize (st.xslot i) n)
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftL initSize (st.zslot i) n) tail)
      | .shiftR i n =>
          PhaseLoweringPlan.seq
            (PhaseLoweringPlan.ShiftR initSize (st.xslot i) n)
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftR initSize (st.zslot i) n) tail)
      | .negate i =>
          PhaseLoweringPlan.seq
            (PhaseLoweringPlan.Negate initSize (st.xslot i))
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.Negate initSize (st.zslot i)) tail)
      | .addScaled dst src negSrc shift =>
          PhaseLoweringPlan.seq
            (PhaseLoweringPlan.AddScaled initSize (st.xslot dst) (st.xslot src) negSrc shift)
            (PhaseLoweringPlan.seq
              (PhaseLoweringPlan.AddScaled initSize
                (st.zslot dst) (st.zslot src) negSrc shift)
              tail)
      | .phaseProduct i =>
          match phaseTerm? with
          | some l =>
              PhaseLoweringPlan.seq (recurse l i (phi * phaseCoeff l)) tail
          | none =>
              tail

/-- Plan for the controlled annotated body circuit, using `recurse l i` at
checkpoint `l` (which acts on register slot `i`). -/
def planCompileAnnotatedOpsToCSignedGateAuxL
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (ctrl : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i))) :
    ∀ annotatedOps : List (AnnotatedOp k),
      PhaseLoweringPlan P initSize
        (controlPhaseLeaves ctrl
          (compileAnnotatedOpsToSignedGateAux k hk phi phaseCoeff st annotatedOps))
  | [] =>
      PhaseLoweringPlan.id initSize
  | ⟨op, phaseTerm?⟩ :: rest =>
      let tail :=
        planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk)
          initSize ctrl phi phaseCoeff st recurse rest
      match op with
      | .shiftL i n =>
          PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftL initSize (st.xslot i) n)
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftL initSize (st.zslot i) n) tail)
      | .shiftR i n =>
          PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftR initSize (st.xslot i) n)
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.ShiftR initSize (st.zslot i) n) tail)
      | .negate i =>
          PhaseLoweringPlan.seq (PhaseLoweringPlan.Negate initSize (st.xslot i))
            (PhaseLoweringPlan.seq (PhaseLoweringPlan.Negate initSize (st.zslot i)) tail)
      | .addScaled dst src negSrc shift =>
          PhaseLoweringPlan.seq
            (PhaseLoweringPlan.AddScaled initSize (st.xslot dst) (st.xslot src) negSrc shift)
            (PhaseLoweringPlan.seq
              (PhaseLoweringPlan.AddScaled initSize (st.zslot dst) (st.zslot src) negSrc shift)
              tail)
      | .phaseProduct i =>
          match phaseTerm? with
          | some l =>
              PhaseLoweringPlan.seq (recurse l i (phi * phaseCoeff l)) tail
          | none =>
              tail

/-- The slot-indexed builder is the checkpoint-indexed one with a callback
that ignores the checkpoint. -/
theorem planCompileAnnotatedOpsToSignedGateAux_eq_L
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i))) :
    ∀ annotatedOps : List (AnnotatedOp k),
      planCompileAnnotatedOpsToSignedGateAux (hk := hk) initSize phi phaseCoeff st recurse annotatedOps
        = planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize phi phaseCoeff st
            (fun _ => recurse) annotatedOps
  | [] => rfl
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToSignedGateAux_eq_L (hk := hk) initSize phi phaseCoeff st
        recurse rest
      cases op with
      | shiftL i n =>
          simp only [planCompileAnnotatedOpsToSignedGateAux, planCompileAnnotatedOpsToSignedGateAuxL, ih]
          rfl
      | shiftR i n =>
          simp only [planCompileAnnotatedOpsToSignedGateAux, planCompileAnnotatedOpsToSignedGateAuxL, ih]
          rfl
      | negate i =>
          simp only [planCompileAnnotatedOpsToSignedGateAux, planCompileAnnotatedOpsToSignedGateAuxL, ih]
          rfl
      | addScaled dst src negSrc shift =>
          simp only [planCompileAnnotatedOpsToSignedGateAux, planCompileAnnotatedOpsToSignedGateAuxL, ih]
          rfl
      | phaseProduct i =>
          cases phaseTerm? with
          | some l =>
              simp only [planCompileAnnotatedOpsToSignedGateAux,
                planCompileAnnotatedOpsToSignedGateAuxL, ih]
              rfl
          | none =>
              simp only [planCompileAnnotatedOpsToSignedGateAux,
                planCompileAnnotatedOpsToSignedGateAuxL, ih]
              rfl

/-- The controlled twin. -/
theorem planCompileAnnotatedOpsToCSignedGateAux_eq_L
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (ctrl : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i))) :
    ∀ annotatedOps : List (AnnotatedOp k),
      planCompileAnnotatedOpsToCSignedGateAux (hk := hk) initSize ctrl phi phaseCoeff st recurse
          annotatedOps
        = planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl phi phaseCoeff st
            (fun _ => recurse) annotatedOps
  | [] => rfl
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToCSignedGateAux_eq_L (hk := hk) initSize ctrl phi phaseCoeff st
        recurse rest
      cases op with
      | shiftL i n =>
          simp only [planCompileAnnotatedOpsToCSignedGateAux, planCompileAnnotatedOpsToCSignedGateAuxL, ih]
          rfl
      | shiftR i n =>
          simp only [planCompileAnnotatedOpsToCSignedGateAux, planCompileAnnotatedOpsToCSignedGateAuxL, ih]
          rfl
      | negate i =>
          simp only [planCompileAnnotatedOpsToCSignedGateAux, planCompileAnnotatedOpsToCSignedGateAuxL, ih]
          rfl
      | addScaled dst src negSrc shift =>
          simp only [planCompileAnnotatedOpsToCSignedGateAux, planCompileAnnotatedOpsToCSignedGateAuxL, ih]
          rfl
      | phaseProduct i =>
          cases phaseTerm? with
          | some l =>
              simp only [planCompileAnnotatedOpsToCSignedGateAux,
                planCompileAnnotatedOpsToCSignedGateAuxL, ih]
              rfl
          | none =>
              simp only [planCompileAnnotatedOpsToCSignedGateAux,
                planCompileAnnotatedOpsToCSignedGateAuxL, ih]
              rfl

namespace Tree

/-- `Policy.stepPlan` with the children indexed by checkpoint: allocation,
the annotated body with `recurse l i` at checkpoint `l`, deallocation. -/
def stepPlanL
    (P : ShorLoweringPolicy)
    (T : ToomCookTable)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i))) :
    PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
      (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) :=
  let src : LayoutState T.k := initSignedLayoutState layout
  let dst : LayoutState T.k := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
  PhaseLoweringPlan.seq (planCompileSignedAllocations (nextSignedWidthBy P.widthRule x z T.ops) src dst)
    (PhaseLoweringPlan.seq
      (planCompileAnnotatedOpsToSignedGateAuxL (hk := T.hk) (nextSignedWidthBy P.widthRule x z T.ops) phi
        (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts) dst recurse (annotatePhaseTermsAux T.k 0 T.ops))
      (planCompileSignedDeallocations (nextSignedWidthBy P.widthRule x z T.ops) src dst))

/-- `Policy.cStepPlan` with the children indexed by checkpoint. -/
def cStepPlanL
    (P : ShorLoweringPolicy)
    (T : ToomCookTable)
    (ctrl : ℕ)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i))) :
    PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
      (compiledCSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops ctrl phi x z layout) := by
  let src : LayoutState T.k := initSignedLayoutState layout
  let dst : LayoutState T.k := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
  have plan :
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (compileSignedAllocations T.k src dst ;;
          controlPhaseLeaves ctrl (compileAnnotatedOpsToSignedGateAux T.k T.hk phi
            (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts) dst (annotatePhaseTermsAux T.k 0 T.ops)) ;;
          compileSignedDeallocations T.k src dst) :=
    PhaseLoweringPlan.seq (planCompileSignedAllocations (nextSignedWidthBy P.widthRule x z T.ops) src dst)
      (PhaseLoweringPlan.seq
        (planCompileAnnotatedOpsToCSignedGateAuxL (hk := T.hk) (nextSignedWidthBy P.widthRule x z T.ops) ctrl phi
          (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts) dst recurse (annotatePhaseTermsAux T.k 0 T.ops))
        (planCompileSignedDeallocations (nextSignedWidthBy P.widthRule x z T.ops) src dst))
  simpa [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
    controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
    controlPhaseLeaves_compileSignedDeallocations, src, dst] using plan

/-- `Policy.stepPlan` is `stepPlanL` with children that ignore the checkpoint. -/
theorem stepPlan_eq_L
    (P : ShorLoweringPolicy)
    (T : ToomCookTable)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i))) :
    Policy.stepPlan P T phi x z layout recurse = stepPlanL P T phi x z layout (fun _ => recurse) := by
  unfold Policy.stepPlan stepPlanL
  dsimp only
  rw [planCompileAnnotatedOpsToSignedGateAux_eq_L]

end Tree

end Shor
