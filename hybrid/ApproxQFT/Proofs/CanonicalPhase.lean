import ApproxQFT.Proofs.RecursivePhaseNode

namespace ArithmeticAQFT

open Shor Operations SignedPhaseSummary

namespace CanonicalPhase

/-- The canonical emitter selected by presence of a control wire. -/
def circuit (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg) : LowGate :=
  match ctrl with
  | none => Policy.lowerSignedPhaseProd P φ x z
  | some c => Policy.lowerCSignedPhaseProd P c φ x z

def Workspace (P : ShorLoweringPolicy) (ctrl : Option ℕ) (x z : ExtReg) : Prop :=
  match ctrl with
  | none => Policy.WorkspaceOK P x z
  | some c => Policy.CWorkspaceOK P c x z

private theorem ordinary {P ctrl x z} (hw : Workspace P ctrl x z) : Policy.WorkspaceOK P x z := by
  cases ctrl with
  | none => exact hw
  | some c => exact (show Policy.CWorkspaceOK P c x z from hw).toWorkspaceOK

private theorem agreesLeaf {P ctrl x z} (hw : Workspace P ctrl x z) (φ : Angle) :
    Agrees (.leaf ctrl.isSome x.width z.width) P φ (signedLeafGate ctrl φ x z) := by
  have owned {r : ExtReg} {q : ℕ} (h : q ∈ r.active.qubits) : q ∈ r.ownedQubits := by
    simp [ExtReg.ownedQubits, h]
  have wires : SignedLeafWires ctrl x z := by
    refine ⟨List.disjoint_left.mpr (fun _ hx hz =>
      List.disjoint_left.mp (ordinary hw).owned_disjoint (owned hx) (owned hz)), ?_⟩
    cases ctrl with
    | none => simp
    | some c =>
      intro q hq
      have e : c = q := by simpa using hq
      subst q
      have hc := (show Policy.CWorkspaceOK P c x z from hw).control_disjoint
      exact ⟨fun h => hc.1 (owned h), fun h => hc.2 (owned h)⟩
  refine ⟨signedLeafResources_eq _ _ _ _ _ wires, ?_⟩
  change (PhaseFrequency.push φ (signedLeafFrequency _ 1 _ _ false)).histogram = _
  rw [signedLeafFrequency_push, mul_one]
  exact signedLeafFrequency_eq _ _ _ _ wires false

private theorem childWorkspace {P ctrl x z T} {layout : Gate.PhaseProductLayout x z T.k}
    (hs : Policy.StepSpec P T x z layout) (hw : Workspace P ctrl x z) (i : Fin T.k) :
    let dst := targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops)
    Workspace P ctrl (dst.xslot i) (dst.zslot i) := by
  cases ctrl with
  | none => exact hs.childWorkspace i
  | some c =>
    have hc := (show Policy.CWorkspaceOK P c x z from hw).control_disjoint
    have h := controlDisjoint_target layout c (neededWidthsBy P.widthRule x z T.ops)
      (Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hs.valid hc)
    exact ⟨hs.childWorkspace i, ⟨h.1 i, h.2 i⟩⟩

private theorem ends {P : ShorLoweringPolicy} {T : ToomCookTable} {x z : ExtReg}
    (layout : Gate.PhaseProductLayout x z T.k) (hs : Policy.StepSpec P T x z layout)
    (φ : Angle) :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
    let w := nextSignedWidthBy P.widthRule x z T.ops
    let endPrice := priced { cnot := growth T.k (phaseLimbWidth x z T.k) w x.width z.width }
    Agrees endPrice P φ (lowerGateRec (planCompileSignedAllocations (P := P) w src dst)) ∧
    Agrees endPrice P φ (lowerGateRec (planCompileSignedDeallocations (P := P) w src dst)) := by
  let src := initSignedLayoutState layout
  let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
  let w := nextSignedWidthBy P.widthRule x z T.ops
  have hk := T.hk
  let last : Fin T.k := ⟨T.k-1, by omega⟩
  have ht : isTopChunk last := by dsimp [isTopChunk,last]; omega
  obtain ⟨ha,hd⟩ := bookkeepingPasses (k := T.k) (by omega) src dst
  have hcost : extraDelta (src.xslot last) (dst.xslot last) + extraDelta (src.zslot last) (dst.zslot last) =
      growth T.k (phaseLimbWidth x z T.k) w x.width z.width := by
    simp only [extraDelta, src, dst, targetSignedLayoutState_xslot_width_by _ _ _ _ hs.capacity,
      targetSignedLayoutState_zslot_width_by _ _ _ _ hs.capacity, stInit_xslot_width,
      stInit_zslot_width, initWidthState, phaseSplitLogicalWidth, ht, ↓reduceIte]
    rfl
  have a := agrees_bookkeeping (P := P) (planCompileSignedAllocations (P := P) w src dst)
    (compileSignedAllocations_bookkeeping T.k src dst) φ
  have d := agrees_bookkeeping (P := P) (planCompileSignedDeallocations (P := P) w src dst)
    (compileSignedDeallocations_bookkeeping T.k src dst) φ
  rw [ha, hcost] at a
  rw [hd, hcost] at d
  exact ⟨a,d⟩

theorem agrees (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hw : Workspace P ctrl x z) :
    Agrees (canonicalPhaseSummary P ctrl.isSome x.width z.width) P φ (circuit P ctrl φ x z) := by
  suffices H : ∀ n (φ : Angle) (x z : ExtReg), phaseInputSize x z = n →
      Workspace P ctrl x z →
      Agrees (canonicalPhaseSummary P ctrl.isSome x.width z.width) P φ (circuit P ctrl φ x z) from
    H _ φ x z rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ x z hn hw
    have hl := agreesLeaf hw φ
    rw [canonicalPhaseSummary]
    change Agrees (match P.choose (phaseInputSize x z) with
      | none => leaf ctrl.isSome x.width z.width
      | some T =>
        let w := RecursivePhaseWorkspace.nextWidthBy P.widthRule T.ops x.width z.width
        if w < phaseInputSize x z then
          node P.negation T x.width z.width w (canonicalPhaseSummary P ctrl.isSome w w)
        else leaf ctrl.isSome x.width z.width) P φ _
    rcases ho : P.choose (phaseInputSize x z) with _ | T
    · cases ctrl with
      | none =>
        rw [circuit, Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) none ho, Policy.signedPlanOf]
        exact hl
      | some c =>
        rw [circuit, Policy.lowerCSignedPhaseProd_eq_of P c φ x z (phaseInputSize x z) none ho, Policy.cSignedPlanOf]
        exact hl
    · simp only [Policy.nextSignedWidthBy_eq_widthModel]
      by_cases hrec : nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · simp only [hrec, ↓reduceIte]
        let layout := Policy.canonicalStep P T x z
        let src := initSignedLayoutState layout
        let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
        let w := nextSignedWidthBy P.widthRule x z T.ops
        let child := canonicalPhaseSummary P ctrl.isSome w w
        have hs : Policy.StepSpec P T x z layout := Policy.canonicalStep_spec ho hrec (ordinary hw)
        have hx (i : Fin T.k) : (dst.xslot i).width = w :=
          targetSignedLayoutState_xslot_width_by _ layout _ i hs.capacity
        have hz (i : Fin T.k) : (dst.zslot i).width = w :=
          targetSignedLayoutState_zslot_width_by _ layout _ i hs.capacity
        have hc (i : Fin T.k) (θ : Angle) : Agrees child P θ (circuit P ctrl θ (dst.xslot i) (dst.zslot i)) := by
          have h := ih w (by rw [← hn]; exact hrec) θ _ _ (hs.childInputSize i) (childWorkspace hs hw i)
          rw [hx,hz] at h
          exact h
        obtain ⟨ha,hd⟩ := ends layout hs φ
        let coeff := cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts
        cases ctrl with
        | none =>
          let recu := fun (i : Fin T.k) (θ : Angle) => Policy.signedPlanOf P θ (dst.xslot i) (dst.zslot i) w _ rfl
          have cb (i : Fin T.k) (θ : Angle) : Agrees child P θ (lowerGateRec (recu i θ)) := by
            have h := hc i θ
            rw [circuit, Policy.lowerSignedPhaseProd_eq_of P θ _ _ w _ rfl] at h
            exact h
          have hb := agreesBody (hk := T.hk) φ coeff dst child recu hx hz cb (annotatePhaseTermsAux T.k 0 T.ops)
          rw [circuit, Policy.lowerSignedPhaseProd_eq_of P φ x z w (some T) ho,
            Policy.signedPlanOf]
          simp only [hrec, ↓reduceDIte, PhaseLoweringPlan.lowerGateRec_signedStep]
          exact ha.seq (hb.seq hd)
        | some c =>
          let recu := fun (i : Fin T.k) (θ : Angle) => Policy.cSignedPlanOf P c θ (dst.xslot i) (dst.zslot i) w _ rfl
          have cb (i : Fin T.k) (θ : Angle) : Agrees child P θ (lowerGateRec (recu i θ)) := by
            have h := hc i θ
            rw [circuit, Policy.lowerCSignedPhaseProd_eq_of P c θ _ _ w _ rfl] at h
            exact h
          have hb := agreesCBody (hk := T.hk) c φ coeff dst child recu hx hz cb (annotatePhaseTermsAux T.k 0 T.ops)
          rw [circuit, Policy.lowerCSignedPhaseProd_eq_of P c φ x z w (some T) ho,
            Policy.cSignedPlanOf]
          simp only [hrec, ↓reduceDIte, PhaseLoweringPlan.lowerGateRec_cSignedStep]
          unfold Policy.cStepPlan
          dsimp only
          rw [lowerGateRec_mpr_gate_of_eq (P := P) (hUV := by
            simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
              controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
              controlPhaseLeaves_compileSignedDeallocations])]
          exact ha.seq (hb.seq hd)
      · simp only [hrec, ↓reduceIte]
        cases ctrl with
        | none =>
          rw [circuit, Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) (some T) ho,
            Policy.signedPlanOf]
          simp only [hrec, ↓reduceDIte]
          exact hl
        | some c =>
          rw [circuit, Policy.lowerCSignedPhaseProd_eq_of P c φ x z (phaseInputSize x z) (some T) ho,
            Policy.cSignedPlanOf]
          simp only [hrec, ↓reduceDIte]
          exact hl

/-- Signed forward or adjoint literal frequencies with every collision merged. -/
def frequency (s : SignedPhaseSummary) (φ : Angle) (inv : Bool) : PhaseFrequency :=
  let f := s.frequency.push φ
  if inv then f.inverse else f

theorem resources_eq (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hw : Workspace P ctrl x z) :
    (canonicalPhaseSummary P ctrl.isSome x.width z.width).resources =
      LowGate.resources P.resourceModel (circuit P ctrl φ x z) := (agrees P ctrl φ x z hw).vector

theorem resources_adj_eq (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hw : Workspace P ctrl x z) :
    (canonicalPhaseSummary P ctrl.isSome x.width z.width).resources =
      LowGate.resources P.resourceModel (circuit P ctrl φ x z).adj := resources_eq P ctrl φ x z hw

theorem histogram_eq (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hw : Workspace P ctrl x z) (inv : Bool) :
    (frequency (canonicalPhaseSummary P ctrl.isSome x.width z.width) φ inv).histogram =
      phaseHistogram (circuit P ctrl φ x z) inv := by
  have h := (agrees P ctrl φ x z hw).phases
  cases inv with
  | false => exact h
  | true =>
    rw [show true = !false by rfl, phaseHistogram_flip]
    exact (PhaseFrequency.histogram_inverse _).trans (congrArg (Multiset.map Neg.neg) h)

theorem multiplicity_eq (P : ShorLoweringPolicy) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hw : Workspace P ctrl x z) (inv : Bool) (θ : Angle) :
    (frequency (canonicalPhaseSummary P ctrl.isSome x.width z.width) φ inv).multiplicity θ =
      (phaseHistogram (circuit P ctrl φ x z) inv).count θ := by
  rw [← PhaseFrequency.count_histogram, histogram_eq P ctrl φ x z hw inv]

end CanonicalPhase
end ArithmeticAQFT
