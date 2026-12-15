import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintNamed
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled

/-!
# Readout: a tree's lowered phase products name only their operands' qubits

`lowerGateRec_lowFootprint` and `lowerGateRec_ownedFoot` (`LowFootprintNamed.lean`,
`LowFootprintReach.lean`) bound the footprint of a `Valid` plan by its gate's support. A tree's plans
are not `Valid`: they choose their tables per call and hand each child a narrowed register
(`signedVia`, `cSignedVia`), which `Valid` refuses. The same induction goes through on two weaker
facts:

* `StepsOK` (`Tree.lean`): every recursive step's layout is valid, the one fact about a step the
  footprint uses;
* `ViaOK` (here): every `signedVia` / `cSignedVia` hands its child operands whose support is inside its
  own. A tree narrows a slot to its low bits and keeps its whole reserve
  (`ExtReg.narrow_owned_subset`), so this holds for every tree plan.

Both hold for every tree plan whose workspace fits (`Tree.signedPlanOf_stepsOK`,
`Tree.signedPlanOf_viaOK` and the controlled twins), so the footprint bounds hold for every tree.
-/

namespace Shor

open Gate Operations

/-- Every `signedVia` / `cSignedVia` of the plan hands its child operands whose support is inside its
own operands' support. -/
def PhaseLoweringPlan.ViaOK
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : Prop := by
  induction plan with
  | id initSize => exact True
  | seq left right okLeft okRight => exact okLeft ∧ okRight
  | H initSize qbit => exact True
  | X initSize qbit => exact True
  | ShiftL initSize r n => exact True
  | ShiftR initSize r n => exact True
  | Negate initSize r => exact True
  | AddScaled initSize dst src negSrc shift => exact True
  | zeroExtend initSize r n => exact True
  | signExtend initSize r n => exact True
  | zeroDealloc initSize r n => exact True
  | signDealloc initSize r n => exact True
  | RadixReverse initSize r m => exact True
  | signedBase phi x z => exact True
  | signedStep phi x z T layout child okChild => exact okChild
  | cSignedBase ctrl phi x z => exact True
  | cSignedStep ctrl phi x z T layout child okChild => exact okChild
  | signedVia phi x z x' z' child okChild =>
      exact (∀ p ∈ (Gate.SignedPhaseProd phi x' z').qubitSupport,
        p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) ∧ okChild
  | cSignedVia ctrl phi x z x' z' child okChild =>
      exact (∀ p ∈ (Gate.CSignedPhaseProd ctrl phi x' z').qubitSupport,
        p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) ∧ okChild
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => exact True
  | Toffoli initSize c₁ c₂ t => exact True
  | signedBy phi x z G child okChild =>
      exact (∀ p ∈ G.qubitSupport, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) ∧ okChild
  | cSignedBy ctrl phi x z G child okChild =>
      exact (∀ p ∈ G.qubitSupport, p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) ∧ okChild

/-- A valid plan has no `signedVia`, so it is `ViaOK`. -/
theorem PhaseLoweringPlan.Valid.viaOK
    {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate}
    {plan : PhaseLoweringPlan P initSize U} (hv : plan.Valid) : plan.ViaOK := by
  induction plan with
  | id initSize => trivial
  | seq left right ihLeft ihRight => exact ⟨ihLeft hv.1, ihRight hv.2⟩
  | H initSize qbit => trivial
  | X initSize qbit => trivial
  | ShiftL initSize r n => trivial
  | ShiftR initSize r n => trivial
  | Negate initSize r => trivial
  | AddScaled initSize dst src negSrc shift => trivial
  | zeroExtend initSize r n => trivial
  | signExtend initSize r n => trivial
  | zeroDealloc initSize r n => trivial
  | signDealloc initSize r n => trivial
  | RadixReverse initSize r m => trivial
  | signedBase phi x z => trivial
  | signedStep phi x z T layout child ihChild => exact ihChild hv.2
  | cSignedBase ctrl phi x z => trivial
  | cSignedStep ctrl phi x z T layout child ihChild => exact ihChild hv.2
  | signedVia phi x z x' z' child ihChild => exact False.elim hv
  | cSignedVia ctrl phi x z x' z' child ihChild => exact False.elim hv
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => exact False.elim hv
  | Toffoli initSize c₁ c₂ t => exact False.elim hv
  | signedBy phi x z G child ihChild => exact False.elim hv
  | cSignedBy ctrl phi x z G child ihChild => exact False.elim hv

lemma PhaseLoweringPlan.ViaOK.cast_gate_mpr
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U V : Gate}
    (h : V = U)
    (plan : PhaseLoweringPlan P initSize U)
    (hv : plan.ViaOK) :
    (Eq.mpr (congrArg (PhaseLoweringPlan P initSize) h) plan).ViaOK := by
  subst V
  exact hv

/-- Narrowing both operands keeps the support of a signed phase product inside the original's. -/
theorem support_signedPhaseProd_narrow (phi : Angle) (x z : ExtReg) (c c' : ℕ) :
    ∀ p ∈ (Gate.SignedPhaseProd phi (x.narrow c) (z.narrow c')).qubitSupport,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport := by
  intro p hp
  simp only [Gate.qubitSupport, Set.mem_ofPred_eq] at hp ⊢
  rcases hp with h | h
  · exact Or.inl (ExtReg.narrow_owned_subset x c h)
  · exact Or.inr (ExtReg.narrow_owned_subset z c' h)

/-- The controlled twin. -/
theorem support_cSignedPhaseProd_narrow (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (c c' : ℕ) :
    ∀ p ∈ (Gate.CSignedPhaseProd ctrl phi (x.narrow c) (z.narrow c')).qubitSupport,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport := by
  intro p hp
  simp only [Gate.qubitSupport, Set.mem_ofPred_eq] at hp ⊢
  rcases hp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (ExtReg.narrow_owned_subset x c h))
  · exact Or.inr (Or.inr (ExtReg.narrow_owned_subset z c' h))

/-! ## The tree's plans are `ViaOK` -/

lemma planCompileAnnotatedOpsToSignedGateAuxL_viaOK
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
          (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).ViaOK) :
    ∀ annotatedOps : List (AnnotatedOp k),
      (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize phi phaseCoeff st recurse
        annotatedOps).ViaOK
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToSignedGateAuxL_viaOK (hk := hk) initSize phi phaseCoeff st recurse
        hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

lemma planCompileAnnotatedOpsToCSignedGateAuxL_viaOK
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
          (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).ViaOK) :
    ∀ annotatedOps : List (AnnotatedOp k),
      (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl phi phaseCoeff st recurse
        annotatedOps).ViaOK
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToCSignedGateAuxL_viaOK (hk := hk) initSize ctrl phi phaseCoeff st
        recurse hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

lemma Tree.stepPlanL_viaOK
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
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).ViaOK) :
    (Tree.stepPlanL P T phi x z layout recurse).ViaOK := by
  unfold Tree.stepPlanL
  dsimp only
  exact ⟨(planCompileSignedAllocations_valid _ _ _).viaOK,
    planCompileAnnotatedOpsToSignedGateAuxL_viaOK _ _ _ _ recurse hrecurse _,
    (planCompileSignedDeallocations_valid _ _ _).viaOK⟩

lemma Tree.cStepPlanL_viaOK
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
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).ViaOK) :
    (Tree.cStepPlanL P T ctrl phi x z layout recurse).ViaOK := by
  unfold Tree.cStepPlanL
  dsimp only
  exact
    PhaseLoweringPlan.ViaOK.cast_gate_mpr
      (by
        simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
          controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
          controlPhaseLeaves_compileSignedDeallocations])
      _
      ⟨(planCompileSignedAllocations_valid _ _ _).viaOK,
        planCompileAnnotatedOpsToCSignedGateAuxL_viaOK _ _ _ _ _ recurse hrecurse _,
        (planCompileSignedDeallocations_valid _ _ _).viaOK⟩

namespace Tree

open RecursivePhaseWorkspace

theorem nodePlan_viaOK {P : ShorLoweringPolicy} (phi : Angle) (x z : ExtReg) (n : ℕ) {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.SignedPhaseProd theta x' z')}
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' → (rec l theta x' z' n').ViaOK)
    (howned : ExtReg.OwnedDisjoint x z) :
    ∀ (o : Option ToomCookTable),
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      (nodePlan P phi x z n arity need rec o).ViaOK := by
  intro o hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        simp only [nodePlan, dite_eq_left h]
        apply stepPlanL_viaOK
        intro l i theta
        exact ⟨support_signedPhaseProd_narrow theta _ _ _ _,
          hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)⟩
      · simp only [nodePlan, dite_eq_right h]
        trivial

/-- Every tree plan whose workspace fits is `ViaOK`. -/
theorem signedPlanOf_viaOK (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      WorkspaceOK P t x z → (signedPlanOf P t phi x z n).ViaOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands =>
      intro phi x z n hws
      exact (Policy.signedPlanOf_valid P phi x z n (workspaceOK_bands_iff.mp hws) _ rfl).viaOK
  | node band arity children ih =>
      intro phi x z n hws
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [signedPlanOf]
      exact nodePlan_viaOK phi x z n
        (fun l theta x' z' n' hchild => ih l theta x' z' n' (workspaceOK_of_childOK hchild))
        hws.owned_disjoint _ hx hz

theorem cNodePlan_viaOK {P : ShorLoweringPolicy} (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.CSignedPhaseProd ctrl theta x' z')}
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' → ExtReg.CtrlDisjoint ctrl x' z' →
      (rec l theta x' z' n').ViaOK)
    (howned : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ∀ (o : Option ToomCookTable),
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      (cNodePlan P ctrl phi x z n arity need rec o).ViaOK := by
  intro o hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        have hctrlLayout :
            (stepLayout P.widthRule T x z
              (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))).ControlDisjoint
              ctrl :=
          Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hspec.valid hctrl
        simp only [cNodePlan, dite_eq_left h]
        apply cStepPlanL_viaOK
        intro l i theta
        exact ⟨support_cSignedPhaseProd_narrow ctrl theta _ _ _ _,
          hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
            (ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child hctrlLayout i) _ _)⟩
      · simp only [cNodePlan, dite_eq_right h]
        trivial

/-- Every controlled tree plan whose workspace fits is `ViaOK`. -/
theorem cSignedPlanOf_viaOK (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      CWorkspaceOK P t ctrl x z → (cSignedPlanOf P ctrl t phi x z n).ViaOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands =>
      intro phi x z n hws
      exact (Policy.cSignedPlanOf_valid P ctrl phi x z n (cWorkspaceOK_bands_iff.mp hws) _ rfl).viaOK
  | node band arity children ih =>
      intro phi x z n hws
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [cSignedPlanOf]
      exact cNodePlan_viaOK ctrl phi x z n
        (fun l theta x' z' n' hchild hctrl' =>
          ih l theta x' z' n' (cWorkspaceOK_of_childOK hchild hctrl'))
        hws.owned_disjoint hws.control_disjoint _ hx hz

end Tree

namespace Readout

/-! ## The footprint bounds on `StepsOK` and `ViaOK` plans -/

/-- `lowerGateRec_lowFootprint` for a plan whose steps are sound and whose narrowings keep their
operands inside the parent's: every qubit in the footprint of `lowerGateRec plan` is in
`U.qubitSupport`. -/
theorem lowerGateRec_lowFootprint_of {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (hs : plan.StepsOK) (hvia : plan.ViaOK) :
    ∀ p ∈ (lowerGateRec plan).lowFootprint, p ∈ U.qubitSupport := by
  have hact : ∀ (e : ExtReg) (p : ℕ), p ∈ e.active.qubits → p ∈ e.ownedQubits :=
    fun e p h => List.mem_append_left _ h
  induction plan with
  | id => intro p hp; simp [lowerGateRec, LowGate.lowFootprint] at hp
  | seq left right ihL ihR =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (ihL hs.1 hvia.1 p hp)
    · exact Or.inr (ihR hs.2 hvia.2 p hp)
  | H _ b => intro p hp; simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp
  | X _ b => intro p hp; simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp
  | ShiftL _ r m | ShiftR _ r m | Negate _ r =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, extRegActiveQubits, List.mem_toFinset] at hp
    exact hact r p hp
  | AddScaled _ d s b m =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, extRegActiveQubits, Finset.mem_union,
      List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact Or.inl (hact d p hp)
    · exact Or.inr (hact s p hp)
  | zeroExtend _ r m | signExtend _ r m | signDealloc _ r m =>
    intro p hp; exact mem_owned_of_grow' hp
  | zeroDealloc _ r m => intro p hp; simp [lowerGateRec, LowGate.lowFootprint] at hp
  | RadixReverse _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, List.mem_toFinset] at hp
    exact hp
  | signedBase phi x z =>
    intro p hp
    rcases foot_naiveSigned phi x z p hp with h | h
    · exact Or.inl (hact x p h)
    · exact Or.inr (hact z p h)
  | signedStep phi x z T layout child ih =>
    intro p hp
    exact support_compiledSignedPhaseGateBy hs.1.2.2.1 (ih hs.2 hvia p hp)
  | cSignedBase c phi x z =>
    intro p hp
    rcases foot_naiveCSigned c phi x z p hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hact x p h))
    · exact Or.inr (Or.inr (hact z p h))
  | cSignedStep c phi x z T layout child ih =>
    intro p hp
    rcases support_controlPhaseLeaves c
        (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) p
        (ih hs.2 hvia p hp) with h | h
    · exact Or.inl h
    · exact Or.inr (support_compiledSignedPhaseGateBy hs.1.1.2.2.1 h)
  | signedVia phi x z x' z' child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  | cSignedVia c phi x z x' z' child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT _ c t => intro p hp; simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp
  | Toffoli _ c₁ c₂ t =>
    intro p hp; simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp
  | signedBy phi x z G child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  | cSignedBy c phi x z G child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)

/-- `lowerGateRec_ownedFoot` on `StepsOK` and `ViaOK` plans. -/
theorem lowerGateRec_ownedFoot_of {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (hs : plan.StepsOK) (hvia : plan.ViaOK) :
    ∀ p ∈ (lowerGateRec plan).ownedFoot, p ∈ U.qubitSupport := by
  have hact : ∀ (e : ExtReg) (p : ℕ), p ∈ e.active.qubits → p ∈ e.ownedQubits :=
    fun e p h => List.mem_append_left _ h
  induction plan with
  | id => intro p hp; simp [lowerGateRec, LowGate.ownedFoot] at hp
  | seq left right ihL ihR =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (ihL hs.1 hvia.1 p hp)
    · exact Or.inr (ihR hs.2 hvia.2 p hp)
  | H _ b => intro p hp; simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp
  | X _ b => intro p hp; simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp
  | ShiftL _ r m | ShiftR _ r m | Negate _ r =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, extRegActiveQubits, List.mem_toFinset] at hp
    exact hact r p hp
  | AddScaled _ d s b m =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, extRegActiveQubits, Finset.mem_union,
      List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact Or.inl (hact d p hp)
    · exact Or.inr (hact s p hp)
  | zeroExtend _ r m | signExtend _ r m | zeroDealloc _ r m | signDealloc _ r m =>
    intro p hp; exact mem_owned_of_grow' hp
  | RadixReverse _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, List.mem_toFinset] at hp
    exact hp
  | signedBase phi x z =>
    intro p hp
    rcases foot_naiveSignedO phi x z p hp with h | h
    · exact Or.inl (hact x p h)
    · exact Or.inr (hact z p h)
  | signedStep phi x z T layout child ih =>
    intro p hp
    exact support_compiledSignedPhaseGateBy hs.1.2.2.1 (ih hs.2 hvia p hp)
  | cSignedBase c phi x z =>
    intro p hp
    rcases foot_naiveCSignedO c phi x z p hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hact x p h))
    · exact Or.inr (Or.inr (hact z p h))
  | cSignedStep c phi x z T layout child ih =>
    intro p hp
    rcases support_controlPhaseLeaves c
        (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) p
        (ih hs.2 hvia p hp) with h | h
    · exact Or.inl h
    · exact Or.inr (support_compiledSignedPhaseGateBy hs.1.1.2.2.1 h)
  | signedVia phi x z x' z' child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  | cSignedVia c phi x z x' z' child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT _ c t => intro p hp; simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp
  | Toffoli _ c₁ c₂ t =>
    intro p hp; simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp
  | signedBy phi x z G child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)
  | cSignedBy c phi x z G child ih =>
    intro p hp
    exact hvia.1 p (ih hs hvia.2 p hp)

end Readout

end Shor

#print axioms Shor.Tree.signedPlanOf_viaOK
#print axioms Shor.Tree.cSignedPlanOf_viaOK
#print axioms Shor.Readout.lowerGateRec_lowFootprint_of
#print axioms Shor.Readout.lowerGateRec_ownedFoot_of
