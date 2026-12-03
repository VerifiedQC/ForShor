import ForShor.ShorVerification.Implementation.PhaseProduct.Tree

/-!
# The controlled phase product through a tree

`Tree.lean` lowers `Gate.SignedPhaseProd` through a `ShorLoweringTree`. This
file does the same for `Gate.CSignedPhaseProd`: the same tree, the same
reserve recurrence and the same step layout, with the control threaded to
every checkpoint's child.

* `Tree.CWorkspaceOK` is `Tree.WorkspaceOK` plus the control qubit lying
  outside both operands, workspace included (as `Policy.CWorkspaceOK`).
* `Tree.cSignedPlanOf` is `Tree.signedPlanOf` with `Tree.cStepPlanL` as the
  step, `Policy.cSignedPlanOf` under a `bands` node and the controlled
  schoolbook grid at a `leaf`.
* `Tree.lowerCSignedPhaseProduct_correct` is the certificate, and
  `Tree.csubmission_correct` is it at a tree submission.
-/

namespace Shor

open Gate Operations

/-- A controlled signed phase product preserves recursive workspace cleanliness. -/
lemma eval_CSignedPhaseProd_preserves_recursiveWorkspaceClean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (ctrl : ℕ)
    (phi : Angle)
    (x z : ExtReg)
    {ψ : qs.State}
    (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ) := by
  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact CleanClosure.zero
  | ket b hcleanBasis =>
      rw [PhaseSemantics.eval_CSignedPhaseProd_ket]
      by_cases hc : RegEncoding.bit ctrl b
      · rw [ite_eq_left hc]
        exact CleanClosure.smul _ (CleanClosure.ket b hcleanBasis)
      · rw [ite_eq_right hc]
        exact CleanClosure.ket b hcleanBasis
  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact CleanClosure.add ihψ ihφ
  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact CleanClosure.smul a ihψ

namespace Tree

/-! =========================================================
    The workspace condition and the plan
========================================================= -/

/-- The controlled form of `Tree.WorkspaceOK`: the control qubit must also sit
outside both operands' complete owned regions. -/
structure CWorkspaceOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ) (x z : ExtReg) : Prop
    extends WorkspaceOK P t x z where
  /-- The control is outside both operands, workspace included. -/
  control_disjoint : ExtReg.CtrlDisjoint ctrl x z

/-- The `bands` tree asks exactly what the policy asks. -/
theorem cWorkspaceOK_bands_iff {P : ShorLoweringPolicy} {ctrl : ℕ} {x z : ExtReg} :
    CWorkspaceOK P .bands ctrl x z ↔ Policy.CWorkspaceOK P ctrl x z :=
  ⟨fun h => ⟨workspaceOK_bands_iff.mp h.toWorkspaceOK, h.control_disjoint⟩,
   fun h => ⟨workspaceOK_bands_iff.mpr h.toWorkspaceOK, h.control_disjoint⟩⟩

/-- The controlled plan of one `node`: `Tree.nodePlan` with the controlled
step and controlled children. The layout and the per-checkpoint child widths
are the same. -/
def cNodePlan (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (arity : ℕ)
    (need : Fin arity → ℕ → ℕ × ℕ)
    (rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.CSignedPhaseProd ctrl theta x' z')) :
    Option ToomCookTable → PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | none => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | some T =>
      if h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z then
        -- Evaluated once: the layout reads a slot's need many times.
        let slotNeed : ℕ × ℕ :=
          maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val)
        let layout : Gate.PhaseProductLayout x z T.k :=
          stepLayout P.widthRule T x z (fun _ => slotNeed)
        PhaseLoweringPlan.cSignedStep ctrl phi x z T layout
          (cStepPlanL P T ctrl phi x z layout
            (fun l i theta =>
              PhaseLoweringPlan.cSignedVia ctrl theta _ _
                (((targetSignedLayoutState (initSignedLayoutState layout)
                    (neededWidthsBy P.widthRule x z T.ops)).xslot i).narrow
                  (checkpointWidth P.widthRule T x.width z.width l.val))
                (((targetSignedLayoutState (initSignedLayoutState layout)
                    (neededWidthsBy P.widthRule x z T.ops)).zslot i).narrow
                  (checkpointWidth P.widthRule T x.width z.width l.val))
                (rec (Fin.cast h.1.symm l) theta _ _
                  (checkpointWidth P.widthRule T x.width z.width l.val))))
      else
        PhaseLoweringPlan.cSignedBase ctrl phi x z

/-- The lowering plan a tree describes for one controlled signed phase
product. -/
def cSignedPlanOf (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ShorLoweringTree → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ),
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | .bands, phi, x, z, n => Policy.cSignedPlanOf P ctrl phi x z n _ rfl
  | .node band arity children, phi, x, z, n =>
      cNodePlan P ctrl phi x z n arity (fun l w => reserveNeed P (children l) w w)
        (fun l theta x' z' n' => cSignedPlanOf P ctrl (children l) theta x' z' n') (P.tableAt band)

/-- Canonical plan for a controlled signed phase product under a tree. -/
def cSignedPlan (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  cSignedPlanOf P ctrl t phi x z (phaseInputSize x z)

/-- The lowered circuit for a controlled signed phase product under a tree. -/
def lowerCSignedPhaseProd (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) : LowGate :=
  lowerGateRec (cSignedPlan P t ctrl phi x z)

/-- The `bands` tree lowers to exactly the policy's controlled circuit. -/
theorem lowerCSignedPhaseProd_bands (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    lowerCSignedPhaseProd P .bands ctrl phi x z = Policy.lowerCSignedPhaseProd P ctrl phi x z := rfl

/-! =========================================================
    One node
========================================================= -/

/-- The control stays outside every register slot of a step. -/
theorem ctrlDisjoint_child {R : WidthRule} {T : ToomCookTable} {x z : ExtReg} {ctrl : ℕ}
    {layout : Gate.PhaseProductLayout x z T.k}
    (hlayout : layout.ControlDisjoint ctrl) (i : Fin T.k) :
    ExtReg.CtrlDisjoint ctrl
      ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).xslot i)
      ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).zslot i) :=
  have h := controlDisjoint_target layout ctrl (neededWidthsBy R x z T.ops) hlayout
  ⟨h.1 i, h.2 i⟩

/-- A controlled node's plan has sound steps when every child's plan has, on
any call it is handed. -/
theorem cNodePlan_stepsOK {P : ShorLoweringPolicy} (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.CSignedPhaseProd ctrl theta x' z')}
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' → ExtReg.CtrlDisjoint ctrl x' z' →
      (rec l theta x' z' n').StepsOK)
    (howned : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ∀ (o : Option ToomCookTable), (∀ T, o = some T → P.Offers T) →
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      (cNodePlan P ctrl phi x z n arity need rec o).StepsOK := by
  intro o hoffer hxres hzres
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
        refine ⟨⟨⟨hoffer T rfl, h.2, hspec.valid, hspec.capacity⟩, hctrlLayout⟩, ?_⟩
        apply cStepPlanL_stepsOK
        intro l i theta
        change (rec (Fin.cast h.1.symm l) theta _ _ _).StepsOK
        exact hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
          (ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child hctrlLayout i) _ _)
      · simp only [cNodePlan, dite_eq_right h]
        trivial

/-- A controlled node's plan is ready on a clean basis ket when every child's
plan is, on any call it is handed. -/
theorem cNodePlan_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    (hP : P.Admissible)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.CSignedPhaseProd ctrl theta x' z')}
    (hrec : ∀ l theta x' z' n' (b' : qs.Basis), ChildOK (need l) x' z' →
      ExtReg.CtrlDisjoint ctrl x' z' →
      RecursiveWorkspaceCleanBasis x' z' b' →
      PhaseLoweringOffersReady qs (rec l theta x' z' n') (qs.ket b'))
    (b : qs.Basis)
    (howned : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z)
    (hclean : RecursiveWorkspaceCleanBasis x z b) :
    ∀ (o : Option ToomCookTable), (∀ T, o = some T → P.Offers T) →
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      PhaseLoweringOffersReady qs (cNodePlan P ctrl phi x z n arity need rec o) (qs.ket b) := by
  intro o hoffer hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        obtain ⟨hInterp, hC, hRun⟩ := hP.of_offers (hoffer T rfl)
        have hcurrent :
            CleanWorkspaceState qs
              (initSignedLayoutState (stepLayout P.widthRule T x z
                (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))))
              (neededWidthsBy P.widthRule x z T.ops) (qs.ket b) :=
          cleanWorkspaceState_ket_of_recursiveWorkspaceCleanBasis_by (R := P.widthRule) qs T.ops x z _
            hspec.valid hspec.capacity b hclean
        have hctrlLayout :
            (stepLayout P.widthRule T x z
              (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))).ControlDisjoint
              ctrl :=
          Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hspec.valid hctrl
        simp only [cNodePlan, dite_eq_left h]
        refine ⟨⟨⟨hoffer T rfl, h.2, hspec.valid, hspec.capacity⟩, hctrlLayout⟩, hcurrent, ?_⟩
        apply
          cStepPlanL_ready_ket
            (qs := qs)
            (hP := hP)
            (T := T)
            (hC := hC)
            (ctrl := ctrl)
            (phi := phi)
            (x := x)
            (z := z)
            (hlayout := hspec.valid)
            (hcapacity := hspec.capacity)
            (b := b)
            (hclean := hclean)
        dsimp only
        intro l i theta b' hclean' hfx hfz
        obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec l.val i
        exact
          ⟨hrec _ theta _ _ _ b' (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
              (ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child hctrlLayout i) _ _)
              (recursiveWorkspaceCleanBasis_narrow hclean' _ _),
            CleanClosure.ket b'
              ⟨extToInt_narrow_of_fits _ _ b' hlx hfx, extToInt_narrow_of_fits _ _ b' hlz hfz⟩⟩
      · simp only [cNodePlan, dite_eq_right h]
        trivial

/-! =========================================================
    The whole tree
========================================================= -/

/-- A child handed `ChildOK` for its own reserve recurrence, with the control
outside it, has its controlled workspace. -/
theorem cWorkspaceOK_of_childOK {P : ShorLoweringPolicy} {t : ShorLoweringTree} {ctrl : ℕ}
    {x z : ExtReg}
    (h : ChildOK (fun w => reserveNeed P t w w) x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    CWorkspaceOK P t ctrl x z :=
  ⟨workspaceOK_of_childOK h, hctrl⟩

/-- The tree's controlled plan has sound steps whenever the workspace fits. -/
theorem cSignedPlanOf_stepsOK (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      CWorkspaceOK P t ctrl x z → (cSignedPlanOf P ctrl t phi x z n).StepsOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands =>
      intro phi x z n hws
      exact (Policy.cSignedPlanOf_valid P ctrl phi x z n (cWorkspaceOK_bands_iff.mp hws) _ rfl).stepsOK
  | node band arity children ih =>
      intro phi x z n hws
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [cSignedPlanOf]
      exact cNodePlan_stepsOK ctrl phi x z n
        (fun l theta x' z' n' hchild hctrl' =>
          ih l theta x' z' n' (cWorkspaceOK_of_childOK hchild hctrl'))
        hws.owned_disjoint hws.control_disjoint _
        (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz

/-- The tree's controlled plan is ready on a clean basis ket whenever the
workspace fits. -/
theorem cSignedPlanOf_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (ctrl : ℕ) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ) (b : qs.Basis),
      CWorkspaceOK P t ctrl x z → RecursiveWorkspaceCleanBasis x z b →
      PhaseLoweringOffersReady qs (cSignedPlanOf P ctrl t phi x z n) (qs.ket b) := by
  intro t
  induction t with
  | leaf => intro phi x z n b _ _; trivial
  | bands =>
      intro phi x z n b hws hclean
      exact PhaseLoweringReady.offers qs _ _
        (Policy.cSignedPlanOf_ready_ket qs P hP ctrl phi x z b (cWorkspaceOK_bands_iff.mp hws)
          hclean n _ rfl)
  | node band arity children ih =>
      intro phi x z n b hws hclean
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [cSignedPlanOf]
      exact cNodePlan_ready_ket qs hP ctrl phi x z n
        (fun l theta x' z' n' b' hchild hctrl' hclean' =>
          ih l theta x' z' n' b' (cWorkspaceOK_of_childOK hchild hctrl') hclean')
        b hws.owned_disjoint hws.control_disjoint hclean _
        (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz

/-- The tree's controlled plan is ready on any clean state. -/
theorem cSignedPlanOf_ready
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State)
    (hstatic : CWorkspaceOK P t ctrl x z)
    (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    PhaseLoweringOffersReady qs (cSignedPlanOf P ctrl t phi x z n) ψ := by
  induction hclean with
  | zero =>
      exact PhaseLoweringOffersReady.zero_of_stepsOK qs _ (cSignedPlanOf_stepsOK P ctrl t phi x z n hstatic)
  | ket b hcleanBasis => exact cSignedPlanOf_ready_ket qs P hP ctrl t phi x z n b hstatic hcleanBasis
  | add hψ hφ ihψ ihφ => exact PhaseLoweringOffersReady.add qs _ ihψ ihφ
  | smul a hψ ihψ => exact PhaseLoweringOffersReady.smul qs _ a ihψ

/-- The complete workspace precondition for a controlled signed phase product
lowered through a tree: enough reserve for the tree's recursion, the control
outside both operands, and every reserve qubit zero. -/
structure CWorkspaceStateOK (qs : QSemantics) [RegEncoding qs.Basis]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ) (x z : ExtReg) (ψ : qs.State) :
    Prop where
  /-- The reserves are large enough, and the control is outside both operands. -/
  static : CWorkspaceOK P t ctrl x z
  /-- Every reserve qubit is zero. -/
  clean : RecursiveWorkspaceCleanState qs x z ψ

/-- **Correctness of controlled tree lowering.** For an admissible policy and
any tree over its bands, the lowered circuit acts as the controlled signed
phase product on every state whose reserves are large enough and clean and
whose control lies outside both operands. No hypothesis on the tree; no bound
on the operand width. -/
theorem lowerCSignedPhaseProduct_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : CWorkspaceStateOK qs P t ctrl x z ψ) :
    LowerGateClass.evalL (qs := qs) (lowerCSignedPhaseProd P t ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  evalL_lowerGateRec_correct_offers (qs := qs) hP (cSignedPlan P t ctrl phi x z) ψ
    (cSignedPlanOf_ready qs P hP t ctrl phi x z _ ψ hws.static hws.clean)

/-- Controlled tree lowering leaves the reserves clean. -/
theorem lowerCSignedPhaseProduct_preserves_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : CWorkspaceStateOK qs P t ctrl x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs) (lowerCSignedPhaseProd P t ctrl phi x z) ψ) := by
  rw [lowerCSignedPhaseProduct_correct qs P hP t ctrl phi x z ψ hws]
  exact eval_CSignedPhaseProd_preserves_recursiveWorkspaceClean qs ctrl phi x z hws.clean

/-- **What a tree submission proves, controlled.** -/
theorem csubmission_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (s : ShorTreeSubmission) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : CWorkspaceStateOK qs s.policy s.tree ctrl x z ψ) :
    LowerGateClass.evalL (qs := qs) (lowerCSignedPhaseProd s.policy s.tree ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  lowerCSignedPhaseProduct_correct qs s.policy s.policy_admissible s.tree ctrl phi x z ψ hws

end Tree

end Shor
