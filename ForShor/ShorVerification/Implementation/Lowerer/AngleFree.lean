import ForShor.ShorVerification.Implementation.Lowerer.Forest
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Policy

/-!
# The shape of a lowered phase product does not depend on its angle

`LowGate.eraseAngles g` is `g` with every rotation angle set to `0`: two gates with the same erasure are
the same circuit node for node, up to rotation angles, so every angle-blind count of them agrees (the
gate census of the hybrid's scaled transform, its resource fields).

`AngleFree L` says the lowerer's circuits for a signed phase product and for a controlled one have an
erasure that does not depend on the angle `φ`. It is **not** a field of `Facts`: it is not a property of
the interface (a lowerer may build its plan from the angle), it holds for the two implementations in
this development and for forests of trees, and it is only read by the census consumers, so it is a
separate structure with its own instances:

* `ofPolicy_angleFree`: the band dispatcher `Policy.signedPlanOf` reads the widths only (the lookup,
  the shrink test, the allocation and deallocation plans), the annotated body passes `φ · coeff` to its
  children, and the naive leaf is a list of `CPhase`s / `CCPhase`s whose shape does not read the angle;
  strong induction on `phaseInputSize`;
* `ofTree_angleFree`: the same through `Tree.nodePlan` (structural induction on the tree; a `signedVia`
  node lowers to its child);
* `ofForest_angleFree`: a site's tree is chosen by the widths.

The builders with children indexed by checkpoint (`planCompileAnnotatedOpsToSignedGateAuxL`,
`Tree.stepPlanL` and their controlled twins) are the common step; the band dispatcher reaches them
through `Tree.stepPlan_eq_L`.
-/

namespace Shor

open Gate Operations

/-- `g` with every rotation angle set to `0`. -/
def LowGate.eraseAngles : LowGate → LowGate
  | .seq U V => .seq (eraseAngles U) (eraseAngles V)
  | .adj U => .adj (eraseAngles U)
  | .Phase q _ => .Phase q 0
  | g => g

namespace AngleFree

open LowGate

private theorem erase_seq {a a' b b' : LowGate} (ha : eraseAngles a = eraseAngles a')
    (hb : eraseAngles b = eraseAngles b') : eraseAngles (a ;; b) = eraseAngles (a' ;; b') := by
  change LowGate.seq _ _ = LowGate.seq _ _
  rw [ha, hb]

theorem eraseAngles_sequence (l : List LowGate) :
    eraseAngles (LowGate.sequence l) = LowGate.sequence (l.map eraseAngles) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change LowGate.seq _ (eraseAngles (LowGate.sequence l)) = _
    rw [ih]
    rfl

theorem eraseAngles_CPhase (a b : ℕ) (θ θ' : Angle) :
    eraseAngles (LowGate.CPhase a b θ) = eraseAngles (LowGate.CPhase a b θ') := by
  unfold LowGate.CPhase
  split_ifs <;> rfl

theorem eraseAngles_CCPhase (a b c : ℕ) (θ θ' : Angle) :
    eraseAngles (LowGate.CCPhase a b c θ) = eraseAngles (LowGate.CCPhase a b c θ') := by
  unfold LowGate.CCPhase
  split_ifs
  · exact eraseAngles_CPhase _ _ _ _
  · exact eraseAngles_CPhase _ _ _ _
  · exact eraseAngles_CPhase _ _ _ _
  · have := eraseAngles_CPhase a b (θ / 2) (θ' / 2)
    exact erase_seq this rfl

/-- The naive leaf's shape does not depend on the angle. -/
theorem eraseAngles_naiveSigned (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (LowGate.Naive_SignedPhaseProd φ x z) =
      eraseAngles (LowGate.Naive_SignedPhaseProd φ' x z) := by
  unfold LowGate.Naive_SignedPhaseProd LowGate.naiveSignedPhaseGates
  rw [eraseAngles_sequence, eraseAngles_sequence, List.map_flatMap, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro a _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  exact eraseAngles_CPhase _ _ _ _

/-- The controlled naive leaf's shape does not depend on the angle. -/
theorem eraseAngles_naiveCSigned (ctrl : ℕ) (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (LowGate.Naive_CSignedPhaseProd ctrl φ x z) =
      eraseAngles (LowGate.Naive_CSignedPhaseProd ctrl φ' x z) := by
  unfold LowGate.Naive_CSignedPhaseProd LowGate.naiveCSignedPhaseGates
  rw [eraseAngles_sequence, eraseAngles_sequence, List.map_flatMap, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro a _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  exact eraseAngles_CCPhase _ _ _ _ _

/-! ## The annotated body, children indexed by checkpoint -/

section Body

variable {P : ShorLoweringPolicy} {k : ℕ} {hk : 1 < k}

/-- The annotated body: children called with `φ · coeff` and arbitrary other angles. -/
theorem eraseAngles_annotatedBodyL (initSize : ℕ) (φ φ' : Angle) (c : Fin (q k) → ℚ)
    (st : LayoutState k)
    (rec rec' : ∀ (_l : Fin (q k)) (i : Fin k) (θ : Angle),
      PhaseLoweringPlan P initSize (Gate.SignedPhaseProd θ (st.xslot i) (st.zslot i)))
    (h : ∀ l i θ θ', eraseAngles (lowerGateRec (rec l i θ)) = eraseAngles (lowerGateRec (rec' l i θ'))) :
    ∀ ops : List (AnnotatedOp k),
      eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize φ c st rec ops)) =
        eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize φ' c st rec' ops))
  | [] => rfl
  | ⟨op, t⟩ :: rest => by
    have ih := eraseAngles_annotatedBodyL initSize φ φ' c st rec rec' h rest
    cases op with
    | shiftL i n => exact erase_seq rfl (erase_seq rfl ih)
    | shiftR i n => exact erase_seq rfl (erase_seq rfl ih)
    | negate i => exact erase_seq rfl (erase_seq rfl ih)
    | addScaled d s b n => exact erase_seq rfl (erase_seq rfl ih)
    | phaseProduct i =>
      cases t with
      | none => exact ih
      | some l => exact erase_seq (h l i _ _) ih

/-- The controlled annotated body. -/
theorem eraseAngles_cAnnotatedBodyL (initSize : ℕ) (ctrl : ℕ) (φ φ' : Angle) (c : Fin (q k) → ℚ)
    (st : LayoutState k)
    (rec rec' : ∀ (_l : Fin (q k)) (i : Fin k) (θ : Angle),
      PhaseLoweringPlan P initSize (Gate.CSignedPhaseProd ctrl θ (st.xslot i) (st.zslot i)))
    (h : ∀ l i θ θ', eraseAngles (lowerGateRec (rec l i θ)) = eraseAngles (lowerGateRec (rec' l i θ'))) :
    ∀ ops : List (AnnotatedOp k),
      eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl φ c st rec ops)) =
        eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl φ' c st rec' ops))
  | [] => rfl
  | ⟨op, t⟩ :: rest => by
    have ih := eraseAngles_cAnnotatedBodyL initSize ctrl φ φ' c st rec rec' h rest
    cases op with
    | shiftL i n => exact erase_seq rfl (erase_seq rfl ih)
    | shiftR i n => exact erase_seq rfl (erase_seq rfl ih)
    | negate i => exact erase_seq rfl (erase_seq rfl ih)
    | addScaled d s b n => exact erase_seq rfl (erase_seq rfl ih)
    | phaseProduct i =>
      cases t with
      | none => exact ih
      | some l => exact erase_seq (h l i _ _) ih

end Body

/-! ## One recursive level -/

section Level

variable {P : ShorLoweringPolicy} {x z : ExtReg} {T : ToomCookTable}

theorem eraseAngles_stepPlanL (φ φ' : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (rec rec' : let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (h : ∀ l i θ θ', eraseAngles (lowerGateRec (rec l i θ)) = eraseAngles (lowerGateRec (rec' l i θ'))) :
    eraseAngles (lowerGateRec (Tree.stepPlanL P T φ x z layout rec)) =
      eraseAngles (lowerGateRec (Tree.stepPlanL P T φ' x z layout rec')) :=
  erase_seq rfl (erase_seq (eraseAngles_annotatedBodyL _ φ φ' _ _ rec rec' h _) rfl)

theorem eraseAngles_cStepPlanL (ctrl : ℕ) (φ φ' : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (rec rec' : let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i)))
    (h : ∀ l i θ θ', eraseAngles (lowerGateRec (rec l i θ)) = eraseAngles (lowerGateRec (rec' l i θ'))) :
    eraseAngles (lowerGateRec (Tree.cStepPlanL P T ctrl φ x z layout rec)) =
      eraseAngles (lowerGateRec (Tree.cStepPlanL P T ctrl φ' x z layout rec')) := by
  rw [QubitCount.lowerGateRec_cStepPlanL, QubitCount.lowerGateRec_cStepPlanL]
  exact erase_seq rfl (erase_seq (eraseAngles_cAnnotatedBodyL _ ctrl φ φ' _ _ rec rec' h _) rfl)

/-- `Policy.cStepPlan` lowers to its allocation, controlled body and deallocation in sequence. -/
theorem lowerGateRec_cStepPlan (ctrl : ℕ) (φ : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (recurse : let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i))) :
    lowerGateRec (Policy.cStepPlan P T ctrl φ x z layout recurse) =
      lowerGateRec (Tree.cStepPlanL P T ctrl φ x z layout (fun _ => recurse)) := by
  rw [QubitCount.lowerGateRec_cStepPlanL]
  unfold Policy.cStepPlan
  dsimp only
  rw [lowerGateRec_mpr_gate_of_eq (P := P)
    (hUV := by
      simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
        controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
        controlPhaseLeaves_compileSignedDeallocations])]
  rw [planCompileAnnotatedOpsToCSignedGateAux_eq_L]
  rfl

end Level

/-! ## The band dispatcher -/

section Policy

variable (P : ShorLoweringPolicy)

/-- The dispatcher at one node, given the claim for every strictly smaller input size. -/
theorem eraseAngles_lowerSignedPhaseProd_step (x z : ExtReg)
    (ih : ∀ x' z' : ExtReg, phaseInputSize x' z' < phaseInputSize x z → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerSignedPhaseProd P θ x' z') =
        eraseAngles (Policy.lowerSignedPhaseProd P θ' x' z'))
    (φ φ' : Angle) :
    eraseAngles (Policy.lowerSignedPhaseProd P φ x z) =
      eraseAngles (Policy.lowerSignedPhaseProd P φ' x z) := by
  rcases ho : P.choose (phaseInputSize x z) with _ | T
  · rw [Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) none ho,
      Policy.lowerSignedPhaseProd_eq_of P φ' x z (phaseInputSize x z) none ho,
      Policy.signedPlanOf, Policy.signedPlanOf]
    exact eraseAngles_naiveSigned φ φ' x z
  · rw [Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) (some T) ho,
      Policy.lowerSignedPhaseProd_eq_of P φ' x z (phaseInputSize x z) (some T) ho,
      Policy.signedPlanOf, Policy.signedPlanOf]
    by_cases hrec : nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
    · simp only [hrec, ↓reduceDIte]
      show eraseAngles (lowerGateRec (Policy.stepPlan P T φ x z _ _)) =
        eraseAngles (lowerGateRec (Policy.stepPlan P T φ' x z _ _))
      rw [Tree.stepPlan_eq_L, Tree.stepPlan_eq_L]
      refine eraseAngles_stepPlanL φ φ' _ _ _ ?_
      intro l i θ θ'
      rw [← Policy.lowerSignedPhaseProd_eq_of, ← Policy.lowerSignedPhaseProd_eq_of]
      exact ih _ _ (lt_of_le_of_lt (phaseInputSize_target_le_by P.widthRule _ T.ops i) hrec) θ θ'
    · simp only [hrec, ↓reduceDIte]
      exact eraseAngles_naiveSigned φ φ' x z

/-- **Angle independence of the policy-lowered signed phase product.** -/
theorem eraseAngles_policy_lowerSignedPhaseProd (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (Policy.lowerSignedPhaseProd P φ x z) =
      eraseAngles (Policy.lowerSignedPhaseProd P φ' x z) := by
  suffices H : ∀ n (x z : ExtReg), phaseInputSize x z = n → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerSignedPhaseProd P θ x z) =
        eraseAngles (Policy.lowerSignedPhaseProd P θ' x z) from H _ x z rfl φ φ'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro x z hn
    exact eraseAngles_lowerSignedPhaseProd_step P x z
      (fun x' z' hlt => ihn _ (hn ▸ hlt) x' z' rfl)

/-- The controlled dispatcher at one node. -/
theorem eraseAngles_lowerCSignedPhaseProd_step (ctrl : ℕ) (x z : ExtReg)
    (ih : ∀ x' z' : ExtReg, phaseInputSize x' z' < phaseInputSize x z → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerCSignedPhaseProd P ctrl θ x' z') =
        eraseAngles (Policy.lowerCSignedPhaseProd P ctrl θ' x' z'))
    (φ φ' : Angle) :
    eraseAngles (Policy.lowerCSignedPhaseProd P ctrl φ x z) =
      eraseAngles (Policy.lowerCSignedPhaseProd P ctrl φ' x z) := by
  rcases ho : P.choose (phaseInputSize x z) with _ | T
  · rw [Policy.lowerCSignedPhaseProd_eq_of P ctrl φ x z (phaseInputSize x z) none ho,
      Policy.lowerCSignedPhaseProd_eq_of P ctrl φ' x z (phaseInputSize x z) none ho,
      Policy.cSignedPlanOf, Policy.cSignedPlanOf]
    exact eraseAngles_naiveCSigned ctrl φ φ' x z
  · rw [Policy.lowerCSignedPhaseProd_eq_of P ctrl φ x z (phaseInputSize x z) (some T) ho,
      Policy.lowerCSignedPhaseProd_eq_of P ctrl φ' x z (phaseInputSize x z) (some T) ho,
      Policy.cSignedPlanOf, Policy.cSignedPlanOf]
    by_cases hrec : nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
    · simp only [hrec, ↓reduceDIte]
      show eraseAngles (lowerGateRec (Policy.cStepPlan P T ctrl φ x z _ _)) =
        eraseAngles (lowerGateRec (Policy.cStepPlan P T ctrl φ' x z _ _))
      rw [lowerGateRec_cStepPlan, lowerGateRec_cStepPlan]
      refine eraseAngles_cStepPlanL ctrl φ φ' _ _ _ ?_
      intro l i θ θ'
      rw [← Policy.lowerCSignedPhaseProd_eq_of, ← Policy.lowerCSignedPhaseProd_eq_of]
      exact ih _ _ (lt_of_le_of_lt (phaseInputSize_target_le_by P.widthRule _ T.ops i) hrec) θ θ'
    · simp only [hrec, ↓reduceDIte]
      exact eraseAngles_naiveCSigned ctrl φ φ' x z

/-- **Angle independence of the policy-lowered controlled signed phase product.** -/
theorem eraseAngles_policy_lowerCSignedPhaseProd (ctrl : ℕ) (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (Policy.lowerCSignedPhaseProd P ctrl φ x z) =
      eraseAngles (Policy.lowerCSignedPhaseProd P ctrl φ' x z) := by
  suffices H : ∀ n (x z : ExtReg), phaseInputSize x z = n → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerCSignedPhaseProd P ctrl θ x z) =
        eraseAngles (Policy.lowerCSignedPhaseProd P ctrl θ' x z) from H _ x z rfl φ φ'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro x z hn
    exact eraseAngles_lowerCSignedPhaseProd_step P ctrl x z
      (fun x' z' hlt => ihn _ (hn ▸ hlt) x' z' rfl)

end Policy

/-! ## The trees -/

section TreePlans

variable (P : ShorLoweringPolicy)

/-- **Angle independence of a tree's signed phase product**, for every tree. -/
theorem eraseAngles_tree_signedPlanOf (t : ShorLoweringTree) :
    ∀ (φ φ' : Angle) (x z : ExtReg) (n : ℕ),
      eraseAngles (lowerGateRec (Tree.signedPlanOf P t φ x z n)) =
        eraseAngles (lowerGateRec (Tree.signedPlanOf P t φ' x z n)) := by
  induction t with
  | leaf =>
      intro φ φ' x z n
      exact eraseAngles_naiveSigned φ φ' x z
  | bands =>
      intro φ φ' x z n
      show eraseAngles (lowerGateRec (Policy.signedPlanOf P φ x z n _ rfl)) =
        eraseAngles (lowerGateRec (Policy.signedPlanOf P φ' x z n _ rfl))
      rw [← Policy.lowerSignedPhaseProd_eq_of P φ x z n _ rfl,
        ← Policy.lowerSignedPhaseProd_eq_of P φ' x z n _ rfl]
      exact eraseAngles_policy_lowerSignedPhaseProd P φ φ' x z
  | node band arity children ih =>
      intro φ φ' x z n
      simp only [Tree.signedPlanOf]
      rcases P.tableAt band with _ | T
      · exact eraseAngles_naiveSigned φ φ' x z
      · simp only [Tree.nodePlan]
        by_cases hh : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
        · simp only [hh, and_self, ↓reduceDIte]
          exact eraseAngles_stepPlanL φ φ' _ _ _ (fun l i θ θ' =>
            ih (Fin.cast hh.1.symm l) θ θ' _ _ _)
        · simp only [hh, ↓reduceDIte]
          exact eraseAngles_naiveSigned φ φ' x z

/-- **Angle independence of a tree's controlled signed phase product**, for every tree. -/
theorem eraseAngles_tree_cSignedPlanOf (ctrl : ℕ) (t : ShorLoweringTree) :
    ∀ (φ φ' : Angle) (x z : ExtReg) (n : ℕ),
      eraseAngles (lowerGateRec (Tree.cSignedPlanOf P ctrl t φ x z n)) =
        eraseAngles (lowerGateRec (Tree.cSignedPlanOf P ctrl t φ' x z n)) := by
  induction t with
  | leaf =>
      intro φ φ' x z n
      exact eraseAngles_naiveCSigned ctrl φ φ' x z
  | bands =>
      intro φ φ' x z n
      show eraseAngles (lowerGateRec (Policy.cSignedPlanOf P ctrl φ x z n _ rfl)) =
        eraseAngles (lowerGateRec (Policy.cSignedPlanOf P ctrl φ' x z n _ rfl))
      rw [← Policy.lowerCSignedPhaseProd_eq_of P ctrl φ x z n _ rfl,
        ← Policy.lowerCSignedPhaseProd_eq_of P ctrl φ' x z n _ rfl]
      exact eraseAngles_policy_lowerCSignedPhaseProd P ctrl φ φ' x z
  | node band arity children ih =>
      intro φ φ' x z n
      simp only [Tree.cSignedPlanOf]
      rcases P.tableAt band with _ | T
      · exact eraseAngles_naiveCSigned ctrl φ φ' x z
      · simp only [Tree.cNodePlan]
        by_cases hh : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
        · simp only [hh, and_self, ↓reduceDIte]
          exact eraseAngles_cStepPlanL ctrl φ φ' _ _ _ (fun l i θ θ' =>
            ih (Fin.cast hh.1.symm l) θ θ' _ _ _)
        · simp only [hh, ↓reduceDIte]
          exact eraseAngles_naiveCSigned ctrl φ φ' x z

theorem eraseAngles_tree_lowerSignedPhaseProd (t : ShorLoweringTree) (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (Tree.lowerSignedPhaseProd P t φ x z) =
      eraseAngles (Tree.lowerSignedPhaseProd P t φ' x z) :=
  eraseAngles_tree_signedPlanOf P t φ φ' x z _

theorem eraseAngles_tree_lowerCSignedPhaseProd (t : ShorLoweringTree) (ctrl : ℕ) (φ φ' : Angle)
    (x z : ExtReg) :
    eraseAngles (Tree.lowerCSignedPhaseProd P t ctrl φ x z) =
      eraseAngles (Tree.lowerCSignedPhaseProd P t ctrl φ' x z) :=
  eraseAngles_tree_cSignedPlanOf P ctrl t φ φ' x z _

end TreePlans

end AngleFree

namespace PhaseProductLowerer

/-- **The shape of the lowerer's circuits does not depend on the angle.** The erasure of the lowered
signed phase product, and of the controlled one, is the same for every angle (see the module
docstring for why this is not part of `Facts`). -/
structure AngleFree (L : PhaseProductLowerer) : Prop where
  signed : ∀ (φ φ' : Angle) (x z : ExtReg),
    LowGate.eraseAngles (L.lowerSignedPhaseProd φ x z) =
      LowGate.eraseAngles (L.lowerSignedPhaseProd φ' x z)
  csigned : ∀ (ctrl : ℕ) (φ φ' : Angle) (x z : ExtReg),
    LowGate.eraseAngles (L.lowerCSignedPhaseProd ctrl φ x z) =
      LowGate.eraseAngles (L.lowerCSignedPhaseProd ctrl φ' x z)

/-- The band policy's lowerer is angle free: upstream's dispatcher reads the widths only. -/
theorem ofPolicy_angleFree (P : ShorLoweringPolicy) : AngleFree (ofPolicy P) where
  signed φ φ' x z := AngleFree.eraseAngles_policy_lowerSignedPhaseProd P φ φ' x z
  csigned ctrl φ φ' x z := AngleFree.eraseAngles_policy_lowerCSignedPhaseProd P ctrl φ φ' x z

/-- **Every tree's lowerer is angle free.** -/
theorem ofTree_angleFree (P : ShorLoweringPolicy) (t : ShorLoweringTree) : AngleFree (ofTree P t) where
  signed φ φ' x z := AngleFree.eraseAngles_tree_lowerSignedPhaseProd P t φ φ' x z
  csigned ctrl φ φ' x z := AngleFree.eraseAngles_tree_lowerCSignedPhaseProd P t ctrl φ φ' x z

/-- **Every forest's lowerer is angle free**: a site's tree is chosen by its operands' widths. -/
theorem ofForest_angleFree (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    AngleFree (ofForest P f) where
  signed φ φ' x z := AngleFree.eraseAngles_tree_lowerSignedPhaseProd P (f x.width z.width) φ φ' x z
  csigned ctrl φ φ' x z :=
    AngleFree.eraseAngles_tree_lowerCSignedPhaseProd P (f x.width z.width) ctrl φ φ' x z

/-- The band policy's statement in upstream's form: `Policy.lowerSignedPhaseProd` is the lowerer's
circuit by `rfl`. -/
theorem ofPolicy_angleFree_lowerSignedPhaseProd (P : ShorLoweringPolicy) (φ φ' : Angle)
    (x z : ExtReg) :
    LowGate.eraseAngles (Policy.lowerSignedPhaseProd P φ x z) =
      LowGate.eraseAngles (Policy.lowerSignedPhaseProd P φ' x z) :=
  (ofPolicy_angleFree P).signed φ φ' x z

end PhaseProductLowerer

end Shor
