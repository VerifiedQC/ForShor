import ForShor.ShorVerification.Implementation.PhaseProduct.Tree
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanSemantics
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanReadiness.RecursiveReadiness

/-!
# An abstract phase-product lowerer

Everything above the phase product (the QFT, the compiler `lowerGate`, the
order-finding circuit) uses a phase-product lowerer through a small surface:
how much reserve it needs, the plan it produces, and the fact that the plan is
ready on a state whose reserves are large enough and clean.

`PhaseProductLowerer` is that surface. The width-keyed policy
(`PhaseProductLowerer.ofPolicy`) and the per-call tree
(`PhaseProductLowerer.ofTree`) are two instances. The files next to this one
prove the consumers once, for an arbitrary `L : PhaseProductLowerer`.
-/


namespace Shor

open Gate Operations

/-! =========================================================
    Workspace predicates over a reserve function
========================================================= -/

/-- `Policy.WorkspaceOK` with the reserve recurrence abstracted. -/
structure WorkspaceOKOf (need : ℕ → ℕ → ℕ × ℕ) (x z : ExtReg) : Prop where
  /-- The complete owned regions of `x` and `z` do not overlap. -/
  owned_disjoint : ExtReg.OwnedDisjoint x z
  /-- `x.reserve` is large enough for the complete recursive compilation. -/
  x_reserve_sufficient : (need x.width z.width).1 ≤ x.capacity
  /-- `z.reserve` is large enough for the complete recursive compilation. -/
  z_reserve_sufficient : (need x.width z.width).2 ≤ z.capacity

/-- `Policy.CWorkspaceOK` with the reserve recurrence abstracted. -/
structure CWorkspaceOKOf (need : ℕ → ℕ → ℕ × ℕ) (ctrl : ℕ) (x z : ExtReg) : Prop
    extends WorkspaceOKOf need x z where
  /-- The control is outside both operands, workspace included. -/
  control_disjoint : ExtReg.CtrlDisjoint ctrl x z

theorem workspaceOKOf_policy_iff {P : ShorLoweringPolicy} {x z : ExtReg} :
    WorkspaceOKOf (Policy.reserveNeed P) x z ↔ Policy.WorkspaceOK P x z :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem cWorkspaceOKOf_policy_iff {P : ShorLoweringPolicy} {ctrl : ℕ} {x z : ExtReg} :
    CWorkspaceOKOf (Policy.reserveNeed P) ctrl x z ↔ Policy.CWorkspaceOK P ctrl x z :=
  ⟨fun h => ⟨workspaceOKOf_policy_iff.mp h.toWorkspaceOKOf, h.control_disjoint⟩,
   fun h => ⟨workspaceOKOf_policy_iff.mpr h.toWorkspaceOK, h.control_disjoint⟩⟩

theorem workspaceOKOf_tree_iff {P : ShorLoweringPolicy} {t : ShorLoweringTree} {x z : ExtReg} :
    WorkspaceOKOf (Tree.reserveNeed P t) x z ↔ Tree.WorkspaceOK P t x z :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem cWorkspaceOKOf_tree_iff {P : ShorLoweringPolicy} {t : ShorLoweringTree} {ctrl : ℕ}
    {x z : ExtReg} :
    CWorkspaceOKOf (Tree.reserveNeed P t) ctrl x z ↔ Tree.CWorkspaceOK P t ctrl x z :=
  ⟨fun h => ⟨workspaceOKOf_tree_iff.mp h.toWorkspaceOKOf, h.control_disjoint⟩,
   fun h => ⟨workspaceOKOf_tree_iff.mpr h.toWorkspaceOK, h.control_disjoint⟩⟩

/-! =========================================================
    The interface
========================================================= -/

/-- A way of lowering signed phase products: a reserve function, a plan for
the uncontrolled and the controlled gate, and readiness of each plan on every
state whose reserves are large enough and clean. `policy` indexes the plan
type; it supplies the width rule, the negation lowering and admissibility. -/
structure PhaseProductLowerer where
  /-- Indexes the plan type. -/
  policy : ShorLoweringPolicy
  /-- Reserve `(x side, z side)` for operands of the given widths. -/
  need : ℕ → ℕ → ℕ × ℕ
  /-- The plan for a signed phase product. -/
  plan : ∀ (phi : Angle) (x z : ExtReg),
    PhaseLoweringPlan policy (phaseInputSize x z) (Gate.SignedPhaseProd phi x z)
  /-- The plan for a controlled signed phase product. -/
  cplan : ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg),
    PhaseLoweringPlan policy (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z)
  /-- The plan is ready whenever the reserves are large enough and clean. -/
  ready : ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    policy.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf need x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (plan phi x z) ψ
  /-- The controlled plan is ready whenever the reserves are large enough and
  clean and the control is outside both operands. -/
  cready : ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    policy.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf need ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (cplan ctrl phi x z) ψ

namespace PhaseProductLowerer

/-- The width-keyed policy as a lowerer. -/
def ofPolicy (P : ShorLoweringPolicy) : PhaseProductLowerer where
  policy := P
  need := Policy.reserveNeed P
  plan := Policy.signedPlan P
  cplan := Policy.cSignedPlan P
  ready := fun qs _ _ _ hP phi x z ψ hws hclean =>
    PhaseLoweringReady.offers qs _ _
      (Policy.signedPlan_ready qs P hP phi x z ψ (workspaceOKOf_policy_iff.mp hws) hclean)
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean =>
    PhaseLoweringReady.offers qs _ _
      (Policy.cSignedPlan_ready qs P hP ctrl phi x z ψ (cWorkspaceOKOf_policy_iff.mp hws) hclean)

/-- A tree over a policy's bands as a lowerer. -/
def ofTree (P : ShorLoweringPolicy) (t : ShorLoweringTree) : PhaseProductLowerer where
  policy := P
  need := Tree.reserveNeed P t
  plan := Tree.signedPlan P t
  cplan := fun ctrl phi x z => Tree.cSignedPlan P t ctrl phi x z
  ready := fun qs _ _ _ hP phi x z ψ hws hclean =>
    Tree.signedPlanOf_ready qs P hP t phi x z _ ψ (workspaceOKOf_tree_iff.mp hws) hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean =>
    Tree.cSignedPlanOf_ready qs P hP t ctrl phi x z _ ψ (cWorkspaceOKOf_tree_iff.mp hws) hclean

@[simp] theorem ofPolicy_policy (P : ShorLoweringPolicy) : (ofPolicy P).policy = P := rfl
@[simp] theorem ofPolicy_need (P : ShorLoweringPolicy) :
    (ofPolicy P).need = Policy.reserveNeed P := rfl
@[simp] theorem ofTree_policy (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (ofTree P t).policy = P := rfl
@[simp] theorem ofTree_need (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (ofTree P t).need = Tree.reserveNeed P t := rfl

/-! =========================================================
    The lowered circuits and their correctness
========================================================= -/

/-- The workspace a signed phase product needs under `L`. -/
abbrev WorkspaceOK (L : PhaseProductLowerer) (x z : ExtReg) : Prop :=
  WorkspaceOKOf L.need x z

/-- The workspace a controlled signed phase product needs under `L`. -/
abbrev CWorkspaceOK (L : PhaseProductLowerer) (ctrl : ℕ) (x z : ExtReg) : Prop :=
  CWorkspaceOKOf L.need ctrl x z

/-- The lowered circuit for a signed phase product. -/
def lowerSignedPhaseProd (L : PhaseProductLowerer) (phi : Angle) (x z : ExtReg) : LowGate :=
  lowerGateRec (L.plan phi x z)

/-- The lowered circuit for a controlled signed phase product. -/
def lowerCSignedPhaseProd (L : PhaseProductLowerer) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    LowGate :=
  lowerGateRec (L.cplan ctrl phi x z)

theorem ofPolicy_lowerSignedPhaseProd (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) :
    (ofPolicy P).lowerSignedPhaseProd phi x z = Policy.lowerSignedPhaseProd P phi x z := rfl

theorem ofPolicy_lowerCSignedPhaseProd (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) :
    (ofPolicy P).lowerCSignedPhaseProd ctrl phi x z
      = Policy.lowerCSignedPhaseProd P ctrl phi x z := rfl

theorem ofTree_lowerSignedPhaseProd (P : ShorLoweringPolicy) (t : ShorLoweringTree) (phi : Angle)
    (x z : ExtReg) :
    (ofTree P t).lowerSignedPhaseProd phi x z = Tree.lowerSignedPhaseProd P t phi x z := rfl

theorem ofTree_lowerCSignedPhaseProd (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) :
    (ofTree P t).lowerCSignedPhaseProd ctrl phi x z
      = Tree.lowerCSignedPhaseProd P t ctrl phi x z := rfl

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The lowered signed phase product acts as the gate on every state whose
reserves are large enough and clean. -/
theorem lowerSignedPhaseProd_correct (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : L.WorkspaceOK x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    LowerGateClass.evalL (qs := qs) (L.lowerSignedPhaseProd phi x z) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  evalL_lowerGateRec_correct_offers (qs := qs) hP (L.plan phi x z) ψ (L.ready qs hP phi x z ψ hws hclean)

/-- The lowered controlled signed phase product acts as the gate on every
state whose reserves are large enough and clean. -/
theorem lowerCSignedPhaseProd_correct (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : L.CWorkspaceOK ctrl x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    LowerGateClass.evalL (qs := qs) (L.lowerCSignedPhaseProd ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  evalL_lowerGateRec_correct_offers (qs := qs) hP (L.cplan ctrl phi x z) ψ
    (L.cready qs hP ctrl phi x z ψ hws hclean)

/-- The lowered signed phase product leaves the reserves clean. -/
theorem lowerSignedPhaseProd_preserves_clean (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : L.WorkspaceOK x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs) (L.lowerSignedPhaseProd phi x z) ψ) := by
  rw [L.lowerSignedPhaseProd_correct qs hP phi x z ψ hws hclean]
  exact eval_SignedPhaseProd_preserves_recursiveWorkspaceClean qs phi x z hclean

/-- The lowered controlled signed phase product leaves the reserves clean. -/
theorem lowerCSignedPhaseProd_preserves_clean (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : L.CWorkspaceOK ctrl x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs) (L.lowerCSignedPhaseProd ctrl phi x z) ψ) := by
  rw [L.lowerCSignedPhaseProd_correct qs hP ctrl phi x z ψ hws hclean]
  exact eval_CSignedPhaseProd_preserves_recursiveWorkspaceClean qs ctrl phi x z hclean

/-- Readiness of the plan together with clean reserves after it: the form the
QFT consumes. -/
theorem plan_ready_and_clean (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : L.WorkspaceOK x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    PhaseLoweringOffersReady qs (L.plan phi x z) ψ
      ∧
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs) (lowerGateRec (L.plan phi x z)) ψ) :=
  ⟨L.ready qs hP phi x z ψ hws hclean,
    L.lowerSignedPhaseProd_preserves_clean qs hP phi x z ψ hws hclean⟩

end PhaseProductLowerer

end Shor
