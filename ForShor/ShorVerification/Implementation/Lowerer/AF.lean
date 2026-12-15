import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.AF.Tree

/-!
# The ancilla-free lowerers: statements (D13, D14)

The ancilla-free ("shaved") lowerers as instances of `PhaseProductLowerer`, with **need `(0, 0)`**:
no reserve on either operand. Their readiness obligations are stated here as `Prop` definitions,
verbatim the types of the `ready` / `cready` fields at that need and these plans, and the lowerers
take their proofs as arguments:

| statement | the plan it is about |
|---|---|
| `AF.PlanReadyStmt P`, `AF.CPlanReadyStmt P` | `AF.signedPlan P`, `AF.cSignedPlan P` (policy) |
| `AF.TreePlanReadyStmt P t`, `AF.TreeCPlanReadyStmt P t` | `AF.treeSignedPlan P t`, … (tree) |
| `AF.ForestPlanReadyStmt P f`, `AF.ForestCPlanReadyStmt P f` | the tree `f x.width z.width` per site |

`PhaseProductLowerer.ofPolicyShavedOf P hr hc` is the lowerer given the two proofs. The closed
names `ofPolicyShaved` / `ofTreeShaved` / `ofForestShaved` (BUILD_SCOPE §3.4) are added when the
readiness theorems are proved (package P-AF3/P-AF4); nothing here assumes them.

Readiness at every state needs only that the operands are disjoint (and the control outside both):
the shaved circuit is exact on every basis state, borrowed bits included.

The non-vacuity statement `AF.ShavesAt P w` says the root of the plan at two `w`-bit operands is a
shaved node rather than the naive leaf (`lem:shaves2048` at `w = 2048`).
-/

namespace Shor

open Gate Operations

namespace AF

/-- The reserve need of every ancilla-free lowerer. -/
def zeroNeed : ℕ → ℕ → ℕ × ℕ := fun _ _ => (0, 0)

/-- **Statement.** The ancilla-free policy plan is ready (per call) on every state whose operands
are disjoint. The type of `PhaseProductLowerer.ready` at `need := zeroNeed`,
`plan := AF.signedPlan P`. -/
def PlanReadyStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf zeroNeed x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (signedPlan P phi x z) ψ

/-- **Statement.** The controlled twin (the type of `PhaseProductLowerer.cready`). -/
def CPlanReadyStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf zeroNeed ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (cSignedPlan P ctrl phi x z) ψ

/-- **Statement.** The all-shave plan of the tree `t` is ready on every disjoint state. -/
def TreePlanReadyStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf zeroNeed x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (treeSignedPlan P t phi x z) ψ

/-- **Statement.** The controlled twin for trees. -/
def TreeCPlanReadyStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf zeroNeed ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (treeCSignedPlan P t ctrl phi x z) ψ

/-- **Statement.** Every site's tree of the forest `f` is ready. -/
def ForestPlanReadyStmt (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf zeroNeed x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (treeSignedPlan P (f x.width z.width) phi x z) ψ

/-- **Statement.** The controlled twin for forests. -/
def ForestCPlanReadyStmt (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf zeroNeed ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (treeCSignedPlan P (f x.width z.width) ctrl phi x z) ψ

/-- **Statement (non-vacuity).** At two `w`-bit operands the ancilla-free plan's root is a shaved
node. -/
def ShavesAt (P : ShorLoweringPolicy) (w : ℕ) : Prop := shavedAt P w w = true

end AF

namespace PhaseProductLowerer

/-- The ancilla-free policy lowerer, given its two readiness proofs. -/
def ofPolicyShavedOf (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) : PhaseProductLowerer where
  policy := P
  need := AF.zeroNeed
  plan := AF.signedPlan P
  cplan := AF.cSignedPlan P
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

/-- The all-shave tree lowerer, given its two readiness proofs. -/
def ofTreeShavedOf (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hr : AF.TreePlanReadyStmt P t)
    (hc : AF.TreeCPlanReadyStmt P t) : PhaseProductLowerer where
  policy := P
  need := AF.zeroNeed
  plan := AF.treeSignedPlan P t
  cplan := AF.treeCSignedPlan P t
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

/-- The all-shave forest lowerer (a tree per site, keyed on the operand widths), given its two
readiness proofs. -/
def ofForestShavedOf (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) : PhaseProductLowerer where
  policy := P
  need := AF.zeroNeed
  plan := fun phi x z => AF.treeSignedPlan P (f x.width z.width) phi x z
  cplan := fun ctrl phi x z => AF.treeCSignedPlan P (f x.width z.width) ctrl phi x z
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

end PhaseProductLowerer

end Shor
