import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.AF.NodeOptions

/-!
# The ancilla-free policy lowerer under node options (U-4, CNOT mode)

`AF.signedPlanOfWith cfg` / `AF.cSignedPlanOfWith cfg` are the dispatchers of `AF/Plan.lean` with
every shaved node's body taken under the configuration `cfg` (`AF/NodeOptions.lean`): the same
`o`-indexed shape, the same `shaveable` test, the same children. Their readiness obligations are
stated as `Prop` definitions (the `ready`/`cready` field types at need `(0, 0)`), and
`PhaseProductLowerer.ofPolicyShavedOfWith cfg P hr hc` is the lowerer given their proofs. The
default lowerer `ofPolicyShavedOf` is unchanged.
-/

namespace Shor

open Gate Operations

namespace AF

/-- The ancilla-free dispatcher under node options. -/
def signedPlanOfWith (cfg : NodeCfg) (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | none, _ => PhaseLoweringPlan.signedBase phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.signedBy phi x z (bodyWith cfg T phi x z)
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _hlt => signedPlanOfWith cfg P θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (bodyOpsWith cfg T phi x z))
      else PhaseLoweringPlan.signedBase phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The controlled ancilla-free dispatcher under node options. -/
def cSignedPlanOfWith (cfg : NodeCfg) (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | none, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.cSignedBy ctrl phi x z (cBodyWith cfg T ctrl phi x z)
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (fun _l c θ X Z _hlt =>
              cSignedPlanOfWith cfg P c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (cBodyOpsWith cfg T ctrl phi x z))
      else PhaseLoweringPlan.cSignedBase ctrl phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The ancilla-free plan under node options. -/
def signedPlanWith (cfg : NodeCfg) (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  signedPlanOfWith cfg P phi x z (phaseInputSize x z) _ rfl

/-- The controlled ancilla-free plan under node options. -/
def cSignedPlanWith (cfg : NodeCfg) (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) : PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  cSignedPlanOfWith cfg P ctrl phi x z (phaseInputSize x z) _ rfl

/-- **Statement.** `AF.PlanReadyStmt` for the plan under node options. -/
def PlanReadyStmtWith (cfg : NodeCfg) (P : ShorLoweringPolicy) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf zeroNeed x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (signedPlanWith cfg P phi x z) ψ

/-- **Statement.** `AF.CPlanReadyStmt` for the controlled plan under node options. -/
def CPlanReadyStmtWith (cfg : NodeCfg) (P : ShorLoweringPolicy) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf zeroNeed ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (cSignedPlanWith cfg P ctrl phi x z) ψ

end AF

namespace PhaseProductLowerer

/-- The ancilla-free policy lowerer under node options, given its two readiness proofs. -/
def ofPolicyShavedOfWith (cfg : AF.NodeCfg) (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmtWith cfg P)
    (hc : AF.CPlanReadyStmtWith cfg P) : PhaseProductLowerer where
  policy := P
  need := AF.zeroNeed
  plan := AF.signedPlanWith cfg P
  cplan := AF.cSignedPlanWith cfg P
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

end PhaseProductLowerer

end Shor
