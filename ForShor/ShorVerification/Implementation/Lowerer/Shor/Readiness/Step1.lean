import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Step1
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives

/-!
# `Shor.Proofs.Readiness.Step1` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/Step1.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

theorem gateWorkspaceCleanState_CPhaseProdUsing_of_threeRegsClean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {L : PhaseProductLowerer}
    {r₁ r₂ r₃ : Reg}
    {x z : Reg}
    (ctrl : ℕ)
    (φ : Angle)
    (ws : Gate.PhaseProdWorkspace x z)
    (hxReserve :
      ws.xExt.reserve = r₂)
    (hzReserve :
      ws.zExt.reserve = r₃)
    (hworkspace :
      GateWorkspaceOK
        L
        (Gate.CPhaseProdUsing
          ctrl φ x z ws))
    (ψ : qs.State)
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    GateWorkspaceCleanState
      qs
      L
      (Gate.CPhaseProdUsing
        ctrl φ x z ws)
      hworkspace
      ψ := by
  have hrecursive :
      RecursiveWorkspaceCleanState
        qs
        (ws.xExt.grow 1)
        (ws.zExt.grow 1)
        ψ :=
    threeRegsCleanState_to_grownRecursiveWorkspaceCleanState
      ws
      hxReserve
      hzReserve
      hclean

  simpa [
    Gate.CPhaseProdUsing,
    GateWorkspaceCleanState,
    lowerGate,
    LowerGateClass.evalL_zeroExtend,
    ExtensionSemantics.eval_zeroExtend
  ] using hrecursive

/-- The policy spelling. -/
theorem threeRegsCleanState_to_QFTWorkspaceCleanState
    {qs : QSemantics} [RegEncoding qs.Basis] (L : PhaseProductLowerer) (r : ExtReg)
    {r₁ r₂ r₃ : Reg} (hreserve : r.reserve = r₃)
    {ψ : qs.State} (hclean : ThreeRegsCleanState qs r₁ r₂ r₃ ψ) :
    QFTWorkspaceCleanState qs (qftXWork L r) (qftZWork L r) ψ :=
  threeRegsCleanState_to_QFTWorkspaceCleanStateOf _ r hreserve hclean
end PhaseProductLowerer

end Shor
