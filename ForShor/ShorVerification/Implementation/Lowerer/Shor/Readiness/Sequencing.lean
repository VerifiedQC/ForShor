import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler

/-!
# `Shor.Proofs.Readiness.Sequencing` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/Sequencing.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

def LoweredCleanResult
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (P : qs.State → Prop)
    (G : Gate)
    (hworkspace :
      GateWorkspaceOK L G)
    (ψ : qs.State) :
    Prop :=
  GateWorkspaceCleanState
      qs
      L
      G
      hworkspace
      ψ
    ∧
  P
    (LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        G
        hworkspace)
      ψ)

theorem LoweredCleanResult.seq
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {L : PhaseProductLowerer}
    {Pmid Pout : qs.State → Prop}
    {U V : Gate}
    (hworkspace :
      GateWorkspaceOK L (U ;; V))
    (ψ : qs.State)
    (hU :
      LoweredCleanResult
        qs L Pmid
        U hworkspace.1 ψ)
    (hV :
      LoweredCleanResult
        qs L Pout
        V
        hworkspace.2
        (LowerGateClass.evalL
          (qs := qs)
          (lowerGate
            L
            U
            hworkspace.1)
          ψ)) :
    LoweredCleanResult
      qs L Pout
      (U ;; V)
      hworkspace
      ψ := by
  constructor
  · exact ⟨hU.1, hV.1⟩
  · change
      Pout
        (LowerGateClass.evalL
          (qs := qs)
          (LowGate.seq
            (lowerGate
              L
              U
              hworkspace.1)
            (lowerGate
              L
              V
              hworkspace.2))
          ψ)

    rw [LowerGateClass.evalL_seq]
    exact hV.2

end PhaseProductLowerer

end Shor
