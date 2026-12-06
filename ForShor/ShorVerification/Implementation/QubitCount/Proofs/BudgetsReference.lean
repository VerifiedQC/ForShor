import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Budgets
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# Qubit count: the reference circuit's budget formula

`Rec.ReferencePeakFormula`, the claim of `Budgets.lean` about the reference circuit
(`Reference.referenceShorCircuit`). It names the circuit, which is defined from the reference
layout's readiness proofs and so sits behind the whole Shor correctness chain, so it lives here and
not in `Budgets.lean`, which the tree budgets (`TreeQubitsFast`) import and which would otherwise
pull that chain in. Moved from `Budgets.lean`; the name is unchanged.
-/

namespace Shor
namespace QubitCount
namespace Rec

/-- `Policy.ReferencePeakFormula` with the budgets of this file. -/
def ReferencePeakFormula (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
  ∀ (inst : ShorOrderFindingInstance) (m : ℕ),
    let layout := Reference.allocateReferenceLayout P inst m
    let xW := Reference.referenceXWidth inst
    let dW := Reference.referenceDataWidth inst
    let wW := Reference.referenceWorkWidth inst m
    let sW := Reference.referenceScratchWidth inst m
    (Reference.referenceShorCircuit P inst m).peakQubitsFor P.negation
        (orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag)
      = xW + (dW + 1) + wW + sW + 1 + orderFindingPeak P xW dW wW sW

end Rec
end QubitCount
end Shor
