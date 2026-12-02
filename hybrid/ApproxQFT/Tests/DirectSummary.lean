import ApproxQFT.Proofs.DirectSummary
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.Decide

namespace ArithmeticAQFT.DirectSummaryChecks

open Shor

private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }
private def shuffled : Reg := ⟨[13, 2, 7, 4, 11], by decide⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Compare all sorted signed bins against an independent fold over the actual LowGate,
then check forward and inverse counts at the specified key and the full price vector. -/
private def agrees (s : SignedPhaseSummary) (g : LowGate) (v : GateResources)
    (θ : Angle) (forward inverse : ℕ) : Bool :=
  decide (s.resources = v ∧ LowGate.resources P.resourceModel g = v ∧
    s.frequency.toList = (PhaseFrequency.ofGate g).toList ∧
    s.adjoint.frequency.toList = (PhaseFrequency.ofGate g.adj).toList ∧
    (phaseHistogram g).count θ = forward ∧ (phaseHistogram g.adj).count θ = inverse)

example : agrees (directExactSummary 5) (lowerPlan (directPlan shuffled))
    { h := 5, cnot := 23, rz := 30 } (1/16) 4 2 := by decide +kernel

example : agrees (classicQFTSummary 3 5) (lowerPlan (truncPlan shuffled 3))
    { h := 5, cnot := 17, rz := 21 } (1/8) 6 3 := by decide +kernel

example : agrees (directCTSummary 2 5) (lowerPlan (leadingPlan shuffled 2))
    { h := 5, cnot := 19, rz := 24 } (1/16) 2 1 := by decide +kernel

example : agrees (directCTSummary 0 5) (lowerPlan (leadingPlan shuffled 0))
    { h := 5, cnot := 3 } (1/4) 0 0 ∧
    agrees (classicQFTSummary 1 5) (lowerPlan (truncPlan shuffled 1))
    { h := 5, cnot := 3 } (1/4) 0 0 := by decide +kernel

example : agrees (directCTSummary 9 5) (lowerPlan (directPlan shuffled))
    { h := 5, cnot := 23, rz := 30 } (1/32) 2 1 ∧
    agrees (classicQFTSummary 9 5) (lowerPlan (directPlan shuffled))
    { h := 5, cnot := 23, rz := 30 } (1/32) 2 1 := by decide +kernel

example : agrees (directExactSummary 0) (lowerPlan (directPlan Reg.empty)) {} 0 0 0 ∧
    agrees (directCTSummary 0 1) (lowerPlan (leadingPlan (Reg.singleton 7) 0))
    { h := 1 } 0 0 0 ∧
    agrees (classicQFTSummary 0 1) (lowerPlan (truncPlan (Reg.singleton 11) 0))
    { h := 1 } 0 0 0 := by decide +kernel

/-- Synthetic transform widths, independent of any ForShor workload or configuration. -/
example : (classicQFTSummary 21 2048).resources = { h := 2048, cnot := 96860, rz := 122250 } ∧
    (classicQFTSummary 21 2048).frequency.support.length = 40 ∧
    (classicQFTSummary 21 2048).frequency.multiplicity (1/4) = 4094 := by decide +kernel

example : (directCTSummary 17 2048).resources = { h := 2048, cnot := 115262, rz := 149853 } ∧
    (directCTSummary 17 2048).frequency.support.length = 66 ∧
    (directCTSummary 17 2048).frequency.multiplicity (1/4) = 4094 := by decide +kernel

end ArithmeticAQFT.DirectSummaryChecks

#assert_axioms _root_.ArithmeticAQFT.directPlan_resources
#assert_axioms _root_.ArithmeticAQFT.classicQFT_models
#assert_axioms _root_.ArithmeticAQFT.directExact_models
#assert_axioms _root_.ArithmeticAQFT.directCT_models
#assert_axioms _root_.ArithmeticAQFT.classicQFT_full_models
#assert_axioms _root_.ArithmeticAQFT.directCT_full_models
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.Models.adjoint
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.Models.multiplicity
