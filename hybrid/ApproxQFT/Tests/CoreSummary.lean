import ApproxQFT.Proofs.CoreSummary
import ApproxQFT.Submission.Fixtures
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.Decide

namespace ArithmeticAQFT.CoreSummaryChecks
open Shor ValidCoreChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The unit multiplier makes both controlled coefficients zero. The adjoint retains them. -/
private def unitCtx : ArithmeticContext := {ctx with c := 1}

example : (CoreSummary.products P unitCtx).load.frequency.multiplicity 0 = 105 ∧
    (CoreSummary.products P unitCtx).cleanup.adjoint.frequency.multiplicity 0 = 140 ∧
    (CoreSummary.overhead P unitCtx).frequency.multiplicity 0 = 245 := by decide +kernel

/-- Width-limited copy depends on the actual set bits, including ignored out-of-range bits. -/
example : CoreAtoms.copyCount ctx.data (11 : ℕ).bitIndices = 2 ∧
    CoreAtoms.copyCount ctx.data (9 : ℕ).bitIndices = 1 ∧
    LowGate.resources P.resourceModel (lowerCopyConstFromUnit 11 ctx.data ctx.ctrl) = {cnot := 2} ∧
    LowGate.resources P.resourceModel (lowerCopyConstFromUnit 9 ctx.data ctx.ctrl) = {cnot := 1} := by
  decide +kernel

/-- Compare the compact adjoint zero-angle output with the actual lowered controlled wrapper. -/
private def zeroCleanup : LowGate :=
  (Policy.lowerGate P (Gate.CPhaseProdUsing ctx.ctrl 0 (ctx.data.grow 1).active ctx.work.active
    ctx.hworkspace.step5Workspace) (by
      exact capacity.2.2.2.2.2.1)).adj

example : (CoreSummary.products P unitCtx).cleanup.adjoint.frequency.toList =
    (PhaseFrequency.ofGate zeroCleanup).toList := by decide +kernel

end ArithmeticAQFT.CoreSummaryChecks

#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.controlledProduct_models
#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.product_models
#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.hadamards_models
#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.copy_models
#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.step3_models
#assert_axioms _root_.ArithmeticAQFT.CoreAtoms.difference_models
#assert_axioms _root_.ArithmeticAQFT.FourierChoice.summary_models
#assert_axioms _root_.ArithmeticAQFT.CoreSummary.models
#assert_axioms _root_.ArithmeticAQFT.Submission.Registered.summary_models
#assert_axioms _root_.ArithmeticAQFT.Submission.Registered.baseline_models
