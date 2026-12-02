import ApproxQFT.Comparison.Diagnostic
import ForShor.ShorVerification.Submission.Audit

namespace ArithmeticAQFT.Comparison.Tests
open Shor Diagnostic

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def achieved (k : Candidate) : ℚ :=
  coreQFTBudget (frame.template k).policy frame.base.template.ctx

theorem diagnosticBounds :
    [allExact, classic, direct, arithmetic, mixed].map achieved =
      [0, 187/896, 341/896, 341/896, 517/896] := by decide +kernel

theorem diagnosticValidation :
    candidates.map (fun k => validate (frame.template k)) =
      [none, none, none, none, none, some (.zeroParameter .step2Enter), some (.qftBudget 16 (517/896))] := by
  decide +kernel

/-- The exact candidate selects the original policy's exact comparator at all roles. -/
theorem exactPolicy :
    (frame.template allExact).policy = ArithmeticPolicy.baseline frame.base.template.policy.compiler := by
  have choices : allExact.choice = (fun _ => FourierChoice.exact) := by
    funext r
    cases r <;> rfl
  exact congrArg (ArithmeticPolicy.mk frame.base.template.policy.compiler) choices

/-- Keep the selected scratch active wires and give the view an empty reserve.
This isolated register exercises the same site validator used for a complete core. -/
private def shortScratch := ExtReg.ofReg (siteRegister frame.base.template.ctx .step4ComputeEnter).active

theorem shortScratchRejected : checkSite frame.base.template.policy.compiler .step4ComputeEnter
    shortScratch (.arithmeticCT 5) = some (.shortReserve .step4ComputeEnter 2 0) := by decide +kernel

theorem shortScratchDoesNotFit :
    ¬ (FourierChoice.arithmeticCT 5).Fits frame.base.template.policy.compiler shortScratch := by
  intro fits
  have hpass := (checkSite_eq_none_iff _ .step4ComputeEnter _ _).2 fits
  exact Option.some_ne_none _ (shortScratchRejected.symm.trans hpass)

theorem otherBudgetFailures :
    validate ({frame with arithmetic := -29}.template allExact) = some (.negativeArithmetic (-29)) ∧
    validate ({frame with arithmetic := 28}.template allExact) = some (.arithmeticBudget 800 784) ∧
    validate ({frame with total := 29}.template allExact) =
      some (.totalBudget (29 + 517/896) 29) := by decide +kernel

end ArithmeticAQFT.Comparison.Tests

#assert_axioms _root_.ArithmeticAQFT.Comparison.checkSite_eq_none_iff
#assert_axioms _root_.ArithmeticAQFT.Comparison.validate_eq_none_iff
#assert_axioms _root_.ArithmeticAQFT.Comparison.check
#assert_axioms _root_.ArithmeticAQFT.Comparison.Accepted.summary_models
#assert_axioms _root_.ArithmeticAQFT.Comparison.Accepted.sound
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.diagnosticBounds
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.diagnosticValidation
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.exactPolicy
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.shortScratchRejected
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.shortScratchDoesNotFit
#assert_axioms _root_.ArithmeticAQFT.Comparison.Tests.otherBudgetFailures
