import ForShor.ShorVerification.Submission.TreeCorrectBalanced
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed

/-!
# The certificate an ancilla-free submission gets (`submittedOverflow := .shave`)

`tree_submission_correct` (`TreeCorrect.lean`) with the phase products lowered through the
ancilla-free lowerers: `PhaseProductLowerer.ofPolicyShaved s.policy` for a policy submission and
`ofTreeShaved s.policy s.tree` for a tree submission. Each is an instance of the generic theorems
(`referenceProgramAt_success`, `referenceSemiclassicalProgramAt_success`, `balancedProgramAt_success`,
`balancedSemiclassicalProgramAt_success`), proved once for every `L : PhaseProductLowerer` with an
admissible policy; the closed lowerers (`Lowerer/AFClosed.lean`, `AFTreeClosed.lean`) carry their
readiness proofs, so there is no hypothesis beyond the submission's own admissibility.

The balanced forms apply ForShor's balancing pass (`Balanced.defaultRule`) before the ancilla-free
lowering; the square+strip J5 form (`AF.fullBoardAF`) is P-AF7's.
-/

namespace Shor

open Reference

noncomputable section

section Coherent

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The certificate of an ancilla-free policy submission.** -/
theorem shave_submission_correct (s : ShorPolicySubmission) :
    type_of% (PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible submissionPrecision) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible submissionPrecision

/-- The balanced form (the circuit the full board prices, lowered ancilla-free). -/
theorem shave_submission_correct_balanced (s : ShorPolicySubmission) :
    type_of% (PhaseProductLowerer.Reference.balancedProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible Balanced.defaultRule
      submissionPrecision) :=
  PhaseProductLowerer.Reference.balancedProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible Balanced.defaultRule
    submissionPrecision

/-- **The certificate of an ancilla-free tree submission.** -/
theorem shave_tree_submission_correct (s : ShorTreeSubmission) :
    type_of% (PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible submissionPrecision) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible submissionPrecision

/-- The balanced form for a tree submission. -/
theorem shave_tree_submission_correct_balanced (s : ShorTreeSubmission) :
    type_of% (PhaseProductLowerer.Reference.balancedProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible Balanced.defaultRule
      submissionPrecision) :=
  PhaseProductLowerer.Reference.balancedProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible Balanced.defaultRule
    submissionPrecision

end Coherent

section Semiclassical

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- The semiclassical certificate of an ancilla-free policy submission. -/
theorem shave_submission_correct_semiclassical (s : ShorPolicySubmission) :
    type_of% (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible submissionPrecision) :=
  PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible submissionPrecision

/-- The semiclassical balanced form. -/
theorem shave_submission_correct_semiclassical_balanced (s : ShorPolicySubmission) :
    type_of% (PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible Balanced.defaultRule
      submissionPrecision) :=
  PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofPolicyShaved s.policy) s.policy_admissible Balanced.defaultRule
    submissionPrecision

/-- The semiclassical certificate of an ancilla-free tree submission. -/
theorem shave_tree_submission_correct_semiclassical (s : ShorTreeSubmission) :
    type_of% (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible submissionPrecision) :=
  PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible submissionPrecision

/-- The semiclassical balanced form for a tree submission. -/
theorem shave_tree_submission_correct_semiclassical_balanced (s : ShorTreeSubmission) :
    type_of% (PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success (qs := qs)
      (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible Balanced.defaultRule
      submissionPrecision) :=
  PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTreeShaved s.policy s.tree) s.policy_admissible Balanced.defaultRule
    submissionPrecision

end Semiclassical

end

end Shor

#print axioms Shor.shave_submission_correct
#print axioms Shor.shave_submission_correct_balanced
#print axioms Shor.shave_submission_correct_semiclassical_balanced
#print axioms Shor.shave_tree_submission_correct
#print axioms Shor.shave_tree_submission_correct_semiclassical_balanced
