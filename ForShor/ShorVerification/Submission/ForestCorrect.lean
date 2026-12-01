import ForShor.ShorVerification.Framework.Forest
import ForShor.ShorVerification.Implementation.Lowerer.Forest
import ForShor.ShorVerification.Submission.TreeCorrect

/-!
# The certificate a forest submission gets

`tree_submission_correct` (`TreeCorrect.lean`) is the success bound of the
reference order-finding program whose phase products are all lowered through
one tree. `forest_submission_correct` is the same bound, at the same fixed
precision `submissionPrecision`, for the reference program in which each
phase-product call site (the ones inside the QFT included) is lowered through
its own tree, the one the submission's forest selects for the site's operand
widths.

It is again `PhaseProductLowerer.Reference.referenceProgramAt_success`, at the
instance `PhaseProductLowerer.ofForest s.policy s.forest.treeAt`. The proof
uses admissibility of the bands and nothing about the forest: `wellFormed` is
not used, as it is not used for a tree.

The consistency theorems say a tree submission read as a forest submission
has the same lowerer and the same reference program.
-/

namespace Shor

open Reference

noncomputable section

variable {qs : QSemantics}
variable [RegEncoding qs.Basis]
variable [MeasureClass qs]
variable [GateSemanticsFacts qs]
variable [LowerGateClass qs]

/-- The lowerer of a forest submission: each call site through the tree its
forest selects for the site's operand widths. -/
abbrev ShorForestSubmission.lowerer (s : ShorForestSubmission) : PhaseProductLowerer :=
  PhaseProductLowerer.ofForest s.policy s.forest.treeAt

/-- **The certificate of a forest submission.** For every forest submission
(every band passing C1–C4, the thresholds strictly decreasing, the fallback
and every listed tree well-formed over the bands), the reference order-finding
program with every phase-product call site lowered through the tree the forest
selects for its operand widths meets the declared single-run success bound at
the fixed precision, for every order-finding instance and every complete
continued-fraction search. -/
theorem forest_submission_correct (s : ShorForestSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest s.policy s.forest.treeAt) s.policy_admissible
            submissionPrecision inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest s.policy s.forest.treeAt) s.policy_admissible
            submissionPrecision inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest s.policy s.forest.treeAt) s.policy_admissible
            submissionPrecision inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofForest s.policy s.forest.treeAt) s.policy_admissible
    submissionPrecision

/-- The same bound for an arbitrary width-keyed choice of trees over an
admissible policy, at any precision level: no finiteness and no
well-formedness is used. -/
theorem forest_correct (P : ShorLoweringPolicy) (hP : P.Admissible)
    (f : ℕ → ℕ → ShorLoweringTree) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest P f) hP m inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest P f) hP m inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofForest P f) hP m inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofForest P f) hP m

/-! ## Consistency with the tree certificate -/

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- **A tree submission, read as the forest submission with no overrides, has
the tree's lowerer.** -/
theorem forest_submission_lowerer_ofTree (s : ShorTreeSubmission) :
    PhaseProductLowerer.ofForest (ShorForestSubmission.ofTree s).policy
        (ShorForestSubmission.ofTree s).forest.treeAt
      = PhaseProductLowerer.ofTree s.policy s.tree := rfl

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- **... and the tree's reference program**: `forest_submission_correct` at
`ShorForestSubmission.ofTree s` and `tree_submission_correct s` are about the
same program. -/
theorem forest_submission_program_ofTree (s : ShorTreeSubmission)
    (inst : ShorOrderFindingInstance) :
    PhaseProductLowerer.Reference.referenceProgramAt
        (PhaseProductLowerer.ofForest (ShorForestSubmission.ofTree s).policy
          (ShorForestSubmission.ofTree s).forest.treeAt)
        (ShorForestSubmission.ofTree s).policy_admissible submissionPrecision inst
      = PhaseProductLowerer.Reference.referenceProgramAt
          (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
          submissionPrecision inst := rfl

/-- **The forest theorem at a tree submission is `tree_submission_correct`**,
word for word. -/
theorem tree_submission_correct_of_forest (s : ShorTreeSubmission) :
    type_of% (tree_submission_correct (qs := qs) s) :=
  forest_submission_correct (qs := qs) (ShorForestSubmission.ofTree s)

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- A policy submission, read as a forest submission, has upstream's
reference program. -/
theorem forest_submission_program_ofPolicy (s : ShorPolicySubmission)
    (inst : ShorOrderFindingInstance) :
    PhaseProductLowerer.Reference.referenceProgramAt
        (PhaseProductLowerer.ofForest
          (ShorForestSubmission.ofTree (ShorTreeSubmission.ofPolicy s)).policy
          (ShorForestSubmission.ofTree (ShorTreeSubmission.ofPolicy s)).forest.treeAt)
        (ShorForestSubmission.ofTree (ShorTreeSubmission.ofPolicy s)).policy_admissible
        submissionPrecision inst
      = referenceProgramAt s.policy s.policy_admissible submissionPrecision inst :=
  submission_referenceProgramAt_ofPolicy s inst

end

end Shor

#print axioms Shor.ShorLoweringForest.treeAt_wellFormed
#print axioms Shor.ShorForestSubmission.ofTree
#print axioms Shor.forest_submission_correct
#print axioms Shor.forest_correct
#print axioms Shor.forest_submission_lowerer_ofTree
#print axioms Shor.forest_submission_program_ofTree
#print axioms Shor.tree_submission_correct_of_forest
#print axioms Shor.forest_submission_program_ofPolicy
