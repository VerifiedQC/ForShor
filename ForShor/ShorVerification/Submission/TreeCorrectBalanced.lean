import ForShor.ShorVerification.Submission.TreeCorrectSemiclassical
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Balanced

/-!
# Tree submissions, balanced: the certificates of the circuits the full board prices

A band policy's full board is priced and certified on the balanced reference circuit
(`Balanced.balancedShorImplementation`, `policy_submission_correct_semiclassical_balanced`). So is a
tree's: the reference circuit with every phase product balanced through the tree by the default rule
(`PhaseProductLowerer.Reference.balancedProgramAt`), at the reference layout over the tree, whose sites
hold the tree's own split need. These are the generic theorems at `ofTree s.policy s.tree`:

* `tree_submission_correct_balanced`: the coherent balanced program meets the declared success bound;
* `tree_submission_correct_semiclassical_balanced`: so does the semiclassical one
  (`balancedSemiclassicalProgramAt`, `lowerMBalanced` of the semiclassical circuit).
-/

namespace Shor

open Reference

namespace PhaseProductLowerer

namespace Reference

/-- The semiclassical reference program through `L` at level `m`, every phase product balanced by the
rule `R`. -/
def balancedSemiclassicalProgramAt (L : PhaseProductLowerer) (R : _root_.Shor.Balanced.Rule) (m : ℕ)
    (inst : ShorOrderFindingInstance) : SemiclassicalProgram where
  circuit := referenceSemiclassicalLowBalanced L R m inst
  rounds := regSize (allocateReferenceLayout L inst m).x.active

/-- **The balanced semiclassical reference program through `L` meets the declared bound.** -/
theorem balancedSemiclassicalProgramAt_success {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (R : _root_.Shor.Balanced.Rule) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (balancedSemiclassicalProgramAt L R m inst).rounds (ord inst.a inst.N inst.coprime)
          (2 ^ (balancedSemiclassicalProgramAt L R m inst).rounds)
          ((balancedSemiclassicalProgramAt L R m inst).circuit.eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) :=
  referenceSemiclassicalLowBalanced_success (qs := qs) L hP R m

end Reference

end PhaseProductLowerer

section Coherent

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The balanced certificate of a tree submission.** For every tree submission, the reference
program with every phase product balanced through the tree by the default rule meets the declared
single-run success bound at the fixed precision, for every order-finding instance and every complete
continued-fraction search. -/
theorem tree_submission_correct_balanced (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.balancedProgramAt (PhaseProductLowerer.ofTree s.policy s.tree)
            Balanced.defaultRule submissionPrecision inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.balancedProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) Balanced.defaultRule submissionPrecision inst).output)
          (C := (PhaseProductLowerer.Reference.balancedProgramAt (PhaseProductLowerer.ofTree s.policy s.tree)
            Balanced.defaultRule submissionPrecision inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  PhaseProductLowerer.Reference.balancedProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible Balanced.defaultRule
    submissionPrecision

end Coherent

section Semiclassical

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The balanced semiclassical certificate of a tree submission**: the semiclassical reference
program with every phase product balanced through the tree by the default rule, run from the
all-zero ket, meets the same declared bound. -/
theorem tree_submission_correct_semiclassical_balanced (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) Balanced.defaultRule submissionPrecision inst).rounds
          (ord inst.a inst.N inst.coprime)
          (2 ^ (PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) Balanced.defaultRule submissionPrecision inst).rounds)
          ((PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt
              (PhaseProductLowerer.ofTree s.policy s.tree) Balanced.defaultRule submissionPrecision
              inst).circuit.eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) :=
  PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible Balanced.defaultRule
    submissionPrecision

end Semiclassical

end Shor

#print axioms Shor.PhaseProductLowerer.Reference.balancedProgramAt_success
#print axioms Shor.PhaseProductLowerer.Reference.balancedSemiclassicalProgramAt_success
#print axioms Shor.tree_submission_correct_balanced
#print axioms Shor.tree_submission_correct_semiclassical_balanced
