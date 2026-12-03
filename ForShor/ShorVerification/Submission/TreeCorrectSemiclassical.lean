import ForShor.ShorVerification.Submission.CorrectSemiclassical
import ForShor.ShorVerification.Submission.TreeCorrect
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference

/-!
# The semiclassical certificate a tree submission gets

`CorrectSemiclassical.lean` certifies the semiclassical reference program lowered by a band
policy: from the all-zero ket it finds the order with at least `referenceSuccessProbabilityAt`, the
coherent reference's declared bound, so the board's trial count is unchanged. This file states the
same bound, at the same precision, for the semiclassical reference program whose phase products are
lowered through a tree submission's tree: one theorem,
`PhaseProductLowerer.Reference.referenceSemiclassicalLow_success`, proved for every
`L : PhaseProductLowerer` with an admissible policy, at `L = PhaseProductLowerer.ofTree s.policy s.tree`.

At the policy instance the generic circuit is upstream's (`referenceSemiclassicalProgramAt_ofPolicy`),
so the generic theorem there is `referenceSemiclassicalProgramAt_success`.
-/

namespace Shor

open Reference

namespace PhaseProductLowerer

namespace Reference

/-- The semiclassical reference program at level `m` through `L`. -/
def referenceSemiclassicalProgramAt (L : PhaseProductLowerer) (_hP : L.policy.Admissible) (m : ℕ)
    (inst : ShorOrderFindingInstance) : SemiclassicalProgram where
  circuit := referenceSemiclassicalLow L m inst
  rounds := regSize (allocateReferenceLayout L inst m).x.active

section

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The semiclassical reference program through `L` meets the declared bound.** -/
theorem referenceSemiclassicalProgramAt_success (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (referenceSemiclassicalProgramAt L hP m inst).rounds (ord inst.a inst.N inst.coprime)
          (2 ^ (referenceSemiclassicalProgramAt L hP m inst).rounds)
          ((referenceSemiclassicalProgramAt L hP m inst).circuit.eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) :=
  referenceSemiclassicalLow_success (qs := qs) L hP m

end

/-- **At the policy instance the generic semiclassical program is upstream's**: the same circuit
and the same number of rounds. -/
theorem referenceSemiclassicalProgramAt_ofPolicy (P : ShorLoweringPolicy) (hP : P.Admissible)
    (m : ℕ) (inst : ShorOrderFindingInstance) :
    referenceSemiclassicalProgramAt (ofPolicy P) hP m inst
      = Readout.referenceSemiclassicalProgramAt P hP m inst := by
  have hcircuit :
      (referenceSemiclassicalProgramAt (ofPolicy P) hP m inst).circuit
        = (Readout.referenceSemiclassicalProgramAt P hP m inst).circuit :=
    ofPolicy_lowerM P _ (referenceSemiclassicalWorkspaceOK (ofPolicy P) inst m _)
      (Readout.referenceSemiclassicalWorkspaceOK P inst m _)
  have hrounds :
      (referenceSemiclassicalProgramAt (ofPolicy P) hP m inst).rounds
        = (Readout.referenceSemiclassicalProgramAt P hP m inst).rounds := rfl
  generalize referenceSemiclassicalProgramAt (ofPolicy P) hP m inst = p at hcircuit hrounds
  generalize Readout.referenceSemiclassicalProgramAt P hP m inst = q at hcircuit hrounds
  cases p
  cases q
  simp only at hcircuit hrounds
  rw [hcircuit, hrounds]

end Reference

end PhaseProductLowerer

section Certificate

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The semiclassical certificate of a tree submission.** For every tree submission, the
semiclassical reference program with every phase product lowered through the tree, run from the
all-zero ket, meets the declared single-run success bound at the fixed precision, for every
order-finding instance and every complete continued-fraction search. -/
theorem tree_submission_correct_semiclassical (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).rounds
          (ord inst.a inst.N inst.coprime)
          (2 ^ (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).rounds)
          ((PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
              (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
              submissionPrecision inst).circuit.eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) :=
  PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible submissionPrecision

/-- **The scored bound for a tree, semiclassical form**: the board's `submissionSuccessBound`
(from which `submissionTrialCount` is derived) on the left. -/
theorem tree_submissionSuccessBound_le_success_semiclassical (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      submissionSuccessBound inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).rounds
          (ord inst.a inst.N inst.coprime)
          (2 ^ (PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).rounds)
          ((PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt
              (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
              submissionPrecision inst).circuit.eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) :=
  tree_submission_correct_semiclassical s

end Certificate

end Shor

#print axioms Shor.PhaseProductLowerer.Reference.referenceSemiclassicalLow_success
#print axioms Shor.PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_ofPolicy
#print axioms Shor.tree_submission_correct_semiclassical
#print axioms Shor.tree_submissionSuccessBound_le_success_semiclassical
