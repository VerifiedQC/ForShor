import ForShor.ShorVerification.Submission.Correct
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main

/-!
# The certificate a tree submission gets

`policy_submission_correct` (`Correct.lean`) is the success bound of the
reference order-finding program whose phase products are lowered by the
width-keyed policy. `tree_submission_correct` is the same bound, at the same
fixed precision `submissionPrecision`, for the reference program whose phase
products (the ones inside the QFT included) are lowered through the
submission's tree.

Both are one theorem, `PhaseProductLowerer.Reference.referenceProgramAt_success`,
proved once for an arbitrary `L : PhaseProductLowerer` with an admissible
policy; the tree is the instance `PhaseProductLowerer.ofTree s.policy s.tree`.
There is no hypothesis on the tree beyond the submission's own `wellFormed`,
and no per-submission proof.

The consistency theorems at the end say the generic program at the policy
instance *is* upstream's reference program, so the generic theorem there is
`policy_submission_correct`.

This file imports `Correct.lean` for `submissionPrecision` and for the
consistency theorems; the generic chain under `Implementation/Lowerer/` does
not import the gate count.
-/

namespace Shor

open Reference

noncomputable section

variable {qs : QSemantics}
variable [RegEncoding qs.Basis]
variable [MeasureClass qs]
variable [GateSemanticsFacts qs]
variable [LowerGateClass qs]

/-- **The certificate of a tree submission.** For every tree submission (every
band passing C1–C4, the thresholds strictly decreasing, the tree well-formed
over the bands), the reference order-finding program with every phase product
lowered through the tree meets the declared single-run success bound at the
fixed precision, for every order-finding instance and every complete
continued-fraction search. -/
theorem tree_submission_correct (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible
            submissionPrecision inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofTree s.policy s.tree) s.policy_admissible submissionPrecision

/-! ## Consistency with the policy certificate -/

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- **The generic reference program at the policy instance is upstream's
reference program**: the same circuit and the same measured register, at every
precision level and every instance. -/
theorem referenceProgramAt_ofPolicy (P : ShorLoweringPolicy) (hP : P.Admissible) (m : ℕ)
    (inst : ShorOrderFindingInstance) :
    PhaseProductLowerer.Reference.referenceProgramAt (PhaseProductLowerer.ofPolicy P) hP m inst
      = referenceProgramAt P hP m inst := by
  have hcircuit :
      (PhaseProductLowerer.Reference.referenceProgramAt (PhaseProductLowerer.ofPolicy P) hP m
          inst).circuit
        = (referenceProgramAt P hP m inst).circuit :=
    PhaseProductLowerer.ofPolicy_lowerGate P _
      (PhaseProductLowerer.Reference.reference_ready (PhaseProductLowerer.ofPolicy P) inst
        m).lowering
      (reference_ready P inst m).lowering
  have houtput :
      (PhaseProductLowerer.Reference.referenceProgramAt (PhaseProductLowerer.ofPolicy P) hP m
          inst).output
        = (referenceProgramAt P hP m inst).output := rfl
  generalize PhaseProductLowerer.Reference.referenceProgramAt (PhaseProductLowerer.ofPolicy P) hP m
    inst = p at hcircuit houtput
  generalize referenceProgramAt P hP m inst = q at hcircuit houtput
  cases p
  cases q
  simp only at hcircuit houtput
  rw [hcircuit, houtput]

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- The same at a policy submission and the fixed precision: the program
`policy_submission_correct` is about. -/
theorem submission_referenceProgramAt_ofPolicy (s : ShorPolicySubmission)
    (inst : ShorOrderFindingInstance) :
    PhaseProductLowerer.Reference.referenceProgramAt (PhaseProductLowerer.ofPolicy s.policy)
        s.policy_admissible submissionPrecision inst
      = referenceProgramAt s.policy s.policy_admissible submissionPrecision inst :=
  referenceProgramAt_ofPolicy s.policy s.policy_admissible submissionPrecision inst

/-- **The generic theorem at the policy instance is `policy_submission_correct`**:
the statement of `policy_submission_correct s`, word for word, obtained from
the generic `referenceProgramAt_success` at `PhaseProductLowerer.ofPolicy s.policy`
and the equality of the two programs. -/
theorem policy_submission_correct_of_lowerer (s : ShorPolicySubmission) :
    type_of% (policy_submission_correct (qs := qs) s) := by
  intro T hT inst
  have h := PhaseProductLowerer.Reference.referenceProgramAt_success (qs := qs)
    (PhaseProductLowerer.ofPolicy s.policy) s.policy_admissible submissionPrecision T hT inst
  rw [submission_referenceProgramAt_ofPolicy s inst] at h
  exact h

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- The tree that defers to the bands everywhere is the policy lowerer. -/
theorem ofTree_bands_eq_ofPolicy (P : ShorLoweringPolicy) :
    PhaseProductLowerer.ofTree P .bands = PhaseProductLowerer.ofPolicy P := rfl

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- **A policy submission, read as the tree submission that defers to its
bands everywhere, has upstream's reference program**: `tree_submission_correct`
at `ShorTreeSubmission.ofPolicy s` and `policy_submission_correct s` are about
the same program. -/
theorem tree_submission_program_ofPolicy (s : ShorPolicySubmission)
    (inst : ShorOrderFindingInstance) :
    PhaseProductLowerer.Reference.referenceProgramAt
        (PhaseProductLowerer.ofTree (ShorTreeSubmission.ofPolicy s).policy
          (ShorTreeSubmission.ofPolicy s).tree)
        (ShorTreeSubmission.ofPolicy s).policy_admissible submissionPrecision inst
      = referenceProgramAt s.policy s.policy_admissible submissionPrecision inst :=
  submission_referenceProgramAt_ofPolicy s inst

end

end Shor
