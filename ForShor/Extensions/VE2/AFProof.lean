import ForShor.Extensions.VE2.MeasuredPPInput
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5
import ForShor.ShorVerification.Submission.ShaveJ5Printed
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyPeak
import ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel

namespace AF01

open Shor Shor.Reference Shor.PhaseProductLowerer Shor.PhaseProductLowerer.ReferenceAF

theorem selectors :
    PolicySubmission.submittedDesign.readout = .semiclassical ∧
    PolicySubmission.submittedOverflow = .shave ∧
    PolicySubmission.phaseProductEntry = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" := by
  exact ⟨rfl, rfl, rfl⟩

theorem excludeDefaults :
    PolicySubmission.submittedDesign.readout ≠ .coherent ∧
    PolicySubmission.submittedOverflow ≠ .grow := by
  rw [selectors.1, selectors.2.1]
  constructor <;> intro h <;> cases h

theorem policyHealth :
    PolicySubmission.policy.bands = [(81, PolicySubmission.t0)] ∧
    PolicySubmission.policy.policy.widthRule = .scan ∧
    PolicySubmission.policy.policy.negation = .oneQubit ∧
    PolicySubmission.policy.policy.Admissible := by
  exact ⟨rfl, rfl, rfl, PolicySubmission.policy.policy_admissible⟩

theorem bandDirection :
    PolicySubmission.policy.policy.choose 80 = none ∧
    PolicySubmission.policy.policy.choose 81 = some PolicySubmission.t0.table ∧
    PolicySubmission.policy.policy.choose 2048 = some PolicySubmission.t0.table := by
  exact ⟨rfl, rfl, rfl⟩

theorem semiclassicalCorrect :
    J5SemiclassicalCorrectStmt PolicySubmission.policy.policy := by
  exact j5_semiclassical_correct PolicySubmission.policy.policy

theorem successLowerBound (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance) :
    let P := PolicySubmission.policy.policy
    let rounds := regSize (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active
    referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        rounds (ord inst.a inst.N inst.coprime) (2 ^ rounds)
        ((j5Semiclassical P inst m).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
  exact semiclassicalCorrect policyHealth.2.2.2 qs m T hT inst

theorem measuredPeak2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let P := PolicySubmission.policy.policy
    let L := ofPolicyShaved P
    let layout := Reference.allocateReferenceLayout L inst m2048
    (j5Semiclassical P inst m2048).peakQubitsFor L.policy.negation
      (Shor.orderFindingBaseSetSC (Reference.referenceControl L inst m2048)
        layout.data layout.work layout.scratch layout.flag) = 8799 := by
  have peak := j5Semiclassical_peak2048 PolicySubmission.policy.policy policyHealth.2.2.2 inst hN
  refine peak.trans ?_
  rw [policyHealth.2.2.1, Shor.QubitCount.step3Peak_oneQubit]

theorem rejectUndercount (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let P := PolicySubmission.policy.policy
    let L := ofPolicyShaved P
    let layout := Reference.allocateReferenceLayout L inst m2048
    ¬ (j5Semiclassical P inst m2048).peakQubitsFor L.policy.negation
      (Shor.orderFindingBaseSetSC (Reference.referenceControl L inst m2048)
        layout.data layout.work layout.scratch layout.flag) ≤ 8798 := by
  exact fun h => Nat.not_succ_le_self 8798 ((measuredPeak2048 inst hN).symm.trans_le h)

theorem nonvacuous :
    PolicySubmission.policy.policy.Admissible ∧ Is2048Bit Model.inst2048.N ∧
    ∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T ∧
      let P := PolicySubmission.policy.policy
      let inst := Model.inst2048
      let rounds := regSize (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).x.active
      referenceSuccessProbabilityAt m2048 inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          rounds (ord inst.a inst.N inst.coprime) (2 ^ rounds)
          ((j5Semiclassical P inst m2048).eval
            (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))) := by
  obtain ⟨T, hT⟩ := Model.exists_continuedFractionSearchComplete
  exact ⟨policyHealth.2.2.2, Model.inst2048_is2048Bit, T, hT,
    successLowerBound Model.qs m2048 T hT Model.inst2048⟩

end AF01
