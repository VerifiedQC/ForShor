import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Readiness
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Correctness
import ForShor.ShorVerification.Implementation.Reference.Standard.Proofs.Layout

/-!
# `Reference.Standard.Proofs.Success` over an abstract phase-product lowerer

The policy-parameterized declarations of `Reference/Standard/Proofs/Success.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
namespace Reference

open _root_.Shor.Reference

variable {qs : QSemantics}
variable [RegEncoding qs.Basis]
variable [MeasureClass qs]
variable [GateSemanticsFacts qs]
variable [LowerGateClass qs]

/-- The reference program at level `m` achieves its declared bound. -/
theorem programOf_success (L : PhaseProductLowerer) (hP : L.policy.Admissible) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (referenceProgramOf (reference_ready L inst m)).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (referenceProgramOf (reference_ready L inst m)).output)
          (C := (referenceProgramOf (reference_ready L inst m)).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  intro T hT inst
  let η : ℝ := referencePrecision m
  let layout := allocateReferenceLayout L inst m
  let hready := referenceLayout_ready (qs := qs) L inst m
  have hxwidth : regSize layout.x.active = Nat.log2 (2 * inst.N^2) := by
    simpa [layout] using allocateReferenceLayout_x_width L inst m
  have hywidth : regSize layout.data.active = Nat.log2 (2 * inst.N) := by
    simp [layout]
  have hxw : regSize (referenceX L inst m).active = Nat.log2 (2 * inst.N ^ 2) :=
    allocateReferenceLayout_x_width L inst m
  -- The lowered bound holds at some `K ≤ 1600`; the loss is monotone in `K`.
  obtain ⟨K, _, hK, hunif⟩ := Shor_correct_approx_lowered_uniform (qs := qs) T hT
  have hb0 :=
    hunif inst L hP layout.x layout.data layout.work layout.scratch layout.flag
      (RegEncoding.zero (Basis := qs.Basis)) hxwidth hywidth η hready hready.workspace
  have hη : 0 ≤ η := (referencePrecision_pos m).le
  have hloss :
      2 * (regSize layout.x.active : ℝ) * Real.sqrt (2 * (K * η)) ≤
        2 * (regSize layout.x.active : ℝ) * Real.sqrt (2 * (referenceK * η)) := by
    have : K * η ≤ referenceK * η := mul_le_mul_of_nonneg_right hK hη
    gcongr
  have hb := (sub_le_sub_left hloss _).trans hb0
  have hraw :
      referenceRawSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (referenceProgramOf (reference_ready L inst m)).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (referenceProgramOf (reference_ready L inst m)).output)
          (C := (referenceProgramOf (reference_ready L inst m)).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    simpa [referenceProgramOf, referenceShorCircuitOf, orderFindingApproxLow,
      referenceRawSuccessProbabilityAt, referenceApproximationErrorAt, referenceK,
      LoweredShorReady.circuit, referenceXActive, referenceXWidth, layout, η, hready,
      referenceLayout_ready, allocatedReferenceApproxSetupMinimal, referenceApproxSetupMinimal,
      reference_step4Workspace, allocateReferenceLayout, hxw] using! hb
  have hprob_nonneg :
      0 ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (referenceProgramOf (reference_ready L inst m)).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (referenceProgramOf (reference_ready L inst m)).output)
          (C := (referenceProgramOf (reference_ready L inst m)).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold probability_of_success
    apply Finset.sum_nonneg
    intro o _
    by_cases h :
        OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (referenceProgramOf (reference_ready L inst m)).output)
          = ord inst.a inst.N inst.coprime
    · simp [r_found, h, MeasureClass.probMeas]
    · simp [r_found, h]
  rw [referenceSuccessProbabilityAt]
  exact max_le hprob_nonneg (le_trans (min_le_right 1 _) hraw)

end Reference
end PhaseProductLowerer

end Shor
