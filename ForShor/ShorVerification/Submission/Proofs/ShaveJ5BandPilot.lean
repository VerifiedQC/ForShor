import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandEligible
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickCells
import ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel

/-! # The PP-19bk benchmark instance, at the resolved cut and gradient parameters -/

namespace Hybrid.J5Aqft.KickCert.PolicyFit.WorkBand

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.SF16
open Shor.Model (inst2048 inst2048_is2048Bit)

/-- The policy menu values; a separate test checks equality with the pilot executable. -/
def bk : PolicyCell :=
  { overflow := .shave, readout := .semiclassical, leaf := .uniform, aqft := some {scratch := .directCT 40},
    fullRun := { work := some ⟨.rossSelinger, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩ } }

def gradient : KParams := { W := 47, g := 0 }

def board := scBoard bk.policy.policy bk.policy.policy_admissible inst2048 Reference.m2048
  (size2048 inst2048 inst2048_is2048Bit)

theorem scope (s : KScope) : scopes bk s = some .b2u := by cases s <;> rfl

theorem dimensions : rounds board = 4095 ∧ board.rl.work.width = 2347 ∧ board.rl.scratch.width = 4398 := by
  obtain ⟨_, hw, hs, _⟩ := reference_widths_2048 inst2048_is2048Bit
  let L := PhaseProductLowerer.ofPolicyShaved bk.policy.policy
  have hx : Reference.referenceXWidth inst2048 = 4095 := by decide +kernel
  exact ⟨(PhaseProductLowerer.Reference.allocateReferenceLayout_x_width L inst2048 Reference.m2048).trans hx,
    (PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst2048 Reference.m2048).trans hw,
    (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width L inst2048 Reference.m2048).trans hs⟩

/-- Actual banded-kick circuit with its measurement count and normalized input. The record
distance is ℓ¹, without division by two. The gradient is supplied, not synthesized here. -/
theorem pp19bk :
    (run board (scopes bk) gradient .gadget).measureCount = 4095 ∧
    ‖input board (scopes bk) gradient‖ = 1 ∧
    distance board (scopes bk) gradient ≤ 2 *
      (epsOf gradient (ledgerUnitsM (run board (scopes bk) gradient .ledger)) +
        (4095 : ℝ) * ((4 * ctBound 4398 40 : ℚ) + stepErr 1600 (Reference.referencePrecision Reference.m2048)) +
        ((1 / 4000 : ℚ) : ℝ)) := by
  have hp : 4 ≤ gradient.W ∧ gradient.W ≤ 64 := by decide
  refine ⟨(count board _ _ .gadget).trans dimensions.1,
    sf_n3_runState_norm_one (qs := Model.qs) bk.policy.policy (scopes bk) gradient hp inst2048 Reference.m2048
      (size2048 inst2048 inst2048_is2048Bit), ?_⟩
  have h : Estimate board (scopes bk) gradient := measured bk.policy.policy bk.policy.policy_admissible
    inst2048 inst2048_is2048Bit (scopes bk) gradient hp
  unfold Estimate at h
  rw [dimensions.1, dimensions.2.2] at h
  exact h

end Hybrid.J5Aqft.KickCert.PolicyFit.WorkBand
