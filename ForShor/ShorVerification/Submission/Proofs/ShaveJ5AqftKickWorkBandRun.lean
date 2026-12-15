import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickWorkBand
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickRunPeak

/-!
# Kicked measured J5 with a driver and a separate work band

The replacement is literal gate equality on the full measured circuit, before any
choice of gradient. The cut is supplied by the band record, not the driver's ledger.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft

open Shor Shor.QubitCount ArithmeticAQFT PhaseProductLowerer KickWalk
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower
open Shor.AF.KickCert (catW carW)

def j5AqftSemiclassicalKWorkBand (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (ch : Role → FourierChoice) (t : ℕ) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate) : MLowGate :=
  let rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
  measuredCircuit rl.data.active
    (fun j => j5AqftCoreRKB P (j5Run σ p rl) (j5Classifier rl) ch [("work", t)] (scCtx P inst m j) (hw j))
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) (regSize rl.x.active)

theorem semiclassical_work_band_eq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (ch : Role → FourierChoice) (he : ch .work = .exact) (t : ℕ) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate) :
    j5AqftSemiclassicalKWorkBand P σ p ch t inst m hw =
      j5AqftSemiclassicalK P σ p (withWorkBand ch t) inst m hw := by
  unfold j5AqftSemiclassicalKWorkBand j5AqftSemiclassicalK
  simp only [core_work_band P _ _ ch he]

/-- The data-carry role remains exact, so the measured peak is an equality. -/
theorem j5AqftK_workBand_peak2048 (P : ShorLoweringPolicy) (hP : P.Admissible) (hneg : P.negation = .oneQubit)
    (σ : KScopes) (f : Form) (p : KParams) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3)
    (hW : 4 ≤ p.W) (hmax : p.W ≤ 64) (ch : Role → FourierChoice)
    (he : ch .work = .exact) (hd : ch .dataCarry = .exact) (t : ℕ)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst Shor.Reference.m2048 j).coreGate)
    (fits : ∀ j s, (withWorkBand ch t (siteRole s)).Fits (ofPolicyShaved P)
      (siteRegister (scCtx P inst Shor.Reference.m2048 j) s)) :
    let m := Shor.Reference.m2048
    let live := scBase P inst m ∪ regQubitSet (j5SemiclassicalRun P σ p inst m).lay.cat
    (j5AqftSemiclassicalKWorkBand P σ p ch t inst m hw).peakQubitsFor P.negation live =
      8796 + catW f p.W + max 3 (2 + carW f p.W) := by
  dsimp only
  rw [semiclassical_work_band_eq P σ p ch he]
  exact (j5AqftK_semiclassical_peak2048 P hP hneg σ f p hσ hf hW hmax (withWorkBand ch t)
    inst hN hw fits).2.2 hd

end Hybrid.J5Aqft
