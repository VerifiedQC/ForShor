import ForShor.ShorVerification.Submission.ShaveKickCutCert
import ForShor.Extensions.HRSHybrid.ShaveCutTemplates

/-!
# HRS hybrid: driver-merged cuts and the explicit-cut path

Re-submitting the effective declaration with the driver omitted selects the
same branch. Compare circuit inputs before attesting the declaration's origin.
-/

namespace Shor.AF.SF17h

open PhaseProductLowerer IR.HRSHybrid IR.HRSHybrid.ShaveKick KickLower

variable (driver : Option Shor.AqftDriver) (cuts : Option Shor.HybridApproxCT)

private theorem canon_twice (a : Option Shor.HybridApproxCT) :
    HybridApproxCT.canon (HybridApproxCT.canon a) = HybridApproxCT.canon a := by
  cases a with
  | none => rfl
  | some a =>
    simp only [HybridApproxCT.canon]
    split <;> simp_all

/-- Resolve the driver once. Feeding that record to the explicit-cut path is
    idempotent, including the no-cut case. -/
theorem merged_cut_selection :
    AqftDriver.mergeInto none (HybridApproxCT.canon
      (AqftDriver.mergeInto driver (HybridApproxCT.canon cuts))) =
      AqftDriver.mergeInto driver (HybridApproxCT.canon cuts) := by
  change HybridApproxCT.canon (AqftDriver.mergeInto driver (HybridApproxCT.canon cuts)) = _
  unfold AqftDriver.mergeInto
  cases AqftDriver.canon driver <;> exact canon_twice _

/-- In the printer's `some a` branch, submitting `a` explicitly takes the
    same branch. This also excludes treating a missing declaration as a cut. -/
theorem merged_cut_as_explicit {a : Shor.HybridApproxCT}
    (h : AqftDriver.mergeInto driver (HybridApproxCT.canon cuts) = some a) :
    AqftDriver.mergeInto none (HybridApproxCT.canon (some a)) = some a := by
  rw [← h]
  exact merged_cut_selection driver cuts

/-- The emitted policy and tree templates, the declared cut ledger and the
    refusal decision are identical. The JSON provenance fields may differ. -/
theorem merged_cut_print_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (flag measured : Bool) :
    let effective := AqftDriver.mergeInto driver (HybridApproxCT.canon cuts)
    let explicit := AqftDriver.mergeInto none (HybridApproxCT.canon effective)
    effective.map (fun a => Shave.docCut P a flag measured) =
      explicit.map (fun a => Shave.docCut P a flag measured) ∧
    effective.map (fun a => Shave.treeDocCut P t a flag measured) =
      explicit.map (fun a => Shave.treeDocCut P t a flag measured) ∧
    effective.map (fun a => Shave.cutLedgerJson a flag) = explicit.map (fun a => Shave.cutLedgerJson a flag) ∧
    Shave.cutRefusal? cuts driver flag = Shave.cutRefusal? effective none flag := by
  dsimp only [Shave.cutRefusal?]
  rw [merged_cut_selection]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Identical kick circuits for both readouts, every Step 3 and every mode
    (in particular gadget and ledger). The same lowerer is used on both sides. -/
theorem merged_cut_kick_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer)
    (σ : KScopes) (p : KParams) (flag : Bool) (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode) :
    let effective := AqftDriver.mergeInto driver (HybridApproxCT.canon cuts)
    let explicit := AqftDriver.mergeInto none (HybridApproxCT.canon effective)
    effective.map (fun a => afCutMeasuredHybridLK P t L σ p a flag inst m mode) =
      explicit.map (fun a => afCutMeasuredHybridLK P t L σ p a flag inst m mode) ∧
    ∀ hq : L.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x,
      effective.map (fun a => afCutCoherentHybridLK P t L σ p a flag inst m hq mode) =
      explicit.map (fun a => afCutCoherentHybridLK P t L σ p a flag inst m hq mode) := by
  dsimp only
  rw [merged_cut_selection]
  exact ⟨rfl, fun _ => rfl⟩

end Shor.AF.SF17h
