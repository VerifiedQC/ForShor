import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickMenu
import ForShor.ShorVerification.Submission.PolicyMainShared

/-! # Unbanded policy J5 kick-driver estimates at the resolved menu choices -/

namespace Hybrid.J5Aqft.KickCert.PolicyFit

open Shor Shor.AF.KickLower Shor.AFSym.Driver

/-- `shaveDriverDoc` uses the full-run scope map, even when the kick comes from a leaf. -/
def scopes (c : PolicyCell) : KScopes := KScopes.ofDecl false c.primitive c.leaf c.fullRun

/-- Applicability after ordinary menu admission. The role choices are the canonical driver;
there is no second, banded rewrite. No uniformity of the selected kick forms is needed. -/
structure Eligible (c : PolicyCell) (a : AqftDriver) : Prop where
  shave : c.overflow = .shave
  scratch : c.comparator = .scratch
  reference : c.fullRun.multiplier = .reference
  unbanded : ShaveRule.approxFamilies c.fullRun = []
  driver : AqftDriver.canon c.aqft = some a
  parameter : OptIn.aqftParameter c.aqft = true
  kicked : (AF.KickDoc.fullBoardScopes ("j5-" ++ c.readout.label)).any (fun s => (scopes c s).isSome) = true

/-- The measured loop starts on the attached data-one ket. In coherent mode only the
multiplier chain is estimated, on the attached invariant span before the final IQFT. -/
def Estimate (c : PolicyCell) (a : AqftDriver) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (p : KParams) : Prop :=
  match c.readout with
  | .semiclassical =>
    (scBoard c.policy.policy c.policy.policy_admissible inst Reference.m2048 (size2048 inst hN)).Measured
      (scopes c) p (roleChoice a)
  | .coherent =>
    (coBoard c.policy.policy c.policy.policy_admissible inst Reference.m2048 (size2048 inst hN)).Coherent
      (scopes c) p (roleChoice a)

theorem cell (c : PolicyCell) (a : AqftDriver) (hc : Eligible c a)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    Estimate c a inst hN p := by
  have hp := parameters hc.driver hc.parameter
  unfold Estimate
  cases c.readout with
  | semiclassical => exact Board.measured _ _ _ _ c.policy.policy_admissible hw hp
  | coherent => exact Board.coherent _ _ _ _ c.policy.policy_admissible hw hp

end Hybrid.J5Aqft.KickCert.PolicyFit
