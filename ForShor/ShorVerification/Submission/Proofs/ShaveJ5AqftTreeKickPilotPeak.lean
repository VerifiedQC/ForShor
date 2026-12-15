import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickPilot
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRunPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTree

/-! # T-20jk: exact peak of the measured tree driver as a function of the gradient width -/

namespace Hybrid.J5Aqft.KickCert.TreePilot

open Shor Shor.QubitCount ArithmeticAQFT PhaseProductLowerer TreeKickWalk
open Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF17p

local notation "pilotP" => TreePolicySubmission.policy.policy
local notation "pilotT" => TreePolicySubmission.policy.tree
local notation "level" => Shor.Reference.m2048

variable (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N)

/-- The total configuration used for correctness takes the actual recycled control in every round. -/
theorem t20jk_context (j : ℕ) :
    let b := scBoard pilotP pilotT TreePolicySubmission.policy.policy_admissible inst level (size2048 inst h)
    configContext (b.cfg (regSize b.rl.x.active - 1 - j) b.first) = scContext pilotP pilotT inst level j := by
  intro b
  change Shor.IR.HRSHybrid.refContextL (ofTreeShaved pilotP pilotT) inst level
    (inst.a ^ (2 ^ (regSize b.rl.x.active - 1 - j)) % inst.N) (b.control b.first) = _
  rw [b.control_eq b.mem]
  rfl

include h in
theorem t20jk_workspace : scWorkspace pilotP pilotT inst level := by
  intro j
  rw [← t20jk_context inst h j]
  exact Board.workspace _ _ _

include h in
theorem t20jk_fits (j : ℕ) (s : Site) :
    (scratch40 (siteRole s)).Fits (ofTreeShaved pilotP pilotT) (siteRegister (scContext pilotP pilotT inst level j) s) := by
  rw [← t20jk_context inst h j]
  exact Board.fits _ scratch40 scratch40_ok _ _ s

private theorem uniform_peak (w : ℕ) (hw : 4 ≤ w) :
    8796 + (w - 3) + max 3 (2 + (w - 3)) = 8792 + 2 * w := by omega

/-- The scratch approximation leaves the data-carry QFT exact. Its two reserve bits and
the temporary carries attain the peak above the live set, which already includes the catalyst. -/
theorem t20jk_peak (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    let L := scLive pilotP pilotT uniformScopes p inst level
    let g := j5AqftTreeSemiclassicalK pilotP pilotT uniformScopes p scratch40 inst level (t20jk_workspace inst h)
    g.after L = L ∧ g.peakQubitsFor TreePolicySubmission.policy.policy.negation L = 8792 + 2 * p.W := by
  have hP := TreePolicySubmission.policy.policy_admissible
  have hf : ∀ s, uniformScopes s = some .b2u := by intro s; cases s <;> rfl
  have hnb : Shor.AF.KickForm.Form.b2u ≠ .b3 := by intro he; cases he
  obtain ⟨hmul, ht, hcar, hd, hwork, hs, hcard, _, _⟩ :=
    setupSC_proofTq pilotT pilotP hP uniformScopes p hw.1 hw.2 inst h
  let rl := scLayout pilotP pilotT inst level
  let L := scLive pilotP pilotT uniformScopes p inst level
  have C : J5Ctx pilotP uniformScopes p rl .b2u (scControl pilotP pilotT inst level) L :=
    J5Ctx.mk' hP hf hnb hw.1 hmul ht Finset.subset_union_right hcar hd hwork hs
  have walk := j5AqftTreeK_semiclassical_peak scratch40 (t20jk_workspace inst h) (t20jk_fits inst h) C
  obtain ⟨_, _, hcatW, hcarW⟩ := j5Run_lay uniformScopes p rl .b2u hf hnb hw.1 .gadget
  have live : L.card = 8796 + (p.W - 3) := hcard.trans (congrArg (8796 + ·) hcatW)
  have amount : L.card + max 3 (2 + (j5Run uniformScopes p rl).lay.car.width) = 8792 + 2 * p.W := by
    rw [live, hcarW]
    exact uniform_peak p.W hw.1
  exact ⟨walk.1, (walk.2.2.2 rfl).trans amount⟩

end Hybrid.J5Aqft.KickCert.TreePilot
