import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTreeTests
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5TreeKickBand
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandWork35
import ForShor.ShorVerification.Submission.TreePolicyTemplate

/-! Positive and negative bindings for B20fit's actual tree kick + band document. -/

namespace Hybrid.J5Aqft.TreeBandTests

open Shor Shor.AF.KickLower Shor.AF.KickBoards Shor.AFSym.Driver ArithmeticAQFT PhaseProductLowerer
open TreeTests BandMerge

private def driver : AqftDriver := { scratch := .directCT 40 }
private def workCuts : Cuts := [("work", 35)]
private def scopes := KScopes.ofDecl false .rossSelinger .uniform
  { work := some ⟨.rossSelinger, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩ }

-- Actual shipped policy and tree, arbitrary context and actual J5 classifier.
example (rl : Shor.Reference.ReferenceShorLayout) (p : KParams) (mode : KMode) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved TreePolicySubmission.policy.policy TreePolicySubmission.policy.tree).GateWorkspaceOK ctx.coreGate) :
    let P := TreePolicySubmission.policy.policy
    let t := TreePolicySubmission.policy.tree
    let k := j5Run scopes p rl mode
    j5AqftTreeCoreRKB P t k (j5Classifier rl) (roleChoice driver) workCuts ctx hw =
      j5AqftTreeCoreRK P t k (j5Classifier rl)
        (roleChoice { work := .arithmeticCT 35, scratch := .directCT 40 }) ctx hw := by
  have h : merged (roleChoice driver) workCuts =
      roleChoice { work := .arithmeticCT 35, scratch := .directCT 40 } := by
    funext r
    cases r <;> rfl
  rw [← h]
  exact tree_work_gates _ _ _ _ _ 35 _ _

example (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctx : ArithmeticContext) (m : ℕ)
    (hw : ctx.work.width ≤ 2347) (hm : m ≤ 4096) :
    (m : ℚ) * coreQFTBudget ⟨ofTreeShaved P t, merged (roleChoice driver) workCuts⟩ ctx ≤
      (m : ℚ) * coreQFTBudget ⟨ofTreeShaved P t, roleChoice driver⟩ ctx + 1 / 4000 := by
  rw [workCuts, work_family _ (roleChoice driver) rfl ctx 35 m]
  exact add_le_add_right (work35 hw hm).2 _

private def binds (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : AqftDriver)
    (σ : KScopes) (cuts : Cuts) (sameTokens : Bool) : Bool := Id.run do
  let k := KickTests.toyRun σ KickTests.p6
  let d := treeDriverDocK P t a (cuts.map Prod.fst) σ k.p
  let env := cuts.foldl (fun e (f, c) => e.bindW (AFSym.cutParam f) c) (envP P)
  let .ok g := KSym.instantiateKL d (.gadget k.p k.lay) "kick_readout_round" env | return false
  let .ok l := KSym.instantiateKL d (.ledger k.p) "kick_readout_round" env | return false
  let actual := fun mode => j5AqftTreeCoreRKB P t (k.withMode mode) KickTests.toyCls
    (roleChoice a) cuts sf_ctx (hwP P t)
  let mergedCore := fun mode => j5AqftTreeCoreRK P t (k.withMode mode) KickTests.toyCls
    (merged (roleChoice a) cuts) sf_ctx (hwP P t)
  return Reflect.lowGateAgrees g (actual .gadget) &&
    (Reflect.lowGateAgrees g (mergedCore .gadget) == sameTokens) &&
    ledgerUnits l == ledgerUnits (actual .ledger) && ledgerUnits l == ledgerUnits (mergedCore .ledger)

#guard binds TreePolicySubmission.policy.policy TreePolicySubmission.policy.tree driver scopes workCuts true
#guard [tLeafy, tMixed].all fun t => [scopes, KickTests.allOf (.b2r 2), KickTests.mixed].all fun σ =>
  binds Psm t driver σ workCuts true &&
  binds Psm t driver σ [("work", 2), ("data", 1)] true &&
  binds Psm t { work := .directCT 40 } σ [("scratch", 2)] false

-- The negative scratch case is a theorem about the full AST, not just this token fixture.
example (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ctx : ArithmeticContext) (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let ch := roleChoice { work := .directCT 40 }
    let cuts := [("scratch", 2)]
    j5AqftTreeCoreRKB P t k cls ch cuts ctx hw ≠ j5AqftTreeCoreRK P t k cls (merged ch cuts) ctx hw :=
  tree_scratch_ne P t k cls _ rfl 2 ctx hw

end Hybrid.J5Aqft.TreeBandTests
