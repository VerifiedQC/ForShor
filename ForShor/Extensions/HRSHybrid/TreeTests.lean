import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.Extensions.HRSHybrid.Block
import AqftArithScratch
import AqftCoherent
import BalancedWhole

/-!
# The theorems a tree's hybrid block cites

The `lowerer` record of a tree's `hybrid` block (`Block.lean`, `TreeProofs.record`) names theorems that
quantify over a `PhaseProductLowerer`. This module checks, at build time, that

* every name the record can print exists, and
* the theorems are usable at `PhaseProductLowerer.ofTree P t` for **every** band policy `P` and tree `t`: the
  angle-erasure fact is `ofTree_angleFree P t`, the facts are `treeFacts P t`
  (`ofTreeFacts P t (treeObligations P t)`), and the driver's `ArithmeticPolicy` has the compiler
  `ofTree P t`.

It lives apart from `Tests.lean` because it imports the whole-circuit and driver modules of `hybrid/`.
-/

namespace Shor.IR.HRSHybrid.TreeTests

open Shor Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for n in TreeProofs.allNames do
    unless env.contains n.toName do
      throwError "the tree block cites {n}, which does not exist"

section AtATree

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree)

example : PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofTree P t) :=
  PhaseProductLowerer.ofTree_angleFree P t

/-- The census of the scaled transform is the plain one's, at a tree. -/
example := Hybrid.census_scaledQFTLowering (PhaseProductLowerer.ofTree P t)
  (PhaseProductLowerer.ofTree_angleFree P t)

example := Hybrid.scaledCT_policy_eq_scaledQFTLowering (Lw := PhaseProductLowerer.ofTree P t)

example := fun {S lab pl ctx} (h : Hybrid.SlotsForShor S lab (PhaseProductLowerer.ofTree P t) pl ctx) =>
  Hybrid.siteList_forShor h

example := fun T hT inst hN ℓ hℓ R hR ctrl hctrl hP => @Hybrid.balancedMeasured2048_of T hT inst hN ℓ hℓ R hR
  ctrl hctrl (PhaseProductLowerer.ofTree P t) hP (PhaseProductLowerer.treeFacts P t)

example := fun T hT inst hN ℓ hℓ R hR hP => @Hybrid.balancedCoherent2048_of T hT inst hN ℓ hℓ R hR
  (PhaseProductLowerer.ofTree P t) hP (PhaseProductLowerer.treeFacts P t)

example := fun T hT inst hN ℓ hℓ R hR ctrl hctrl hP => @Hybrid.cmpStackedMeasured2048_of T hT inst hN ℓ hℓ R hR
  ctrl hctrl (PhaseProductLowerer.ofTree P t) hP (PhaseProductLowerer.treeFacts P t)

example := fun T hT inst hN ℓ hℓ R hR hP => @Hybrid.cmpStackedCoherent2048_of T hT inst hN ℓ hℓ R hR
  (PhaseProductLowerer.ofTree P t) hP (PhaseProductLowerer.treeFacts P t)

example := fun a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm η cfgOf ch =>
  @Hybrid.aqftMeasured_dist a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm η cfgOf
    ⟨PhaseProductLowerer.ofTree P t, ch⟩

example := fun η S cfgOf ch => @Hybrid.aqftCoherent_dist η S cfgOf ⟨PhaseProductLowerer.ofTree P t, ch⟩

example := fun ch => @Hybrid.AqftPeak.aqftCore_factAll ⟨PhaseProductLowerer.ofTree P t, ch⟩
  (PhaseProductLowerer.treeFacts P t)

end AtATree

end Shor.IR.HRSHybrid.TreeTests
