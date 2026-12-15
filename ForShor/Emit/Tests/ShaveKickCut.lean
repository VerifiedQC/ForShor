import ForShor.ShorVerification.Submission.ShaveKickCutCert
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.Emit.Tests.Common

/-!
# Cells: the cut and flag hybrids in kick form with every scope off are lane B's printed circuits, gate by gate

`afCutCoreAtLK (σ ≡ none)` against `ShaveCert.afCutCoreAtL`, and `afFlagCoreAtLK (σ ≡ none)` against
`ShaveCert.afFlagCoreAtL`: the policy board and a tree, several cut configurations (truncated, leading-bit, classic,
members), both Step 3s. Negative control: a kicked core differs.
-/

namespace Shor.AF.KickCut.Tests

open Shor Shor.AF Shor.AF.KickLower Shor.AF.KickBoards Shor.Emit.Tests IR.HRSHybrid.ShaveKick IR.HRSHybrid.ShaveCert

def off : KScopes := fun _ => none
def allU : KScopes := fun _ => some .b2u
def p6 : KParams := { W := 6, g := 1 }
def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]

def aT : _root_.Shor.HybridApproxCT where
  t1 := some (.truncated 2)
  t2 := some (.leadingBit 2)
  t5 := some (.classic 2)
  wide := some 2
  accum := some 2
def a0 : _root_.Shor.HybridApproxCT := {}

def cutOk (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Bool :=
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw smallInst 2
  Reflect.lowGateAgrees (afCutCoreAtLK P t Lw σ p6 a flag smallInst 2 2 ctrl) (afCutCoreAtL Lw a flag smallInst 2 2 ctrl)

def flagOk (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes) : Bool :=
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw smallInst 2
  Reflect.lowGateAgrees (afFlagCoreAtLK P t Lw σ p6 smallInst 2 2 ctrl) (afFlagCoreAtL Lw smallInst 2 2 ctrl)

#guard [aT, a0].all fun a => [false, true].all fun fl =>
  cutOk smallPolicy .bands (PhaseProductLowerer.ofPolicyShaved smallPolicy) off a fl &&
  cutOk smallPolicy tK2 (PhaseProductLowerer.ofTreeShaved smallPolicy tK2) off a fl
#guard flagOk smallPolicy .bands (PhaseProductLowerer.ofPolicyShaved smallPolicy) off &&
  flagOk smallPolicy tK2 (PhaseProductLowerer.ofTreeShaved smallPolicy tK2) off
-- negative controls
#guard !cutOk smallPolicy .bands (PhaseProductLowerer.ofPolicyShaved smallPolicy) allU a0 false
#guard !flagOk smallPolicy .bands (PhaseProductLowerer.ofPolicyShaved smallPolicy) allU

end Shor.AF.KickCut.Tests
