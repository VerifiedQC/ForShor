import ForShor.ShorVerification.Submission.ShaveKickTreeCert
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.Emit.Tests.Common

/-!
# Cells: the tree boards in kick form with every scope off are the printed tree circuits, gate by gate

`j5TreeSemiclassicalK P t (σ ≡ none)` against `ReferenceAF.j5TreeSemiclassical P t`, and `afTreeCoreAtK P t (σ ≡ none)`
against `ShaveCert.afTreeCoreAt P t` (the tree hybrid's core, so its measured and coherent circuits too), at the small
instance (`N = 15`), two trees and two policies. Negative control: a kicked core differs from the printed one.
-/

namespace Shor.AF.KickTree.Tests

open Shor Shor.AF Shor.AF.KickLower Shor.AF.KickBoards Shor.Emit.Tests IR.HRSHybrid.ShaveKick

def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => Reflect.lowGateAgrees a b
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

def off : KScopes := fun _ => none
def allU : KScopes := fun _ => some .b2u
def p6 : KParams := { W := 6, g := 1 }
def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]

def j5ok (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Bool :=
  agreesM (j5TreeSemiclassicalK P t off p6 smallInst 2) (PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical P t smallInst 2)

def coreOk (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) : Bool :=
  let ctrl := PhaseProductLowerer.Reference.referenceControl (PhaseProductLowerer.ofTreeShaved P t) smallInst 2
  Reflect.lowGateAgrees (afTreeCoreAtK P t σ p6 smallInst 2 2 ctrl) (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t smallInst 2 2 ctrl)

#guard j5ok smallPolicy tK2 && j5ok smallPolicy tLeafy && j5ok (standardPolicy 3 (by decide)) tK2
#guard coreOk smallPolicy tK2 off && coreOk smallPolicy tLeafy off && coreOk (standardPolicy 3 (by decide)) tK2 off
-- negative control
#guard !coreOk smallPolicy tK2 allU

end Shor.AF.KickTree.Tests
