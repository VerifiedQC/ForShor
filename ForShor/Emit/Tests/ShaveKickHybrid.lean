import ForShor.Extensions.HRSHybrid.ShaveKick
import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify

/-!
# K1 hybrid cells (small instance `a = 2`, `N = 15`)

* **R3**: with every scope off, `afCoreAtK` is the printed AF core `ShaveCert.afCoreAt` gate by gate (two policies,
  two multipliers, the control set and not).
* **K-on**: kicked, the core differs, and its new qubits lie above the layout (catalyst, carries, the fresh `t`).
-/

namespace Shor.IR.HRSHybrid.ShaveKick.Tests

open Shor Shor.AF Shor.AF.KickLower Shor.AF.KickBoards Shor.IR.HRSHybrid.ShaveKick Shor.Emit.Tests

def off : KScopes := fun _ => none
def allU : KScopes := fun _ => some .b2u
def allR : KScopes := fun _ => some (.b2r 0)
def p6 : KParams := { W := 6, g := 1 }

def ctrl0 (P : ShorLoweringPolicy) : ℕ :=
  PhaseProductLowerer.Reference.referenceControl (PhaseProductLowerer.ofPolicyShaved P) smallInst 2

#guard [2, 4].all fun c =>
  Reflect.lowGateAgrees (afCoreAtK smallPolicy off p6 smallInst 2 c (ctrl0 smallPolicy))
    (ShaveCert.afCoreAt smallPolicy smallInst 2 c (ctrl0 smallPolicy)) &&
  Reflect.lowGateAgrees (afCoreAtK (standardPolicy 3 (by decide)) off p6 smallInst 2 c (ctrl0 smallPolicy))
    (ShaveCert.afCoreAt (standardPolicy 3 (by decide)) smallInst 2 c (ctrl0 smallPolicy))

def qubitsOf : LowGate → List ℕ
  | .H q | .X q | .Phase q _ => [q]
  | .CNOT a b => [a, b]
  | .Toffoli a b c => [a, b, c]
  | _ => []

def kickOnOK (σ : KScopes) : Bool :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved smallPolicy)
    smallInst 2
  let top := layoutTop RL
  let k := flat (afCoreAtK smallPolicy σ p6 smallInst 2 2 (ctrl0 smallPolicy))
  let o := flat (afCoreAtK smallPolicy off p6 smallInst 2 2 (ctrl0 smallPolicy))
  k.length != o.length && (k.flatMap qubitsOf).any (top ≤ ·) &&
    (k.flatMap qubitsOf).all (· < top + 2 * p6.W + 1) &&
    -- the fresh transient (one past the carries) is used: the roots R1, R5 are controlled
    (k.flatMap qubitsOf).contains ((hybridRun smallPolicy σ p6 smallInst 2).lay.t)

#guard kickOnOK allU && kickOnOK allR

end Shor.IR.HRSHybrid.ShaveKick.Tests
