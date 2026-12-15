import ForShor.ShorVerification.Submission.ShaveKickBoards
import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify

/-!
# K1 board cells (the J5 board in kick form, small instance `a = 2`, `N = 15`)

* **R2**: with every scope off, `j5SemiclassicalK` is the printed semiclassical J5 circuit
  (`ReferenceAF.j5Semiclassical`) gate by gate, measurements and record slots included.
* **S1**: every macro site and every QFT of the J5 gate is classified, and the scopes met are exactly Steps 1, 2,
  4, 5 and the work / data / scratch families (the semiclassical readout has no exponent QFT).
* **K-on**: with every scope kicked (AF-B2u, AF-B2r, mixed) the circuit differs from the plain one, adds only
  `H`, `X`, `CNOT`, `Toffoli`, `Phase` gates (the other gates, the constant arithmetic's, are the plain circuit's), and touches the catalyst and carries only
  above the layout.
-/

namespace Shor.AF.KickBoards.Tests

open Shor Shor.AF Shor.AF.KickLower Shor.AF.KickBoards PhaseProductLowerer Shor.Emit.Tests

def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => Reflect.lowGateAgrees a b
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

def off : KScopes := fun _ => none
def allU : KScopes := fun _ => some .b2u
def allR : KScopes := fun _ => some (.b2r 0)
def mixed : KScopes := fun s => match s with
  | .step1 | .step5 => some (.b2r 3) | .qftWork => some (.b2r 0) | .step2 => some .b2u | _ => none
def p6 : KParams := { W := 6, g := 1 }

#guard agreesM (j5SemiclassicalK smallPolicy off p6 smallInst 2) (ReferenceAF.j5Semiclassical smallPolicy smallInst 2)
#guard agreesM (j5SemiclassicalK (standardPolicy 3 (by decide)) off p6 smallInst 2)
  (ReferenceAF.j5Semiclassical (standardPolicy 3 (by decide)) smallInst 2)

def tr2 : ShorLoweringTree := .node 0 3 fun _ => .node 0 3 fun _ => .leaf

-- R2 (tree): every scope off = the printed tree J5 circuit.
#guard [ShorLoweringTree.bands, .leaf, tr2].all fun t =>
  agreesM (j5TreeSemiclassicalK smallPolicy t off p6 smallInst 2) (ReferenceAF.j5TreeSemiclassical smallPolicy t smallInst 2)

/-- The scopes the classifier assigns, walking the gate as `lowerGateK` does. -/
def scopesOf (cls : Classifier) : Gate → List (Option KScope)
  | .seq U V =>
      match macroArgs? (.seq U V) with
      | some (c, _, x, z) => [cls.site c x z]
      | none => scopesOf cls U ++ scopesOf cls V
  | .adj U => scopesOf cls U
  | .QFT r => [cls.qft r]
  | _ => []

def scopesOfM (cls : Classifier) : MGate → List (Option KScope)
  | .unitary g => scopesOf cls g
  | .seq a b => scopesOfM cls a ++ scopesOfM cls b
  | _ => []

def j5Scopes (P : ShorLoweringPolicy) : List (Option KScope) :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) smallInst 2
  scopesOfM (j5Classifier RL) (ReferenceAF.j5SemiclassicalGate P smallInst 2)

#guard (j5Scopes smallPolicy).all Option.isSome
#guard [KScope.step1, .step2, .step4, .step5, .qftWork, .qftData, .qftScratch].all fun s =>
  (j5Scopes smallPolicy).contains (some s)
#guard !(j5Scopes smallPolicy).contains (some .qftExponent)

/-- The flat unitary gates of an `MLowGate`. -/
def flatM : MLowGate → List LowGate
  | .unitary g => flat g
  | .seq a b => flatM a ++ flatM b
  | _ => []

def vocabOK (g : LowGate) : Bool :=
  match g with
  | .H _ | .X _ | .CNOT _ _ | .Toffoli _ _ _ | .Phase _ _ => true
  | .zeroExtend .. | .zeroDealloc .. | .RadixReverse .. | .adj _ => true
  | _ => false

def qubitsOf : LowGate → List ℕ
  | .H q | .X q | .Phase q _ => [q]
  | .CNOT a b => [a, b]
  | .Toffoli a b c => [a, b, c]
  | _ => []

def kickOnOK (σ : KScopes) : Bool :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved smallPolicy) smallInst 2
  let top := layoutTop RL
  let k := flatM (j5SemiclassicalK smallPolicy σ p6 smallInst 2)
  let o := flatM (j5SemiclassicalK smallPolicy off p6 smallInst 2)
  k.length != o.length &&
    (k.filter fun g => !vocabOK g).length == (o.filter fun g => !vocabOK g).length &&
    (k.flatMap qubitsOf).any (top ≤ ·) && (k.flatMap qubitsOf).all (· < top + 2 * p6.W)

#guard kickOnOK allU && kickOnOK allR && kickOnOK mixed

end Shor.AF.KickBoards.Tests
