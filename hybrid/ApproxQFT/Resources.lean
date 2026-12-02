import ApproxQFT.Plan
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel

namespace ArithmeticAQFT

open Shor

/-- Price the middle program as emitted. Macro resources come from the caller's chosen model. -/
def planResourcesWith (M : LowGateResourceModel) (middle : MiddleEmitter)
    (perm : Reg → ℕ → LowGate) {r : Reg} : QFTPlan r → GateResources
  | .empty .. => {}
  | .singleton .. => { h := 1 }
  | .split r _ right pairs left =>
      (planResourcesWith M middle perm right).seq ((LowGate.resources M (middle r pairs)).seq
        ((planResourcesWith M middle perm left).seq (LowGate.resources M (perm r (regSize r / 2)))))

def planResources (M : LowGateResourceModel) {r : Reg} (p : QFTPlan r) : GateResources :=
  planResourcesWith M directMiddle .RadixReverse p

/-- Multiplicity at a rational π-angle is its explicit signed Phase instruction count.
Zero coefficients remain observations. Macros contribute no syntactic Phase leaves. -/
def phaseHistogram (g : LowGate) (inverse : Bool := false) : Multiset Angle :=
  match g with
  | .seq u v => phaseHistogram u inverse + phaseHistogram v inverse
  | .adj u => phaseHistogram u (!inverse)
  | .Phase _ θ => {if inverse then -θ else θ}
  | _ => 0

/-- Separate multiset of logical controlled-phase angles at retained pairs. -/
def logicalCPHistogram {r : Reg} : QFTPlan r → Multiset Angle
  | .empty .. | .singleton .. => 0
  | .split _ _ right pairs left =>
      logicalCPHistogram right + ↑(pairs.map CrossPair.angle) + logicalCPHistogram left

def phaseOccurrences (g : LowGate) := (phaseHistogram g).card

def distinctPhaseAngles (g : LowGate) := (phaseHistogram g).toFinset.card

/-- The pinned ForShor macro price for the block permutation. -/
def upstreamAbstractModel (P : ShorLoweringPolicy) := P.resourceModel

/-- Fixed-wire block rotation price for a legal split, expressed in CNOTs.
This is a resource convention on the abstract radix instruction. -/
def fixedWireBlockSwapPrice (r : Reg) (a : ℕ) : GateResources :=
  { cnot := 3 * (regSize r - Nat.gcd (regSize r) a) }

def fixedWireBlockSwapModel (P : ShorLoweringPolicy) : LowGateResourceModel :=
  { P.resourceModel with radixReverse := fixedWireBlockSwapPrice }

def upstreamAbstractReport (P : ShorLoweringPolicy) {r : Reg} (p : QFTPlan r) :=
  planResources (upstreamAbstractModel P) p

def fixedWireBlockSwapReport (P : ShorLoweringPolicy) {r : Reg} (p : QFTPlan r) :=
  planResources (fixedWireBlockSwapModel P) p

end ArithmeticAQFT
