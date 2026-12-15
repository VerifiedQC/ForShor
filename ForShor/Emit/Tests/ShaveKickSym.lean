import ForShor.Emit.Reflect.AFKickSymbolic
import ForShor.Emit.Tests.Common
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# K3 cells: the symbolic `kick_ir` against the lowering, op by op (printed vs lowered)

The document (`Reflect/AFKickSymbolic.lean`, one body per band and threshold) is instantiated at many width pairs, both
flavours, four policies and three thresholds, and compared op by op with `AF.KickLower.prodOps` (the lowered kick
stream, every child expanded). This also checks the closed form of the deferred coefficients (`gammaSym`) against
`realise`'s accumulator. Negative controls: a wrong threshold, a wrong angle.
-/

namespace Shor.KSym.Tests

open Shor Shor.AF Shor.AF.KickForm Shor.AF.KickLower PolicySubmission.Policies Shor.Emit.Tests

def kopEq : KOp → KOp → Bool
  | .cnot a b, .cnot c d => a == c && b == d
  | .tof a b t, .tof c d u => a == c && b == d && t == u
  | .kick q θ, .kick r φ => q == r && θ == φ
  | .kreg Q s c, .kreg R t d => Q == R && s == t && c == d
  | _, _ => false

def listEq : List KOp → List KOp → Bool
  | [], [] => true
  | a :: as, b :: bs => kopEq a b && listEq as bs
  | _, _ => false

def k2P : ShorLoweringPolicy := smallPolicy
def k3P : ShorLoweringPolicy := standardPolicy 3 (by decide)
def twoBand : ShorLoweringPolicy where
  bands := [⟨6, (standardLoweringSetup 3 (by decide)).table⟩, ⟨3, (standardLoweringSetup 2 (by decide)).table⟩]
  sorted := by decide
def afLow : ShorLoweringPolicy where
  bands := [⟨16, AfPp2048.t0.table⟩, ⟨9, AfPp2048.t1.table⟩, ⟨4, AfPp2048.t2.table⟩]
  sorted := by decide

def lowered (P : ShorLoweringPolicy) (mstar : ℕ) (c : Bool) (wx wz : ℕ) (phi : Angle) : List KOp :=
  prodOps P .bands { mstar := mstar, t := wx + wz + 1 } (if c then some (wx + wz) else none) phi
    (ExtReg.ofReg (Reg.interval 0 wx)) (ExtReg.ofReg (Reg.interval wx wz))

def agrees (P : ShorLoweringPolicy) (mstar : ℕ) (c : Bool) (wx wz : ℕ) : Bool :=
  match KSym.instantiateK P mstar c wx wz (3 / 7) with
  | .ok ops => listEq ops (lowered P mstar c wx wz (3 / 7)) && !ops.isEmpty
  | .error _ => false

def pairs (P : ShorLoweringPolicy) : List (ℕ × ℕ) :=
  if P.bands.length = 1 then [(1, 2), (2, 2), (3, 3), (4, 4), (5, 3), (3, 7), (6, 6), (8, 8), (9, 7)]
  else [(4, 4), (5, 7), (7, 6), (9, 9), (12, 9), (16, 16), (17, 19)]

#guard [bigMstar, 2, 5].all fun ms => [false, true].all fun c => (pairs k2P).all fun p => agrees k2P ms c p.1 p.2
#guard [bigMstar, 3].all fun ms => [false, true].all fun c => [(3, 3), (6, 6), (7, 5), (9, 9)].all fun p =>
  agrees k3P ms c p.1 p.2
#guard [bigMstar, 2].all fun ms => [false, true].all fun c => (pairs twoBand).all fun p => agrees twoBand ms c p.1 p.2
#guard [bigMstar, 4].all fun ms => [false, true].all fun c => [(4, 4), (9, 9), (16, 16), (17, 19)].all fun p =>
  agrees afLow ms c p.1 p.2

-- trees (every node shaved, a leaf, `bands` below)
def loweredT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar : ℕ) (c : Bool) (wx wz : ℕ) : List KOp :=
  prodOps P t { mstar := mstar, t := wx + wz + 1 } (if c then some (wx + wz) else none) (3 / 7)
    (ExtReg.ofReg (Reg.interval 0 wx)) (ExtReg.ofReg (Reg.interval wx wz))
def agreesT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar : ℕ) (c : Bool) (wx wz : ℕ) : Bool :=
  match KSym.instantiateK P mstar c wx wz (3 / 7) t with
  | .ok ops => listEq ops (loweredT P t mstar c wx wz) && !ops.isEmpty
  | .error _ => false
def tr2 : ShorLoweringTree := .node 0 3 fun _ => .node 0 3 fun _ => .leaf
def tr3 : ShorLoweringTree := .node 0 3 fun i => if i.val = 1 then .bands else .leaf
#guard [tr2, tr3, .leaf].all fun t => [bigMstar, 2].all fun ms => [false, true].all fun c =>
  [(4, 4), (8, 8), (9, 7)].all fun p => agreesT k2P t ms c p.1 p.2

-- the J5 square+strip site (`kick_using`, `ρ = 1`) against `KickLower.siteOps`, unsigned operands, both flavours
def usingAgrees (P : ShorLoweringPolicy) (mstar : ℕ) (c : Bool) (wx wz : ℕ) : Bool :=
  let ops := siteOps P .bands { mstar := mstar, t := wx + wz + 1 } 1 (if c then some (wx + wz) else none) (3 / 7)
    (Reg.interval 0 wx) (Reg.interval wx wz)
  match KSym.instantiateUsingK P mstar c wx wz (3 / 7) with
  | .ok k => listEq k ops && !ops.isEmpty
  | .error _ => false
#guard [bigMstar, 3].all fun ms => [false, true].all fun c =>
  [(4, 4), (7, 3), (3, 9), (13, 4), (9, 9)].all fun p => usingAgrees k2P ms c p.1 p.2 && usingAgrees afLow ms c p.1 p.2

-- negative controls: the document at a different threshold, or the lowering at a different angle, disagrees
#guard !(match KSym.instantiateK k2P 2 false 8 8 (3 / 7) with
  | .ok ops => listEq ops (lowered k2P 5 false 8 8 (3 / 7)) | .error _ => true)
#guard !(match KSym.instantiateK k2P 2 false 8 8 (3 / 7) with
  | .ok ops => listEq ops (lowered k2P 2 false 8 8 (1 / 3)) | .error _ => true)

-- the document's size does not grow with the widths
#guard (KSym.docK AfPp2048.policy.policy 13).templates.length < 200

end Shor.KSym.Tests
