import ForShor.Emit.Reflect.AFKickDoc
import ForShor.ShorVerification.Implementation.Reference.Standard.Main
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# K3 cells: the `shave_kick` block

* **A1**: the printed `kick_ir` (extracted-flat) read back is the lowered stream, op by op (small widths, every
  form, controlled and not).
* **A3**: the printed census is `KRec.census` and its parameters are `ppKick`'s; at 2048 on `AfPp2048` the figures
  are printed (`#eval`) for the K4 cross-check.
-/

namespace Shor.AF.KickDoc.Tests

open Lean Shor Shor.AF Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickDoc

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

def T2 := (standardLoweringSetup 2 (by decide)).table
def P2 : ShorLoweringPolicy := ShorLoweringPolicy.constPolicy T2

def a1 (mstar wx wz : ℕ) (ctrl : Bool) : Bool :=
  let ops := prodOps P2 .bands { mstar := mstar, t := wx + wz + 1 } (if ctrl then some (wx + wz) else none) (3 / 7)
    (ExtReg.ofReg (Reg.interval 0 wx)) (ExtReg.ofReg (Reg.interval wx wz))
  match readKickIr (Json.parse ((kickIrFlat ops).compress) |>.toOption |>.getD Json.null) with
  | some back => listEq back ops && !ops.isEmpty
  | none => false

#guard [bigMstar, 2, 3].all fun ms => [false, true].all fun c => a1 ms 4 4 c && a1 ms 6 5 c

-- A negative control: a perturbed stream does not read back equal.
def perturbed : Bool :=
  let ops := prodOps P2 .bands { mstar := 2, t := 9 } none (3 / 7) (ExtReg.ofReg (Reg.interval 0 4))
    (ExtReg.ofReg (Reg.interval 4 4))
  listEq ops (ops.drop 1)
#guard !perturbed

def AFP := PolicySubmission.Policies.AfPp2048.policy.policy
def c25 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

def ratF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

def showK (k : Option PPKick) : String :=
  match k with
  | none => "none"
  | some k => s!"form={formLabel k.form} W={(k.p.map (·.W))} g={(k.p.map (·.g))} mstar={k.mstar} sites={k.census.site} regs={k.census.reg.length} tof={k.census.tof} Q={k.Q} rounding={ratF k.rounding} claim={ratF k.claim}"

-- #eval showK (ppKick AFP .bands .catalyticB2 .defaultLeaf 2048)
-- #eval showK (ppKick AFP .bands .rossSelinger .uniform 2048)
-- #eval showK (ppKick AFP .bands .rossSelinger (.cma c25) 2048)
-- #eval showK (ppKick AFP .bands .rossSelinger (.cma c25 (some 13)) 2048)
-- #eval showK (ppKick AFP .bands .adaptiveB3 .defaultLeaf 2048)

-- A3 at 2048 (AfPp2048): the figures the K4 port (`shave_kick.price_pp`, lane Bpy's `test_pp_board_af_pp_2048`)
-- computes independently in Python: 1,012,907 sites, TOF 246,296, b = 31, Q 4,152; cma 25e-5 at maxLeafBits 13 and
-- automatic: W 34, g 3, Q 4,162, 18,415 sites; AF-B3 Q 4,097.
def pin (k : Option PPKick) (W g Q sites : ℕ) (ms : Option ℕ) : Bool :=
  match k with
  | some k => k.p.map (·.W) == some W && k.p.map (·.g) == some g && k.Q == Q && k.census.site == sites &&
      (ms.isNone || k.mstar == ms) && k.rounding ≤ k.claim
  | none => false
#guard pin (ppKick AFP .bands .catalyticB2 .defaultLeaf 2048) 31 0 4152 1012907 none
#guard (ppKick AFP .bands .catalyticB2 .defaultLeaf 2048).any (·.census.tof == 246296)
#guard pin (ppKick AFP .bands .rossSelinger (.cma c25 (some 13)) 2048) 34 3 4162 18415 (some 13)
#guard pin (ppKick AFP .bands .rossSelinger (.cma c25) 2048) 34 3 4162 18415 (some (mstarFor { W := 34, g := 3 }))
#guard (ppKick AFP .bands .adaptiveB3 .defaultLeaf 2048).any (·.Q == 4097)

end Shor.AF.KickDoc.Tests
