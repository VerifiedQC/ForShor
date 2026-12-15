import ForShor.ShorVerification.Implementation.AF.KickCert
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# K5 cells: the product-level statements on small cases (counterexample-first, before staging)

* `PPKickPeakStmt`: the peak walk of the lowered product (AF-B2u, AF-B2r) at small widths is the bound, attained.
* the ledger mode: `ledgerUnits` of the ledger circuit is `2^W · boundG / 2`, the units `ProdApproxStmt` charges.
* `ProdApproxStmt`'s phase gap: `π · circDist(rounded, exact) ≤ π · boundG` per input (the bit-level shadow).
-/

namespace Shor.AF.KickCert.Tests

open Shor Shor.AF Shor.AF.KickForm Shor.AF.KickLower

def T2 := (standardLoweringSetup 2 (by decide)).table
def P2 : ShorLoweringPolicy := ShorLoweringPolicy.constPolicy T2

def peakCase (f : Form) (p : KParams) (wx wz : ℕ) : ℕ × ℕ :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let cw := match f with | .b2r _ => p.W | _ => p.W - 3
  let carW := match f with | .b2r _ => p.W - 2 | _ => p.W - 3
  let lay := KLayout.above (wx + wz) cw carW none
  let g := lowerPhaseProductK P2 .bands (f.realisation p lay) (f.config p lay.t) (3 / 7) x z
  (g.peakQubitsFor P2.negation (regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat),
    wx + wz + lay.cat.width + lay.car.width)

#guard [(4, 4), (6, 5), (8, 8)].all fun w => [Form.b2u, .b2r 2, .b2r 0].all fun f =>
  let r := peakCase f { W := 6, g := 1 } w.1 w.2
  r.1 == r.2

def ledgerCase (f : Form) (p : KParams) (wx wz : ℕ) : Bool :=
  let ops := prodOps P2 .bands (f.config p 0) none (3 / 7) (ExtReg.ofReg (Reg.interval 0 wx))
    (ExtReg.ofReg (Reg.interval wx wz))
  ledgerUnits (opsLow (.ledger p) ops) * 2 / 2 ^ p.W == boundG p.W p.G ops && 0 < boundG p.W p.G ops

#guard [Form.b2u, .b2r 2].all fun f => ledgerCase f { W := 8, g := 2 } 6 5 && ledgerCase f { W := 6, g := 0 } 4 4

end Shor.AF.KickCert.Tests
