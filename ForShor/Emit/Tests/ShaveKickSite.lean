import ForShor.ShorVerification.Implementation.AF.KickCert
import ForShor.Emit.Tests.Common

/-!
# Lane K, counterexample-first cells for P-AF16r's restated interface (small widths, `#guard`)

* `SiteRunStmt`: a macro site's stream (`siteOps`, `ρ = 1`) and the unsigned product's (`usingOps`), kicks exact, restore
  every wire (the transient included) and add the **unsigned** product's phase, on every input, controlled and not,
  AF-B2u and AF-B2r thresholds (mask runner).
* T2: the uncontrolled streams never name `cfg.t` (so `KLayout.tIdle` changes no gate).

Negative controls: the signed phase is not what a site adds; the controlled stream does name `t`.
-/
namespace Shor.AF.KickSite.Tests
open Shor Shor.AF Shor.AF.KickForm Shor.AF.KickLower

def P : ShorLoweringPolicy := Emit.Tests.smallPolicy
def st (n : ℕ) : ℕ → Bool := fun q => n.testBit q
def agree (a b : ℕ → Bool) (top : ℕ) : Bool := (List.range top).all fun q => a q == b q

/-- x = [0, wx), z = [wx, wx+wz), ctrl = 14, t = 15. -/
def siteOK (rho : ℚ) (wx wz : ℕ) (ctrl : Option ℕ) (phi : Angle) (mstar : ℕ) (useSite : Bool) (exact : Bool) : Bool :=
  let x := Reg.interval 0 wx
  let z := Reg.interval wx wz
  let cfg : Cfg := { mstar := mstar, t := 15 }
  let ops := if useSite then siteOps P .bands cfg rho ctrl phi x z else usingOps P .bands cfg ctrl phi x z
  (List.range (2 ^ (wx + wz))).all fun n =>
    [false, true].all fun cb =>
      let n' := if cb then n ||| (1 <<< 14) else n
      let s := st n'
      let r := KickForm.runOn (fun m q => m.testBit q) (fun q m => m ^^^ (1 <<< q)) ops n'
      let want := if ctrl.all s then phi * KickForm.valOn x false s * KickForm.valOn z false s else 0
      r.1 == n' && (if exact then r.2 == want else (r.2 - want) == 0)

#guard siteOK 1 3 2 none (3/7) (2^30) true true
#guard siteOK 1 3 2 (some 14) (3/7) (2^30) true true
#guard siteOK 1 2 3 (some 14) (5/11) 2 true true
#guard siteOK 1 5 2 (some 14) (5/11) 2 true true
#guard siteOK 1 6 2 none (1/3) 3 true true
#guard siteOK 1 4 4 (some 14) (1/3) (2^30) true true
#guard siteOK 1 3 2 none (3/7) (2^30) false true
#guard siteOK 1 4 3 (some 14) (3/7) 2 false true
#guard siteOK 1 5 3 (some 14) (2/9) 3 false true
-- negative control: the signed phase is not what an unsigned site adds
#guard !((List.range 32).all fun n =>
  let x := Reg.interval 0 3; let z := Reg.interval 3 2; let s := st n
  (KickForm.runOn (fun m q => m.testBit q) (fun q m => m ^^^ (1 <<< q)) (siteOps P .bands { mstar := 2^30, t := 15 } 1 none (3/7) x z) n).2 ==
    (3/7) * KickForm.valOn x true s * KickForm.valOn z true s)

/-- Uncontrolled streams do not name `cfg.t` (indices 98, 99 outside every operand). -/
def tIndep (wx wz : ℕ) (mstar : ℕ) : Bool :=
  let x := Reg.interval 0 wx
  let z := Reg.interval wx wz
  let a : Cfg := { mstar := mstar, t := 98 }
  let b : Cfg := { mstar := mstar, t := 99 }
  let qs (l : List KOp) := l.map KOp.qubits
  let pa := prodOps P .bands a none (3/7) (ExtReg.ofReg x) (ExtReg.ofReg z)
  let pb := prodOps P .bands b none (3/7) (ExtReg.ofReg x) (ExtReg.ofReg z)
  let sa := siteOps P .bands a 1 none (3/7) x z
  let sb := siteOps P .bands b 1 none (3/7) x z
  let ua := usingOps P .bands a none (3/7) x z
  let ub := usingOps P .bands b none (3/7) x z
  qs pa == qs pb && qs sa == qs sb && qs ua == qs ub &&
  !((pa ++ sa ++ ua).any fun o => o.qubits.contains 98) && !((pb ++ sb ++ ub).any fun o => o.qubits.contains 99)
#guard tIndep 3 2 (2^30)
#guard tIndep 5 4 2
#guard tIndep 8 7 3
#guard tIndep 12 5 4
-- negative control: the controlled stream does name t
#guard (siteOps P .bands { mstar := 2^30, t := 15 } 1 (some 14) (3/7) (Reg.interval 0 3) (Reg.interval 3 2)).any
  fun o => o.qubits.contains 15
end Shor.AF.KickSite.Tests
