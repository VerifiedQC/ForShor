import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.ShorVerification.Implementation.AF.KickCensus
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# K1 cells: the kick-form lowering at small widths (`CONSTRUCTION.md` §4)

* **E1 / E2** (`Realisation.exact`): on every basis input the lowered product restores every wire (the transient
  included) and adds `φ · sval x · sval z` (controlled: when the control is set), mod 2. Policies: the constant
  Karatsuba and Toom-3 tables, both bands-mode and as trees; widths where the root shaves and children recurse.
* **G1** (`Realisation.gadget`): the same circuit with the P-AF11 gadgets on a catalyst modelled exactly (every
  catalyst basis value a lane): carries clean, and `ph + 2(k' − k)/2^W ≡ runRounded` (mod 2), with the per-register
  guard. AF-B2u on the low `W − 3` catalyst qubits, AF-B2r on `W`.
* **N1**: negative controls (wrong angle; a leaf-only lowering compared against the node's stream).
-/

namespace Shor.AF.KickLower.Tests

open Shor Shor.AF Shor.AF.KickForm Shor.AF.KickLower

def T2 := (standardLoweringSetup 2 (by decide)).table
def T3 := (standardLoweringSetup 3 (by decide)).table
def P2 : ShorLoweringPolicy := ShorLoweringPolicy.constPolicy T2
def P3 : ShorLoweringPolicy := ShorLoweringPolicy.constPolicy T3

def svalM (x : ExtReg) (v : ℕ) : ℤ := sval x (fun q => v.testBit q)

def mod2 (a : ℚ) : ℚ := a - 2 * ((⌊a / 2⌋ : ℤ) : ℚ)

/-- E1: `x = [0, wx)`, `z = [wx, wx + wz)`, control `wx + wz`, transient `wx + wz + 1`; every input. -/
def exactOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar wx wz : ℕ) (controlled : Bool) (phi : ℚ) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let c := wx + wz
  let cfg : Cfg := { mstar := mstar, t := wx + wz + 1 }
  let g := if controlled then lowerCPhaseProductK P t .exact cfg c phi x z else lowerPhaseProductK P t .exact cfg phi x z
  (List.range (2 ^ (wx + wz + 1))).all fun v =>
    let r := simL g (v, 0, true)
    let want : ℚ := if controlled && !v.testBit c then 0 else phi * (svalM x v : ℚ) * (svalM z v : ℚ)
    r.2.2 && r.1 == v && mod2 r.2.1 == mod2 want

def tr2 : ShorLoweringTree := .node 0 3 fun _ => .node 0 3 fun _ => .leaf

-- The root shaves at these widths (children recurse): checked first.
#guard (pick P2 .bands (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4))).isSome
#guard (pick P2 tr2 (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4))).isSome
#guard (pick P3 .bands (ExtReg.ofReg (Reg.interval 0 3)) (ExtReg.ofReg (Reg.interval 3 4))).isSome

#guard [bigMstar, 2, 1].all fun ms => [false, true].all fun cc =>
  exactOK P2 .bands ms 4 4 cc (3 / 7) && exactOK P2 tr2 ms 4 4 cc (5 / 11)
#guard [bigMstar, 2].all fun ms => [false, true].all fun cc =>
  exactOK P2 .bands ms 5 3 cc (3 / 7) && exactOK P3 .bands ms 3 4 cc (1 / 3)
#guard [bigMstar, 2].all fun ms => exactOK P2 .leaf ms 3 3 true (3 / 7)

-- N1: a wrong claimed angle is refused.
#guard !(exactOK P2 .bands 2 4 4 false (3 / 7) &&
  (let x := ExtReg.ofReg (Reg.interval 0 4); let z := ExtReg.ofReg (Reg.interval 4 4)
   (List.range 256).all fun v =>
     mod2 (simL (lowerPhaseProductK P2 .bands .exact { mstar := 2, t := 9 } (3 / 7) x z) (v, 0, true)).2.1 ==
       mod2 (3 / 8 * (svalM x v : ℚ) * (svalM z v : ℚ))))

/-! ## G1: the gadgets on an exactly modelled catalyst -/

def maskGet (m : ℕ) (q : ℕ) : Bool := m.testBit q
def maskFlip (q m : ℕ) : ℕ := m ^^^ (1 <<< q)

/-- `runRounded` with the per-register guard `G(m, s)` (lemma O-3's form). -/
def runRoundedG (p : KParams) (ops : List KOp) (v : ℕ) : ℚ :=
  (ops.foldl (stepOn maskGet maskFlip (fun θ => 2 * roundTurn p.W (θ / 2))
    fun Q sg coef zv =>
      let G := p.G Q.length sg
      2 * Kick.realisedTurns zv (Kick.rowsOfK (Kick.kConst (coef / 2) p.W G) p.W G) p.W G) (v, 0)).2

-- E0 (the bridge at bit level): the expanded stream, kicks exact (`KickForm.runOn`), restores the wires and adds the
-- product's phase; every input.
def streamOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar wx wz : ℕ) (controlled : Bool) (phi : ℚ) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let c := wx + wz
  let ops := prodOps P t { mstar := mstar, t := wx + wz + 1 } (if controlled then some c else none) phi x z
  (List.range (2 ^ (wx + wz + 1))).all fun v =>
    let r := runOn maskGet maskFlip ops v
    r.1 == v && r.2 == (if controlled && !v.testBit c then 0 else phi * (svalM x v : ℚ) * (svalM z v : ℚ))

#guard [bigMstar, 2].all fun ms => [false, true].all fun cc =>
  streamOK P2 .bands ms 4 4 cc (3 / 7) && streamOK P2 tr2 ms 4 4 cc (3 / 7) && streamOK P3 .bands ms 3 4 cc (1 / 3)

/-- G1. Lanes: inputs `v` on `[0, n + 1)` (control `n`), transient `n + 1`, catalyst `[n + 2, n + 2 + cw)` holding `k`,
carries above. Pass: every non-catalyst wire restored, carries clean, and `ph + 2(k' − k)/2^W ≡ runRoundedG` (mod 2). -/
def gadgetOK (P : ShorLoweringPolicy) (f : Form) (p : KParams) (wx wz : ℕ) (controlled : Bool) (phi : ℚ)
    (kSample : List ℕ) : Bool :=
  let n := wx + wz
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let tq := n + 1
  let cw := match f with | .b2r _ => p.W | _ => p.W - 3
  let base := n + 2
  let lay := KLayout.above base cw (p.W - 2) (some tq)
  let cfg := f.config p tq
  let ops := prodOps P .bands cfg (if controlled then some n else none) phi x z
  let g := opsLow (f.realisation p lay) ops
  (List.range (2 ^ (n + 1))).all fun v => kSample.all fun k =>
    let res := simL g (v + 2 ^ base * k, 0, true)
    let k' := (res.1 / 2 ^ base) % 2 ^ cw
    res.2.2 && res.1 % 2 ^ base == v && res.1 / 2 ^ (base + cw) == 0 &&
      mod2 (res.2.1 + 2 * ((k' : ℚ) - k) / 2 ^ p.W) == mod2 (runRoundedG p ops v)

def pW6 : KParams := { W := 6, g := 0 }
def pW7 : KParams := { W := 7, g := 1 }

#guard gadgetOK P2 .b2u pW6 4 4 false (3 / 7) [0, 1, 5, 7]
#guard gadgetOK P2 (.b2r 2) pW6 4 4 false (3 / 7) [0, 13, 37, 63]
#guard gadgetOK P2 (.b2r 3) pW7 4 4 true (5 / 11) [0, 77, 127]
#guard gadgetOK P2 .b2u pW7 4 4 true (5 / 11) [3, 15]
-- N1: an off-by-one catalyst (the gadget's phase read against `k' − k − 1`) is refused.
def offByOne : Bool :=
  let ops := prodOps P2 .bands { mstar := 2, t := 9 } none (3 / 7) (ExtReg.ofReg (Reg.interval 0 4))
    (ExtReg.ofReg (Reg.interval 4 4))
  let g := opsLow (Form.realisation pW6 (KLayout.above 10 6 4 (some 9)) (.b2r 2)) ops
  (List.range 256).all fun v =>
    let res : ℕ × ℚ × Bool := simL g (v, 0, true)
    let k' : ℕ := (res.1 / 2 ^ 10) % 2 ^ 6
    mod2 (res.2.1 + 2 * ((k' : ℚ) - 1) / 2 ^ 6) == mod2 (runRoundedG pW6 ops v)
#guard !offByOne

-- AF-B3: the exact realisation of the b3 form is its circuit (every site one rotation).
def b3OK : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 4)
  let z := ExtReg.ofReg (Reg.interval 4 4)
  let g := opsLow (Form.realisation pW6 (KLayout.above 10 0 0 none) .b3)
    (prodOps P2 .bands (Form.config pW6 9 .b3) none (3 / 7) x z)
  (List.range 256).all fun v =>
    let r := simL g (v, 0, true)
    r.1 == v && mod2 r.2.1 == mod2 (3 / 7 * (svalM x v : ℚ) * (svalM z v : ℚ))
#guard b3OK

-- The automatic threshold is a width, not `0`.
#guard Form.mstar { W := 31, g := 3 } (.b2r 0) != 0

/-! ## C1: the width-only census is the census of the lowered stream -/

def censusOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar wx wz : ℕ) (controlled : Bool) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let tq := wx + wz + 1
  let ops := prodOps P t { mstar := mstar, t := tq } (if controlled then some (wx + wz) else none) (3 / 7) x z
  let a := KRec.census P t mstar controlled wx wz
  let b := KRec.streamCensus tq ops
  a.site == b.site && a.ands == b.ands && a.cnot == b.cnot && a.tof == b.tof &&
    a.reg.all (fun e => b.reg.contains e) && b.reg.all (fun e => a.reg.contains e)

#guard [bigMstar, 2, 3, 5].all fun ms => [false, true].all fun cc =>
  [(4, 4), (5, 3), (6, 6), (8, 5), (9, 9), (12, 7)].all fun w =>
    censusOK P2 .bands ms w.1 w.2 cc && censusOK P3 .bands ms w.1 w.2 cc && censusOK P2 tr2 ms w.1 w.2 cc

-- With no batching and no control the sites are one per bilinear term of the AF census's merged currency: a
-- negative control on the census itself (a different threshold changes it).
#guard KRec.census P2 .bands 2 false 9 9 != KRec.census P2 .bands bigMstar false 9 9

end Shor.AF.KickLower.Tests
