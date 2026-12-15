import ForShor.ShorVerification.Implementation.AF.KickForm
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# The AF node in kick form: the oracle's O2 / O2r checks, re-run in Lean at small widths

The O2 check: the kick-form body (`realise cfg ctrl (nodeOpsK …)`), with kicks as exact phases, on every
basis input of `x`, `z` and the control (the transient `t` starting at `0`). It must restore every wire
and `t`, and add `φ · ⟦x⟧ · ⟦z⟧` exactly (as rationals; `NodeKickStmt`). The forms are AF-B2u
(`mstar` above every width), AF-B2r (`mstar = 2`), and controlled `and` and `cnot`. Negative control:
dropping the deferred partner kicks must break it.

The O2r check: with every kick rounded at `W = 10`, the per-input error is within the ledger bound
(`RoundingStmt`).
-/

namespace Shor.AF.KickForm.Tests

open Shor Shor.AF Shor.AF.KickForm

def bitsOf (v : ℕ) : ℕ → Bool := fun q => v.testBit q

/-- The library's `runOn` / `runRoundedOn` on a bit mask (the function-state instances are quadratic). -/
def maskGet (m : ℕ) (q : ℕ) : Bool := m.testBit q
def maskFlip (q m : ℕ) : ℕ := m ^^^ (1 <<< q)
def runN (ops : List KOp) (v : ℕ) : ℕ × ℚ := runOn maskGet maskFlip ops v
def runRoundedN (W G : ℕ) (ops : List KOp) (v : ℕ) : ℚ := runRoundedOn maskGet maskFlip W G ops v

def T2 := (standardLoweringSetup 2 (by decide)).table
def T3 := (standardLoweringSetup 3 (by decide)).table

def nodeEv (T : ToomCookTable) (wx wz : ℕ) (ctrl : Option ℕ) (phi : Angle) : List Ev :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active (phaseLimbWidth x z T.k)

/-- Every input of `x`, `z` and the control, with the transient at `wx + wz + 1`. -/
def nodeCheck (cfg : Cfg) (T : ToomCookTable) (wx wz : ℕ) (controlled : Bool) : Bool :=
  let c := wx + wz
  let cfg := { cfg with t := wx + wz + 1 }
  let ctrl := if controlled then some c else none
  let phi : Angle := 3 / 7
  let ops := realise cfg ctrl (nodeEv T wx wz ctrl phi)
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  (List.range (2 ^ (wx + wz + 1))).all fun v =>
    let s := bitsOf v
    let r := runN ops v
    let want : ℚ := if controlled && !s c then 0 else phi * (sval x s : ℚ) * (sval z s : ℚ)
    r.1 == v && r.2 == want

def big : Cfg := { mstar := 1000 }
def batched : Cfg := { mstar := 2 }
def cnotForm : Cfg := { mstar := 1000, ctlAnd := false }

#guard nodeCheck big T2 4 4 false && nodeCheck batched T2 4 4 false
#guard nodeCheck big T2 4 4 true && nodeCheck batched T2 4 4 true && nodeCheck cnotForm T2 4 4 true
#guard nodeCheck big T2 3 5 false && nodeCheck batched T2 5 3 true
#guard nodeCheck big T3 3 4 false && nodeCheck batched T3 4 3 true

-- Negative control: without the flushed partner kicks the phase is wrong.
def dropFlush : List Ev → List Ev := List.filter fun e => match e with | .fl => false | _ => true
#guard !(let ops := realise big none (dropFlush (nodeEv T2 4 4 none (3 / 7)))
  (List.range (2 ^ 8)).all fun v =>
    let s := bitsOf v
    (runN ops v).2 == 3 / 7 * (sval (ExtReg.ofReg (Reg.interval 0 4)) s : ℚ) *
      (sval (ExtReg.ofReg (Reg.interval 4 4)) s : ℚ))

/-- O2r: rounding at `W = 10`, `G = 2`, every input, within the ledger bound. -/
def roundCheck (cfg : Cfg) (T : ToomCookTable) (wx wz : ℕ) : Bool :=
  let ops := realise cfg none (nodeEv T wx wz none (3 / 7))
  let sites := (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length
  let units := (ops.filterMap fun o => match o with
    | .kreg Q sg _ => some (unitsStar Q.length sg 2) | _ => none).sum
  let bound := 2 * ((sites : ℚ) / 2 + units) / 2 ^ 10
  (List.range (2 ^ (wx + wz))).all fun v =>
    circDist (runRoundedN 10 2 ops v) (runN ops v).2 ≤ bound

#guard roundCheck big T2 4 4 && roundCheck batched T2 4 4
/-- The kick-form leaf: every input, signed and unsigned operands, the CPhase grid's phase. -/
def leafCheck (cfg : Cfg) (wx wz : ℕ) (sx sz : Bool) : Bool :=
  let X := Reg.interval 0 wx
  let Z := Reg.interval wx wz
  let ops := realise cfg none (leafK (3 / 7) X Z sx sz)
  let val (R : Reg) (sg : Bool) (v : ℕ) : ℚ :=
    ((List.range R.width).map fun i => if v.testBit (qAt R.qubits i) then ((wts R.width sg).getD i 0 : ℚ) else 0).sum
  (List.range (2 ^ (wx + wz))).all fun v =>
    let r := runN ops v
    r.1 == v && r.2 == 3 / 7 * val X sx v * val Z sz v

#guard [false, true].all fun sx => [false, true].all fun sz =>
  leafCheck big 3 4 sx sz && leafCheck batched 3 4 sx sz && leafCheck batched 4 2 sx sz

-- AF-B2r really batches: the 4x4 node at `mstar = 2` has register kicks, at `mstar` above every width none.
def hasKreg (ops : List KOp) : Bool := ops.any fun o => match o with | .kreg _ _ _ => true | _ => false
#guard hasKreg (realise batched none (nodeEv T2 4 4 none (3 / 7))) &&
  !hasKreg (realise big none (nodeEv T2 4 4 none (3 / 7)))

-- The declarations' forms.
#guard formOf .catalyticB2 .defaultLeaf == some .b2u && formOf .rossSelinger .uniform == some .b2u
#guard formOf .adaptiveB3 .defaultLeaf == some .b3 && formOf .rossSelinger .defaultLeaf == none

end Shor.AF.KickForm.Tests
