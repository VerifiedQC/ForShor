import ForShor.ShorVerification.Implementation.AF.KickForm
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# Lane K, counterexample-first checks for the K5 lemmas O-1, O-2, O-3, O-7 (small widths, `#guard`)

* **O-1** (B2u catalyst of `W − 3` qubits): the site kick on the *low* `L = W − 3` qubits of the gradient
  (amplitudes `exp(−2πik/2^W)`, `k < 2^L`; the top three qubits absent) realises `exp(2πiKq/2^W)`, catalyst
  returned, carries clean. Every `K < 2^W`, `q ∈ {0,1}`, `W = 4…8`.
* **O-2** (`W − 2` carries): every register kick touches no carry beyond `W − 2`, and is exact with exactly
  `W − 2` carries (the lane check with the carry region cut to `W − 2`; anything above stays `0`).
* **O-3** (per-register guard): `runRounded` with `G(m, s) = max 0 (m − (s ? 2 : 1) − g)` stays within
  `2 (sites/2 + Σ unitsStar(m, s, G(m, s))) / 2^W` on every input of AF nodes and leaves (`W = 10`, `g ∈ 0…3`, several
  turns).
* **O-7** (controlled leaf): `realise cfg (some c) (leafK …)` restores every wire and the transient, and adds
  `[c] · a · val(X) · val(Z)`, every input, signed and unsigned operands, B2u and B2r.

Negative controls: each check is also run on a deliberately broken variant, which must fail.
-/

namespace Shor.AF.KickLemmas.Tests

open Shor Shor.AF Shor.AF.Kick Shor.AF.KickForm

/-! ## O-1: the site kick on the low `W − 3` gradient qubits -/

/-- Qubits: `q = 0`, catalyst `1 … L`, carries `L + 1 …`. Lane `(q, k)`: the catalyst holds `k < 2^L`. Pass iff the
control is unchanged, the carries end clean, and `ph + k' − k ≡ K q (mod 2^W)` (the amplitude `exp(−2πik/2^W)` of the
low-gradient lane, the 3 top gradient qubits never present). -/
def siteLowOK (W K : ℕ) : Bool :=
  let L := W - 3
  let D := 2 ^ W
  let ops := siteKickOps 0 K W (fun i => 1 + i) (fun i => L + i)
  (List.range 2).all fun qv =>
    (List.range (2 ^ L)).all fun k =>
      let r := lanes D ops (qv + 2 * k)
      let k' := (r.1 / 2) % 2 ^ L
      r.1 / 2 ^ (L + 1) == 0 && r.1 % 2 == qv && (r.2 + k' + D - k) % D == (K * qv) % D

#guard (List.range 4).all fun i => let W := 4 + i; (List.range (2 ^ W)).all (siteLowOK W)
#guard (List.range (2 ^ 8)).all (siteLowOK 8)

/-- Negative control: drop the carry-out's eighth turn; the low-gradient lane check must fail. -/
def siteLowBroken (W K : ℕ) : Bool :=
  let L := W - 3
  let D := 2 ^ W
  let ops := (siteKickOps 0 K W (fun i => 1 + i) (fun i => L + i)).filter fun o =>
    match o with | .ph q _ => q != L + L | _ => true
  (List.range 2).all fun qv => (List.range (2 ^ L)).all fun k =>
    let r := lanes D ops (qv + 2 * k)
    let k' := (r.1 / 2) % 2 ^ L
    (r.2 + k' + D - k) % D == (K * qv) % D
#guard !((List.range (2 ^ 6)).all (siteLowBroken 6))

/-! ## O-2: register kicks need `W − 2` carries -/

/-- Every qubit a gate list names. -/
def touched (ops : List KG) : List ℕ :=
  ops.flatMap fun o => match o with
    | .cnot c t => [c, t] | .tof a b t => [a, b, t] | .x q => [q] | .z q => [q] | .cz a b => [a, b]
    | .ph q _ => [q]

def realisedUnits (v : ℤ) (rows : List (ℕ × ℤ)) (W G : ℕ) : ℕ :=
  let tot : ℤ := rows.foldl (fun acc r =>
    let s : ℤ := (r.1 : ℤ) - G
    acc + r.2 * (if 0 ≤ s then v * 2 ^ s.toNat else v / 2 ^ (-s).toNat)) 0
  (tot % 2 ^ W).toNat

/-- Register `0 … m−1`, gradient `m … m+W−1`, carries `m+W …` (carry `i ≥ 1` at `m + W + i − 1`). Pass iff no gate
names a qubit at or above `m + W + (W − 2)` and the lane check holds (register kept, carries clean, phase =
`realisedTurns`). -/
def regW2OK (m W G : ℕ) (signed : Bool) (K : ℕ) : Bool :=
  let D := 2 ^ W
  let rows := rowsOfK K W G
  let ops := regKickOps (List.range m) signed rows W G (fun i => m + i) (fun i => m + W + i - 1)
  (touched ops).all (· < m + W + (W - 2)) &&
  (List.range (2 ^ m)).all fun v =>
    let val : ℤ := if signed && v.testBit (m - 1) then (v : ℤ) - 2 ^ m else v
    let want := realisedUnits val rows W G
    (List.range (2 ^ W)).all fun k =>
      let r := lanes D ops (v + 2 ^ m * k)
      let k' := (r.1 / 2 ^ m) % 2 ^ W
      r.1 / 2 ^ (m + W) == 0 && r.1 % 2 ^ m == v && (r.2 + k' + D - k) % D == want

#guard [false, true].all fun s => (List.range (2 ^ 4)).all (regW2OK 3 4 0 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regW2OK 3 4 2 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regW2OK 4 5 1 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regW2OK 2 6 0 s)
#guard [false, true].all fun s => (List.range (2 ^ 7)).all (regW2OK 5 4 3 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regW2OK 1 6 0 s)
-- The `W − 2` bound is attained (so `W − 3` would not do): some kick names carry `W − 2`.
#guard (List.range (2 ^ 5)).any fun K =>
  let ops := regKickOps (List.range 3) false (rowsOfK K 5 0) 5 0 (fun i => 3 + i) (fun i => 3 + 5 + i - 1)
  (touched ops).any (· == 3 + 5 + (5 - 3))

/-! ## O-3: rounding with a per-register guard -/

def Gof (g : ℕ) (m : ℕ) (s : Bool) : ℕ := m - (if s then 2 else 1) - g

def maskGet (m : ℕ) (q : ℕ) : Bool := m.testBit q
def maskFlip (q m : ℕ) : ℕ := m ^^^ (1 <<< q)
def runN (ops : List KOp) (v : ℕ) : ℕ × ℚ := runOn maskGet maskFlip ops v

/-- `runRoundedOn` with the guard of each register kick read from its width and signedness. -/
def runRoundedG (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) (v : ℕ) : ℚ :=
  (ops.foldl (stepOn maskGet maskFlip (fun θ => 2 * roundTurn W (θ / 2))
    fun Q sg coef z =>
      let G := Gf Q.length sg
      2 * Kick.realisedTurns z (Kick.rowsOfK (Kick.kConst (coef / 2) W G) W G) W G) (v, 0)).2

def boundG (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) : ℚ :=
  let sites := (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length
  let units := (ops.filterMap fun o => match o with
    | .kreg Q sg _ => some (unitsStar Q.length sg (Gf Q.length sg)) | _ => none).sum
  2 * ((sites : ℚ) / 2 + units) / 2 ^ W

def T2 := (standardLoweringSetup 2 (by decide)).table
def T3 := (standardLoweringSetup 3 (by decide)).table

def nodeEv (T : ToomCookTable) (wx wz : ℕ) (ctrl : Option ℕ) (phi : Angle) : List Ev :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active (phaseLimbWidth x z T.k)

def roundOK (W g : ℕ) (ops : List KOp) (n : ℕ) : Bool :=
  let Gf := Gof g
  let b := boundG W Gf ops
  (List.range (2 ^ n)).all fun v => circDist (runRoundedG W Gf ops v) (runN ops v).2 ≤ b

def turns : List ℚ := [3 / 7, 1 / 3, 5 / 11, 1023 / 1031, 7 / 9]

-- The register kicks of these streams are wide enough that `G(m, s) > 0` for small `g`.
#guard (List.range 4).all fun g => turns.all fun phi =>
  roundOK 10 g (realise { mstar := 2 } none (nodeEv T2 4 4 none phi)) 8 &&
  roundOK 10 g (realise { mstar := 1000 } none (nodeEv T2 4 4 none phi)) 8 &&
  roundOK 10 g (realise { mstar := 2 } none (nodeEv T3 3 4 none phi)) 7 &&
  roundOK 10 g (realise { mstar := 2 } none (leafK phi (Reg.interval 0 3) (Reg.interval 3 4) false true)) 7
-- The same with `W = 7` (coarse gradient: the bound is loose but must still hold).
#guard (List.range 4).all fun g => turns.all fun phi =>
  roundOK 7 g (realise { mstar := 2 } none (nodeEv T2 4 4 none phi)) 8

-- Negative control: against a wrong exact phase (`φ + 1/64` in the reference) the bound fails somewhere.
#guard !((List.range 4).all fun g => turns.all fun phi =>
  let ops := realise { mstar := 2 } none (nodeEv T2 4 4 none phi)
  let bad := realise { mstar := 2 } none (nodeEv T2 4 4 none (phi + 1 / 64))
  (List.range (2 ^ 8)).all fun v =>
    circDist (runRoundedG 10 (Gof g) ops v) (runN bad v).2 ≤ boundG 10 (Gof g) ops)

/-! ## O-7: the controlled leaf -/

/-- `X = [0, wx)`, `Z = [wx, wx + wz)`, control `wx + wz`, transient `wx + wz + 1` (starts `0`). -/
def cleafOK (cfg : Cfg) (wx wz : ℕ) (sx sz : Bool) (phi : Angle) : Bool :=
  let X := Reg.interval 0 wx
  let Z := Reg.interval wx wz
  let c := wx + wz
  let cfg := { cfg with t := wx + wz + 1 }
  let ops := realise cfg (some c) (leafK phi X Z sx sz)
  let val (R : Reg) (sg : Bool) (v : ℕ) : ℚ :=
    ((List.range R.width).map fun i => if v.testBit (qAt R.qubits i) then ((wts R.width sg).getD i 0 : ℚ) else 0).sum
  (List.range (2 ^ (wx + wz + 1))).all fun v =>
    let r := runN ops v
    let want : ℚ := if v.testBit c then phi * val X sx v * val Z sz v else 0
    r.1 == v && r.2 == want

#guard [false, true].all fun sx => [false, true].all fun sz =>
  [({ mstar := 1000 } : Cfg), { mstar := 2 }, { mstar := 1 }].all fun cfg =>
    cleafOK cfg 3 4 sx sz (3 / 7) && cleafOK cfg 4 2 sx sz (5 / 11) && cleafOK cfg 1 3 sx sz (1 / 3)

-- The `cnot` controlled form also holds (kept as an option; not the owner's form).
#guard [false, true].all fun sx => [false, true].all fun sz =>
  cleafOK { mstar := 1000, ctlAnd := false } 3 3 sx sz (3 / 7)

-- Negative control: with the transient starting at `1` the controlled phase is wrong on some input.
#guard !(let X := Reg.interval 0 3; let Z := Reg.interval 3 3
  let ops := realise { mstar := 1000, t := 7 } (some 6) (leafK (3 / 7) X Z true true)
  let val (R : Reg) (v : ℕ) : ℚ :=
    ((List.range R.width).map fun i => if v.testBit (qAt R.qubits i) then ((wts R.width true).getD i 0 : ℚ) else 0).sum
  (List.range (2 ^ 7)).all fun v =>
    let r := runN ops (v + 2 ^ 7)
    r.2 == (if v.testBit 6 then 3 / 7 * val X v * val Z v else 0))

end Shor.AF.KickLemmas.Tests
