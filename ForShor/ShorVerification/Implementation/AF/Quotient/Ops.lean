import ForShor.ShorVerification.Framework.AbstractMachine.LowGate
import ForShor.ShorVerification.Model.Standard.Basis

/-!
# The ancilla-free quotient-stream Steps 3 and 4 (W1, lane Q)

Gate lists over physical qubits (natural numbers), built from `X`, `CNOT` and `Toffoli` only. Every temporary is
**borrowed dirty** from the idle work register; Step 4 holds three clean persistent pieces (`valid`, `greater`
and the first-difference `index`) which it returns clean. The constructions follow `build_scope/lanes/Q/src/qs_oracle.py`
gate for gate (agreement cells: `Quotient/Cells.lean`):

* `mcx`: multi-controlled X with `k - 2` dirty bits (Barenco et al. 1995, Lemma 7.2);
* `carry`: `t ^= [ctrl] carry_out(a + k)` with `n - 2` dirty bits (Häner–Roetteler–Svore 2017, Fig. 2/3);
* `takahashiAdd`, `increment` (`x - g, ¬g, x - g, ¬g`), `addCarryBit`, `offset` (HRS Fig. 5, recursive);
* `visit`, `step3`, `step4`: the synthesis bench's quotient stream (in-place modular doubling, quotient digit =
  remainder LSB, first-difference index), Gate 4, with the temporaries above.

`run` is the classical action of a list (`QOp.apply` agrees with `cnotBasis` / `toffoliBasis` on `Model.ModelBasis`,
degenerate gates included); `toLow` is the `LowGate`, first op first. Nothing here is a proof.
-/

namespace Shor
namespace AF
namespace Quotient

/-- One gate of a W1 list. -/
inductive QOp where
  | x (q : ℕ)
  | cnot (c t : ℕ)
  | tof (a b t : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- The `LowGate` of one gate. -/
def QOp.low : QOp → LowGate
  | .x q => .X q
  | .cnot c t => .CNOT c t
  | .tof a b t => .Toffoli a b t

/-- The `LowGate` of a list, first op first. -/
def toLow : List QOp → LowGate
  | [] => .id
  | o :: os => .seq o.low (toLow os)

/-- The classical action of one gate (degenerate wirings act as the identity, as `cnotBasis` / `toffoliBasis`). -/
def QOp.apply : QOp → Model.ModelBasis → Model.ModelBasis
  | .x q, b => Function.update b q (!b q)
  | .cnot c t, b => if c = t then b else Function.update b t (xor (b t) (b c))
  | .tof a c t, b => if a = c ∨ a = t ∨ c = t then b else Function.update b t (xor (b t) (b a && b c))

/-- The classical action of a list, first op first. -/
def run (ops : List QOp) (b : Model.ModelBasis) : Model.ModelBasis :=
  ops.foldl (fun s o => o.apply s) b

/-- Every W1 gate is self-inverse, so a list's inverse is its reverse. -/
def inv (ops : List QOp) : List QOp := ops.reverse

/-- The wires a gate touches. -/
def QOp.wires : QOp → List ℕ
  | .x q => [q]
  | .cnot c t => [c, t]
  | .tof a b t => [a, b, t]

def QOp.isTof : QOp → Bool
  | .tof _ _ _ => true
  | _ => false

private def at! (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-! ## Multi-controlled X and pattern tests -/

/-- `t ^= AND ctrls` with `ctrls.length - 2` dirty bits: `4 (k - 2)` Toffolis for `k ≥ 3`. -/
def mcx (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) : List QOp :=
  match ctrls with
  | [] => [.x t]
  | [c] => [.cnot c t]
  | [c₀, c₁] => [.tof c₀ c₁ t]
  | _ =>
    let k := ctrls.length
    let c := at! ctrls
    let a := at! dirty
    let top := QOp.tof (c (k - 1)) (a (k - 3)) t
    let down := (List.range (k - 3)).map fun s => let i := k - 2 - s; QOp.tof (c i) (a (i - 2)) (a (i - 1))
    let bottom := QOp.tof (c 0) (c 1) (a 0)
    let up := (List.range (k - 3)).map fun s => let i := s + 2; QOp.tof (c i) (a (i - 2)) (a (i - 1))
    let half := top :: down ++ bottom :: up
    half ++ half

/-- `t ^= [every wire equals its value]`. -/
def allX (pattern : List (ℕ × Bool)) (t : ℕ) (dirty : List ℕ) : List QOp :=
  let flips := (pattern.filter fun p => !p.2).map fun p => QOp.x p.1
  flips ++ mcx (pattern.map Prod.fst) t dirty ++ flips

/-! ## The dirty CARRY (HRS) -/

/-- A gate onto the carry target with one more control. -/
def ctrlGate (ctrl : Option ℕ) (spare : List ℕ) : QOp → List QOp
  | o => match ctrl, o with
    | none, o => [o]
    | some c, .cnot a t => [.tof c a t]
    | some c, .tof a b t => mcx [c, a, b] t spare
    | some c, .x t => [.cnot c t]

/-- `T i`: toggle `g i` by the carry into bit `i + 1` (`g i = dirty[i - 1]`). -/
def carryChain (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) : List QOp :=
  let pre (j : ℕ) : List QOp := if kb j then [.cnot (at! a j) (g j), .x (at! a j)] else []
  let post (j : ℕ) : List QOp := if kb j then [.x (at! a j)] else []
  let tofj (j : ℕ) : QOp := .tof (g (j - 1)) (at! a j) (g j)
  let head := (List.range (i - 1)).flatMap fun s => let j := i - s; pre j ++ [tofj j]
  let tail := (List.range (i - 1)).flatMap fun s => let j := s + 2; tofj j :: post j
  let base := pre 1 ++ (if kb 0 then [QOp.tof (at! a 0) (at! a 1) (g 1)] else []) ++ post 1
  head ++ base ++ tail

/-- `t ^= [ctrl] carry_out(a + k)`, `k` an `a.length`-bit constant; `a` and the dirty bits restored. `dirty` holds
`n - 2` bits, plus one when `ctrl` is set. With `restore := false` the restoring chain is omitted (a negative control). -/
def carry (a : List ℕ) (k : ℕ) (t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (restore : Bool := true) : List QOp :=
  let n := a.length
  let k := k % 2 ^ n
  let kb (i : ℕ) : Bool := k.testBit i
  let g (i : ℕ) : ℕ := at! dirty (i - 1)
  let spare := dirty.drop (n - 2)
  let onT : QOp → Bool := fun o => match o with
    | .x q => q == t
    | .cnot _ q => q == t
    | .tof _ _ q => q == t
  let lift (os : List QOp) : List QOp := os.flatMap fun o => if onT o then ctrlGate ctrl spare o else [o]
  let top := n - 1
  if n = 0 then []
  else if n = 1 then lift (if kb 0 then [.cnot (at! a 0) t] else [])
  else
    let pre : List QOp := if kb top then [.cnot (at! a top) t, .x (at! a top)] else []
    let post : List QOp := if kb top then [.x (at! a top)] else []
    if n = 2 then lift (pre ++ (if kb 0 then [.tof (at! a 0) (at! a 1) t] else []) ++ post)
    else
      let chain := carryChain a kb g (n - 2)
      let tofT := QOp.tof (g (n - 2)) (at! a top) t
      lift (pre ++ [tofT] ++ chain ++ [tofT] ++ post) ++ (if restore then chain else [])

/-- `t ^= [ctrl] [x ≥ C]` for the unsigned `x`. -/
def geConst (x : List ℕ) (C : ℕ) (t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) : List QOp :=
  if C = 0 then ctrlGate ctrl dirty (.x t)
  else if 2 ^ x.length ≤ C then []
  else carry x (2 ^ x.length - C) t dirty ctrl

/-! ## Ancilla-free adder, dirty incrementer, offset -/

/-- `b ← a + b mod 2^n`, `a` restored, no ancilla (Takahashi–Tani–Kunihiro 2010): `2n - 2` Toffolis. -/
def takahashiAdd (a b : List ℕ) : List QOp :=
  let n := a.length
  let A := at! a
  let Bw := at! b
  if n ≤ 1 then (if n = 1 then [.cnot (A 0) (Bw 0)] else [])
  else
    ((List.range (n - 1)).map fun s => QOp.cnot (A (s + 1)) (Bw (s + 1))) ++
    ((List.range (n - 2)).map fun s => let i := n - 2 - s; QOp.cnot (A i) (A (i + 1))) ++
    ((List.range (n - 1)).map fun i => QOp.tof (A i) (Bw i) (A (i + 1))) ++
    ((List.range (n - 1)).flatMap fun s => let i := n - 1 - s; [QOp.cnot (A i) (Bw i), QOp.tof (A (i - 1)) (Bw (i - 1)) (A i)]) ++
    ((List.range (n - 2)).map fun s => let i := s + 1; QOp.cnot (A i) (A (i + 1))) ++
    ((List.range n).map fun i => QOp.cnot (A i) (Bw i))

/-- `x += 1 mod 2^n` with `n` dirty bits restored. -/
def increment (x : List ℕ) (dirty : List ℕ) : List QOp :=
  if x.length ≤ 1 then x.map QOp.x
  else
    let g := dirty.take x.length
    let sub := inv (takahashiAdd g x)
    let flip := g.map QOp.x
    sub ++ flip ++ sub ++ flip

/-- `xH += c`, where `toggle` toggles the dirty bit `g` by `c`. -/
def addCarryBit (xH : List ℕ) (g : ℕ) (toggle : List QOp) (dirty : List ℕ) : List QOp :=
  let incG := increment (g :: xH) dirty ++ [QOp.x g]
  let cc := xH.map fun q => QOp.cnot g q
  cc ++ inv incG ++ toggle ++ incG ++ toggle ++ cc

/-- `x += [ctrl] c mod 2^n` with one dirty bit `g` and a dirty pool, by recursion on `fuel ≥ x.length`. -/
def offsetAux : ℕ → List ℕ → ℕ → ℕ → List ℕ → Option ℕ → List QOp
  | 0, _, _, _, _, _ => []
  | fuel + 1, x, c, g, dirty, ctrl =>
    let n := x.length
    let c := c % 2 ^ n
    if c = 0 then []
    else if n = 1 then (match ctrl with | some k => [QOp.cnot k (at! x 0)] | none => [QOp.x (at! x 0)])
    else
      let L := (n + 1) / 2
      let xL := x.take L
      let xH := x.drop L
      let cL := c % 2 ^ L
      let cH := c / 2 ^ L
      let carryPart := if cL = 0 then [] else
        addCarryBit xH g (carry xL cL g (xH ++ dirty) ctrl) (xL ++ dirty)
      carryPart ++ offsetAux fuel xL cL g (xH ++ dirty) ctrl ++ offsetAux fuel xH cH g (xL ++ dirty) ctrl

def offset (x : List ℕ) (c : ℕ) (g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) : List QOp :=
  offsetAux x.length x c g dirty ctrl

/-! ## The stream -/

/-- `⌈log₂ (m + 1)⌉`: the first-difference index width. -/
def indexWidth (m : ℕ) : ℕ := Nat.log2 m + 1

/-- The bench's relabelling before visit `j`: `shift = (j + 1) % d`. -/
def rotated (data : List ℕ) (j : ℕ) : List ℕ :=
  let d := data.length
  let shift := (j + 1) % d
  if shift = 0 then data else data.drop (d - shift) ++ data.take (d - shift)

/-- The pivot of a code: its lowest set bit. -/
def lowBit (code : ℕ) : ℕ := (List.range (Nat.log2 code + 1)).find? (fun j => code.testBit j) |>.getD 0

/-- The first-difference transposition at code `code` (the index moves between `0` and `code` exactly when this
visit's work bit and quotient bit differ and no earlier visit recorded a difference), and the `greater` mark. -/
def firstDiff (idx : List ℕ) (greater wbit qbit code : ℕ) (dirty : List ℕ) : List QOp :=
  let pivot := lowBit code
  let ix := idx.zipIdx
  let turn := (ix.filter fun p => p.2 ≠ pivot && code.testBit p.2).map fun p => QOp.cnot (at! idx pivot) p.1
  let mismatch := QOp.cnot qbit wbit
  let install := allX ((wbit, true) :: (ix.filter fun p => p.2 ≠ pivot).map fun p => (p.1, false)) (at! idx pivot) dirty
  let mark := allX ((wbit, true) :: ix.map fun p => (p.1, code.testBit p.2)) greater dirty
  [mismatch] ++ turn ++ install ++ turn ++ [mismatch] ++ mark

/-- Visit `j`: quotient digit by in-place modular doubling, then the first-difference transposition. -/
def visit (N : ℕ) (data work idx : List ℕ) (greater j : ℕ) : List QOp :=
  let m := work.length
  let rot := rotated data j
  let half := (N + 1) / 2
  let wbit := at! work (m - 1 - j)
  let pool := work.filter (· ≠ wbit)
  let hi := rot.drop 1
  let q := at! rot 0
  let negHalf := (2 ^ hi.length - half % 2 ^ hi.length) % 2 ^ hi.length
  geConst hi half q pool none ++ offset hi negHalf (at! pool 0) (pool.drop 1) (some q) ++
    firstDiff idx greater wbit q (j + 1) pool

/-- Step 3: `flag ^= [N ≤ D]`, then `D ← D - N·flag mod 2^d`; dirty borrows from `work`. -/
def step3 (N : ℕ) (data work : List ℕ) (flag : ℕ) : List QOp :=
  let d := data.length
  geConst data N flag work none ++ offset data ((2 ^ d - N % 2 ^ d) % 2 ^ d) (at! work 0) (work.drop 1) (some flag)

/-- Step 4: `flag ^= [D < N ∧ ⌊2^m D / N⌋ < w]`; `valid`, `greater`, `idx` enter and leave clean. -/
def step4 (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ) : List QOp :=
  let m := work.length
  let vops := geConst data N valid work none ++ [QOp.x valid]
  let visits := (List.range m).map fun j => visit N data work idx greater j
  vops ++ visits.flatten ++ [QOp.tof valid greater flag] ++ (visits.reverse.map inv).flatten ++ inv vops

end Quotient
end AF
end Shor
