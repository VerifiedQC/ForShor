import ForShor.ShorVerification.ElemGate.Compiler.Statement

/-!
# The reference design

`cuccaroDesign` is a `DesignParam`: the ripple-carry adder of Cuccaro, Draper, Kutin and Moulton
(arXiv:quant-ph/0410184) on one scratch qubit, its adjoint as the subtractor, and the negation `borrowNegate`. Each is
a single elementary circuit, with no measurement.

`borrowNegate` complements a register and increments it on one clean scratch qubit, and one more when the width is
odd. The two halves of the register take turns as the borrowed source of the other's adder, and the carry from the
low half to the high half is a multi-controlled `X` (`mcx`) whose helpers are borrowed from the high half. It spends
`4 w + 8 ⌊w / 2⌋ - 16` Toffolis at width `w ≥ 6`, `8 w - 16` when `w` is even.

`gidneyDesign` is a second `DesignParam`: the adder of Gidney (arXiv:1709.06648), which computes each carry with one
Toffoli and uncomputes it by measurement (`uncomputeAnd`), so it spends about half the Toffolis of the Cuccaro adder.
-/

namespace Shor

namespace ElemGate

/-- The majority gate on carry `c`, target `t` and source `s`: `t ← t ⊕ s`, `c ← c ⊕ s`, and `s` becomes the
carry out of the three bits. -/
def maj (c t s : ℕ) : ElemGate := .seq (.CNOT s t) (.seq (.CNOT s c) (.Toffoli c t s))

/-- The unmajority-and-add gate, run after `maj c t s`: restores `c` and `s` and leaves the sum bit on `t`. -/
def uma (c t s : ℕ) : ElemGate := .seq (.Toffoli c t s) (.seq (.CNOT s c) (.CNOT c t))

/-- The ripple of the adder: `ts ← ts + ss + c` mod `2 ^ ts.length`, with `c` the carry in. Each source qubit
carries into the next position and is restored on the way back. -/
def ripple (c : ℕ) : List ℕ → List ℕ → ElemGate
  | t :: ts, s :: ss => .seq (maj c t s) (.seq (ripple s ts ss) (uma c t s))
  | _, _ => .id

/-- The Cuccaro adder `a ← a + b` mod `2 ^ a.width`; the carry in is the first qubit of `anc`. -/
def cuccaroAdd (a b anc : Reg) : ElemGate :=
  match anc.qubits with
  | c :: _ => ripple c a.qubits b.qubits
  | [] => .id

/-- `X` on every qubit of `l`. -/
def xAll (l : List ℕ) : ElemGate := seqList (l.map .X)

/-- The Toffoli ladder of a multi-controlled `X` (Barenco et al., arXiv:quant-ph/9503016, Lemma 7.2). The controls
`cs` and the nodes `ns` are listed from the top, and `x` is the bottom control: the node `i` places from the bottom
is flipped by the AND of `x` and the `i + 1` lowest controls. -/
def toffoliLadder (x : ℕ) : List ℕ → List ℕ → ElemGate
  | [c], [n] => .Toffoli x c n
  | c :: c' :: cs, n :: n' :: ns =>
    .seq (.Toffoli c n' n) (.seq (toffoliLadder x (c' :: cs) (n' :: ns)) (.Toffoli c n' n))
  | _, _ => .id

/-- The multi-controlled `X`, `t ← t ⊕ ⋀ xs`. Its helpers are qubits of `hs` in any state, restored: `k ≥ 3`
controls take `k - 2` of them and `4 (k - 2)` Toffolis. -/
def mcx (xs hs : List ℕ) (t : ℕ) : ElemGate :=
  match xs with
  | [] => .X t
  | [x] => .CNOT x t
  | x :: c :: cs =>
    .seq (toffoliLadder x (c :: cs) (t :: hs.take cs.length)) (toffoliLadder x cs (hs.take cs.length))

/-- `ts ← ts + v` mod `2 ^ ts.length`, `v` the bit by which `E` flips the clean qubit `c`: subtract `ss` (complement
`ts`, add `ss`, complement `ts`), compute `v` into `c`, add `ss` with carry in `c`, uncompute `v`. The qubits of `ss`
are in any state, restored. -/
def addBit (E : ElemGate) (c : ℕ) (ts ss : List ℕ) : ElemGate :=
  .seq (xAll ts) (.seq (ripple c ts ss) (.seq (xAll ts) (.seq E (.seq (ripple c ts ss) E))))

/-- `ts ← ts + 1` mod `2 ^ ts.length` with one clean qubit `c`. `L` is the low half of `ts` and `H` the rest. `H`
takes the carry out of `L`, the AND of `L`, with `L` and then `pad` as its adder's source and its own qubits as the
helpers of the multi-controlled `X`; then `L` takes one, with `H` as its adder's source. `pad` has
`ts.length % 2` qubits, in any state, restored. -/
def increment (ts : List ℕ) (c : ℕ) (pad : List ℕ) : ElemGate :=
  let L := ts.take (ts.length / 2)
  let H := ts.drop (ts.length / 2)
  .seq (addBit (mcx L H c) c H ((L ++ pad).take H.length)) (addBit (.X c) c L (H.take L.length))

/-- Negation `r ← -r` mod `2 ^ r.width`: complement `r`, then increment it. The first qubit of `anc` is the clean
qubit of the increment and the rest its `pad`. -/
def borrowNegate (r anc : Reg) : ElemGate :=
  match anc.qubits with
  | c :: pad => .seq (xAll r.qubits) (increment r.qubits c pad)
  | [] => .id

/-- The controlled-`Z` gate on `a` and `b`: the phase `-1` when both are set. -/
def cz (a b : ℕ) : ElemGate := .seq (.H b) (.seq (.CNOT a b) (.H b))

end ElemGate

/-- Uncomputing `t = a ∧ b` by measurement: measure `t` in the `X` basis into the classical bit `c`, and on outcome
`1` undo the phase that left behind with a controlled-`Z` on `a` and `b`, then clear `t`. No Toffoli is spent. -/
def uncomputeAnd (a b t c : ℕ) : Prog :=
  .seq (.seq (.gate (.H t)) (.measure t c)) (.ifc (.bit c) (.gate (.seq (ElemGate.cz a b) (.X t))) .skip)

/-- The forward step of Gidney's adder at one position, with carry in `c`, target `t`, source `s` and a clean qubit
`k`: `t ← t ⊕ c`, `s ← s ⊕ c`, then `k ← (t ∧ s) ⊕ c`, the carry out. -/
def ElemGate.gidneyFwd (c t s k : ℕ) : ElemGate :=
  .seq (.CNOT c t) (.seq (.CNOT c s) (.seq (.Toffoli t s k) (.CNOT c k)))

/-- The adder of Gidney (arXiv:1709.06648), `ts ← ts + ss + c` mod `2 ^ ts.length`, with the carry out of each
position but the last held in a clean qubit of `ks`. Each carry is computed with one Toffoli and uncomputed by
`uncomputeAnd`, measuring into the classical bit named by its qubit; the sum bit is then written with two `CNOT`s. -/
def gidneyRipple (c : ℕ) : List ℕ → List ℕ → List ℕ → Prog
  | [t], [s], _ => .gate (.seq (.CNOT c t) (.CNOT s t))
  | t :: t' :: ts, s :: s' :: ss, k :: ks =>
    .seq (.gate (ElemGate.gidneyFwd c t s k)) (.seq (gidneyRipple k (t' :: ts) (s' :: ss) ks)
      (.seq (.gate (.CNOT c k)) (.seq (uncomputeAnd t s k k) (.gate (.seq (.CNOT c s) (.CNOT s t))))))
  | _, _, _ => .skip

/-- Gidney's adder `a ← a + b` mod `2 ^ a.width`; the carry in is the first qubit of `anc` and the carries out the
rest. -/
def gidneyAdd (a b anc : Reg) : Prog :=
  match anc.qubits with
  | c :: ks => gidneyRipple c a.qubits b.qubits ks
  | [] => .skip

/-- Subtraction from Gidney's adder: `a - b = ~(~a + b)`, `~` the complement of `a`. -/
def gidneySub (a b anc : Reg) : Prog :=
  .seq (.gate (ElemGate.xAll a.qubits)) (.seq (gidneyAdd a b anc) (.gate (ElemGate.xAll a.qubits)))

/-- The second design: Gidney's adder on scratch as wide as the operands, its subtractor, and the reference negation.
-/
def gidneyDesign : DesignParam where
  add sub a b anc := if sub then gidneySub a b anc else gidneyAdd a b anc
  addAnc w := w
  negate r anc := .gate (ElemGate.borrowNegate r anc)
  negateAnc w := w % 2 + 1

/-- The reference design: the Cuccaro adder, its adjoint, and the negation `borrowNegate`. -/
def cuccaroDesign : DesignParam where
  add sub a b anc := .gate ((ElemGate.cuccaroAdd a b anc).adjIf sub)
  addAnc _ := 1
  negate r anc := .gate (ElemGate.borrowNegate r anc)
  negateAnc w := w % 2 + 1

deriving instance Repr for ElemGate

/-- The gates of an elementary circuit in order, with no `id` or `seq` left. -/
def ElemGate.gates : ElemGate → List ElemGate
  | .id => []
  | .seq U V => U.gates ++ V.gates
  | g => [g]

/- The Cuccaro adder at width `2048`, `a` on `[0, 2048)`, `b` on `[2048, 4096)`, the carry in on `4096`: one gate per
line, then the gate count and the milliseconds spent building and printing it. -/
#eval show IO Unit from do
  let t₀ ← IO.monoMsNow
  let gs := (ElemGate.cuccaroAdd (Reg.interval 0 2048) (Reg.interval 2048 2048) (Reg.interval 4096 1)).gates
  for g in gs do IO.println (repr g)
  let t₁ ← IO.monoMsNow
  IO.println s!"{gs.length} gates in {t₁ - t₀} ms"

end Shor
