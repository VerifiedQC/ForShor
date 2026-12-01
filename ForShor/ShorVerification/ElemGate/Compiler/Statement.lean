import ForShor.ShorVerification.ElemGate.Design
import ForShor.ShorVerification.Framework.Semantics.LowGateSemantics

/-!
# The compiler from `LowGate` to programs

`compile D pool inv g` is the program for the lowered circuit `g`, or for its inverse when `inv`, under the design
`D`, with scratch drawn from `pool`. An adjoint flips `inv` and a sequence is reversed under it, so no program is
ever inverted. Every gate other than `Negate` and `AddScaled` becomes its elementary circuit `LowGate.circuit`, or
that circuit's adjoint: elementary gates map to themselves; extension by zeros is the identity; sign extension,
shifts and radix reversal are `CNOT`s and `SWAP`s. `Negate` is `D.negate`; `AddScaled` is `D.add` on the shifted
part of the target, against the source truncated or sign-extended into scratch, subtracting when exactly one of the
gate's sign and `inv` is set.

`CompileCorrect D qs` is the statement that `compile` realizes the lowered circuit on states whose pool is clean.
-/

namespace Shor

/-- The register on the distinct qubits of `l`, in order of first occurrence. -/
def Reg.ofList (l : List ℕ) : Reg := ⟨l.dedup, l.nodup_dedup⟩

namespace ElemGate

/-- The gates of a list, in order. -/
def seqList : List ElemGate → ElemGate
  | [] => .id
  | E :: Es => .seq E (seqList Es)

/-- Moves the value at each position of `l` one position up, and the top value to the bottom. -/
def rotateUp1 : List ℕ → ElemGate
  | a :: b :: l => .seq (rotateUp1 (b :: l)) (.SWAP a b)
  | _ => .id

/-- `rotateUp1 l`, `n` times: the value at position `i` of `l` moves to position `(i + n) % l.length`. -/
def rotateUp (l : List ℕ) : ℕ → ElemGate
  | 0 => .id
  | n + 1 => .seq (rotateUp1 l) (rotateUp l n)

/-- Flips every qubit of `targets` when `ctrl` is set. -/
def fanOut (ctrl : ℕ) (targets : List ℕ) : ElemGate := seqList (targets.map (.CNOT ctrl))

/-- Flips every qubit of `targets` when the top qubit of `l` is set; the identity on an empty `l`. -/
def signFan (l targets : List ℕ) : ElemGate :=
  match l.getLast? with
  | some s => fanOut s targets
  | none => .id

/-- `signedShiftLWord` on the qubits `l`: rotate up by `n`, then clear the wrapped bits against the sign. -/
def shiftL (l : List ℕ) (n : ℕ) : ElemGate :=
  if n < l.length then .seq (rotateUp l n) (signFan l (l.take n)) else .id

/-- `signedShiftRWord` on the qubits `l`, the inverse of `shiftL l n`. -/
def shiftR (l : List ℕ) (n : ℕ) : ElemGate :=
  if n < l.length then .seq (signFan l (l.take n)) (rotateUp l (l.length - n)) else .id

/-- `radixReverseBasis` on the qubits `l`: the low `m` values move above the rest. -/
def radixReverse (l : List ℕ) (m : ℕ) : ElemGate :=
  if m ≤ l.length then rotateUp l (l.length - m) else .id

/-- `E`, or its adjoint when `inv`. -/
def adjIf (inv : Bool) (E : ElemGate) : ElemGate := if inv then .adj E else E

end ElemGate

namespace LowGate

/-- The qubits a lowered circuit acts on. -/
def support : LowGate → List ℕ
  | .id => []
  | .seq U V => support U ++ support V
  | .adj U => support U
  | .H q | .X q | .Phase q _ => [q]
  | .CNOT c t => [c, t]
  | .Toffoli c₁ c₂ t => [c₁, c₂, t]
  | .ShiftL r _ | .ShiftR r _ | .Negate r => r.active.qubits
  | .AddScaled dst src _ _ => dst.active.qubits ++ src.active.qubits
  | .zeroExtend _ _ | .zeroDealloc _ _ => []
  | .signExtend r n | .signDealloc r n => r.active.qubits ++ (r.newBits n).qubits
  | .RadixReverse r _ => r.qubits

/-- The scratch qubits `compile D` draws from its pool for a lowered circuit. -/
def scratch (D : DesignParam) : LowGate → ℕ
  | .seq U V => max (scratch D U) (scratch D V)
  | .adj U => scratch D U
  | .Negate r => D.negateAnc r.width
  | .AddScaled dst src _ sh => (dst.width - sh - src.width) + D.addAnc (dst.width - sh)
  | _ => 0

/-- The elementary circuit of a lowered circuit with no arithmetic; `Negate` and `AddScaled` are left out. -/
def circuit : LowGate → ElemGate
  | .id => .id
  | .seq U V => .seq (circuit U) (circuit V)
  | .adj U => .adj (circuit U)
  | .H q => .H q
  | .X q => .X q
  | .Phase q θ => .Phase q θ
  | .CNOT c t => .CNOT c t
  | .Toffoli c₁ c₂ t => .Toffoli c₁ c₂ t
  | .ShiftL r n => ElemGate.shiftL r.active.qubits n
  | .ShiftR r n => ElemGate.shiftR r.active.qubits n
  | .Negate _ | .AddScaled _ _ _ _ => .id
  | .zeroExtend _ _ | .zeroDealloc _ _ => .id
  | .signExtend r n | .signDealloc r n => ElemGate.signFan r.active.qubits (r.newBits n).qubits
  | .RadixReverse r m => ElemGate.radixReverse r.qubits m

/-- `dst ← dst + 2 ^ sh · src`, or `dst ← dst - 2 ^ sh · src` when `sub`, from the equal-width adder of `D`. The adder
runs on the part of `dst` above `sh` against `src` cut or sign-extended to that width; the extension bits are the
first qubits of `pool` and the adder's scratch the ones after them. -/
def addScaled (D : DesignParam) (pool : Reg) (sub : Bool) (dst src : ExtReg) (sh : ℕ) : Prog :=
  if dst.active.qubits.all (fun q => !src.active.qubits.contains q) && decide (sh < dst.width) then
    let a := dst.active.drop sh
    let ext := pool.take (regSize a - src.width)
    let b := Reg.ofList ((src.active.take (regSize a)).qubits ++ ext.qubits)
    let anc := (pool.drop (regSize a - src.width)).take (D.addAnc (regSize a))
    let fan := ElemGate.signFan src.active.qubits ext.qubits
    .seq (.gate fan) (.seq (D.add sub a b anc) (.gate fan))
  else .skip

/-- The program for a lowered circuit, or for its inverse when `inv`, under the design `D`, with scratch drawn from
`pool`. -/
def compile (D : DesignParam) (pool : Reg) : Bool → LowGate → Prog
  | inv, .seq U V => if inv then .seq (compile D pool inv V) (compile D pool inv U)
      else .seq (compile D pool inv U) (compile D pool inv V)
  | inv, .adj U => compile D pool (!inv) U
  | _, .Negate r => D.negate r.active (pool.take (D.negateAnc r.width))
  | inv, .AddScaled dst src negSrc sh => addScaled D pool (xor negSrc inv) dst src sh
  | inv, g => .gate (g.circuit.adjIf inv)

end LowGate

/-- The states on which every qubit of `pool` is zero: the span of the basis kets that read zero there. -/
inductive CleanOn (qs : QSemantics) [RegEncoding qs.Basis] (pool : Reg) : qs.State → Prop
  | ket (b : qs.Basis) : RegEncoding.toNat pool b = 0 → CleanOn qs pool (qs.ket b)
  | zero : CleanOn qs pool 0
  | add {ψ φ : qs.State} : CleanOn qs pool ψ → CleanOn qs pool φ → CleanOn qs pool (ψ + φ)
  | smul (a : ℂ) {ψ : qs.State} : CleanOn qs pool ψ → CleanOn qs pool (a • ψ)

/-- Correctness of `compile` for a design `D`: given a correct design and a pool that is large enough and apart
from the circuit's qubits, the compiled program realizes the lowered circuit on every state whose pool is clean,
and the lowered circuit leaves the pool clean. -/
def CompileCorrect (D : DesignParam) (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    [ElemGateClass qs] [MeasureClass qs] : Prop :=
  D.Correct qs → ∀ (g : LowGate) (pool : Reg), (∀ q ∈ pool.qubits, q ∉ g.support) →
    g.scratch D ≤ regSize pool →
      (g.compile D pool false).Realizes qs (CleanOn qs pool) (LowerGateClass.evalL g) ∧
        ∀ ψ : qs.State, CleanOn qs pool ψ → CleanOn qs pool (⟦g⟧ₗ ψ)

end Shor
