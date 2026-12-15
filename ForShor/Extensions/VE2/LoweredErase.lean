/-
Provenance (VE-2 Q1 (b), lane VE-Q1, D8; by hand). IF source (read-only):
`measurement_recovery.2026-10-09T074000Z/lookup/measured_lookup.2026-10-09T080800.py` (`MeasuredCoefficientErase`,
`_onehot_ops`, `census` stage `erase`: `L + H − 4` ANDs with `L = 2^⌊c/2⌋`, `H = 2^⌈c/2⌉`, helper peak
`2L − 2 + max(0, ⌈c/2⌉ − 1)`), applied by `blocked_lookup…py` `BlockedCoefficientErase` to the whole bank with the
permuted bank word as coefficient; Qualtran's unary iteration (`LoweredLookup.unaryIter`).
-/
import ForShor.Extensions.VE2.LoweredLookup

/-!
# The native measured bank erase (Q1 (b))

On `Σ_v |v⟩|B(v)⟩` (bank holding the junk `B(v)` of the full address `v`):
1. `H` on every bank qubit, then measure and reset every bank qubit in register order (outcome string `z`);
2. a one-hot tree over the low `u = ⌊c/2⌋` address bits (`oneHotOps`, IF's `_onehot_ops`): the leaf `l` of the
   last level is `[low address = l]`;
3. unary iteration over the high `c − u` bits; at leaf `h` with control `ctl`, for each `l < 2^u`, a CZ between
   `ctl` and leaf `l`, classically controlled on the parity `z · B(h·2^u + l)` (`ffz`);
4. the one-hot tree undone in reverse, every AND becoming a measured AND-adjoint.

The record offset `o` (the record length when the erase starts) fixes where `z` sits: slots `o … o + |bank| − 1`.

**Claim** `NativeEraseBlock` (package (b)): the branch at `r ++ z ++ y` (`|r| = o`, `|z| = |bank|`, `y` the
AND-adjoint outcomes) is `2^{-|y|/2} · 2^{-|bank|/2} · U(ψ r)`, for every gate `U` that clears the junk on the input
kets, and every other branch is zero. (The 2026-12-13 version asked `U` to meet lane ve's all-ket `UncomputeSpec`,
which `†qroam` does not; see `scope/handoffs/Q1/NOTES.md`.) With `U = †qroam` this is lane ve's `EraseStepClaim`
right-hand side (`†qroam ;; auxBank`) with the AND-adjoint slots as an extra aux block.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- Node `(d, i)` (depth `d ≥ 1`, `i < 2^d`) of the one-hot tree, laid out level by level in `oh`. -/
def ohQ (oh : Reg) (d i : ℕ) : ℕ := Lookup.qAt oh (2 ^ d - 2 + i)

/-- **IF's one-hot tree** over `bits` (most significant first) into `oh` (`2^{|bits|+1} − 2` clean qubits). -/
def oneHotOps (oh : Reg) : List ℕ → NProg
  | [] => []
  | b₀ :: rest =>
      [NOp.cx b₀ (ohQ oh 1 0), NOp.x (ohQ oh 1 0), NOp.cx b₀ (ohQ oh 1 1)] ++
        (List.range rest.length).flatMap fun d' =>
          (List.range (2 ^ (d' + 1))).flatMap fun i =>
            [NOp.and (ohQ oh (d' + 1) i) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * i + 1)) true true,
              NOp.cx (ohQ oh (d' + 1) i) (ohQ oh (d' + 2) (2 * i)),
              NOp.cx (ohQ oh (d' + 2) (2 * i + 1)) (ohQ oh (d' + 2) (2 * i))]

/-- The inverse of a (self-inverse or AND) primitive: an AND becomes its measured adjoint. -/
def NOp.inv : NOp → NOp
  | .and c₁ c₂ t v₁ v₂ => .andAdj c₁ c₂ t v₁ v₂
  | .andAdj c₁ c₂ t v₁ v₂ => .and c₁ c₂ t v₁ v₂
  | o => o

/-- The one-hot tree undone. -/
def oneHotUndo (oh : Reg) (bits : List ℕ) : NProg := (oneHotOps oh bits).reverse.map NOp.inv

/-- The `z` block of a record: slots `o … o + ℓ − 1`. -/
def slotBlock (o ℓ : ℕ) (r : Record) : Record := (r.drop o).take ℓ

/-- The erase's phase leaf at high address `h`: classically controlled CZs onto the one-hot leaves. -/
def eraseLeaf (oh : Reg) (u o ℓ : ℕ) (B : ℕ → ℕ) (h ctl : ℕ) : NProg :=
  (List.range (2 ^ u)).map fun l =>
    NOp.ffz (fun r => dotParity (slotBlock o ℓ r) (B (h * 2 ^ u + l))) ctl (ohQ oh u l)

/-- The low `u = ⌊c/2⌋` address bits, most significant first. -/
def loBits (A : Reg) : List ℕ := (A.qubits.take (A.width / 2)).reverse

/-- The high `c − u` address bits, most significant first. -/
def hiBits (A : Reg) : List ℕ := (A.qubits.drop (A.width / 2)).reverse

/-- **IF's measured coefficient erase** of the bank, record offset `o`, junk `B`, one-hot wires `oh`, unary
ancillas `anc` (`⌈c/2⌉ − 1`). -/
def eraseN (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) : NProg :=
  bank.qubits.map NOp.h ++ bank.qubits.map NOp.meas ++ oneHotOps oh (loBits A) ++
    unaryIter (eraseLeaf oh (A.width / 2) o bank.width B) (hiBits A) anc.qubits ++
    oneHotUndo oh (loBits A)

/-! ## Claim -/

section Claim

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The number of AND-adjoint slots of the erase: `(2^u − 2) + (2^{c−u} − 2)`. -/
def eraseAndSlots (c : ℕ) : ℕ := (2 ^ (c / 2) - 2) + (2 ^ (c - c / 2) - 2)

/-- **(b) The native erase block** (package). For `A` (width `c ≥ 2`), bank, one-hot wires `oh`
(`|oh| = 2^{⌊c/2⌋+1} − 2`) and ancillas (`|anc| + 1 = ⌈c/2⌉`) pairwise disjoint, `B` fitting the bank, an extra
input predicate `P`, and any gate `U` that clears the junk on the `P`-kets holding it
(`U |b⟩ = |b with bank := 0⟩` when `bank = B(A)`, e.g. lane ve's `†qroam` with `P` = its ancillas clean): from a
branching state on records of length `o` whose branches hold `B(A)` in the bank with `oh`, `anc` clean and `P`, the
branch at `r ++ z ++ y` is `2^{-|y|/2} · 2^{-|bank|/2} · U(ψ r)`, and every branch of another length is zero. -/
def NativeEraseBlock : Prop :=
  ∀ (A bank oh anc : Reg) (B : ℕ → ℕ) (P : qs.Basis → Prop) (U : Gate),
    2 ≤ A.width → oh.width = 2 ^ (A.width / 2 + 1) - 2 → anc.width + 1 = A.width - A.width / 2 →
    A.qubits.Disjoint bank.qubits → A.qubits.Disjoint oh.qubits → A.qubits.Disjoint anc.qubits →
    bank.qubits.Disjoint oh.qubits → bank.qubits.Disjoint anc.qubits → oh.qubits.Disjoint anc.qubits →
    (∀ v, B v < 2 ^ bank.width) →
    (∀ b : qs.Basis, P b → RegEncoding.toNat bank b = B (RegEncoding.toNat A b) →
      qs.eval U (qs.ket b) = qs.ket (RegEncoding.writeNat bank 0 b)) →
    ∀ (o : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ o → ψ r = 0) →
      (∀ r, CleanClosure (fun b => RegEncoding.toNat bank b = B (RegEncoding.toNat A b) ∧
        RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0 ∧ P b) (ψ r)) →
      (∀ r z y : Record, r.length = o → z.length = bank.width → y.length = eraseAndSlots A.width →
        (NProg.toX (eraseN A bank oh anc B o)).eval ψ (r ++ z ++ y) =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ eraseAndSlots A.width * ((1 / Real.sqrt (2 ^ bank.width) : ℝ) : ℂ)) •
            qs.eval U (ψ r)) ∧
      (∀ x : Record, x.length ≠ o + bank.width + eraseAndSlots A.width →
        (NProg.toX (eraseN A bank oh anc B o)).eval ψ x = 0)

end Claim

end Shor.VE2.Native
