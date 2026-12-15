/-
Provenance (VE-2 Q1 (c), lane VE-Q1, D8; by hand). IF source (read-only): `evidence_gaps.2026-10-07T124900/
native_window.py` `NativeU3` (`LessThanConstant(n+1, N)` into the flag, `X` flag, `AddK(n+1, −N)` controlled on
the flag); Qualtran `bloqs/arithmetic/comparison.py` `LessThanConstant.decompose_from_registers` (`n+1` ANDs, `n+2`
clean ancillas) and `bloqs/arithmetic/addition.py` `Add.decompose_from_registers` (Gidney's adder: `w − 1` temporary
ANDs and their measured adjoints, `w − 1` carries) and `AddK.build_composite_bloq` (load the constant into a clean
register, add, unload; controlled by controlling the load only). Transcribed gate for gate; registers are listed
least significant bit first (Qualtran's big-endian lists reversed).
-/
import ForShor.Extensions.VE2.LoweredErase

/-!
# Native arithmetic: Qualtran's adder and constant comparator, IF's native U3 (Q1 (c))

* `addN a b c`: Qualtran `Add(QUInt w)`, `b := a + b mod 2^w`, carries `c` (`w − 1`, clean, restored).
* `ltConstN xs N tgt eq an`: Qualtran `LessThanConstant(w, N)`, `tgt ⊕= [x < N]`, clean `eq` and `an` (`w`).
* `u3N n N dc flag H`: IF's `NativeU3` on `dc` (`n+1` bits) with helpers `H` (`2n + 1`).

**Claims.** `AddKet`, `LtConstKet` (building blocks, by hand or package), `NativeU3Ket` (package (c)): on a ket
with the flag and helpers clean and `dc < 2^{n+1}`, the coherent native U3 sets the flag to `[N ≤ dc]` and
subtracts `N` when set — ForShor's `step3` ket law (`eval_step3_clean_ket`) — restoring the helpers, with every
AND-adjoint precondition met.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- The `i`-th element of a qubit list. -/
abbrev gq (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- **Qualtran's `Add`** (equal widths `w = |a| = |b|`, carries `c`, all least significant first). -/
def addN (a b c : List ℕ) : NProg :=
  let w := b.length
  if w = 0 then []
  else if w = 1 then [NOp.cx (gq a 0) (gq b 0)]
  else
    [NOp.and (gq a 0) (gq b 0) (gq c 0) true true] ++
    ((List.range (w - 2)).flatMap fun d' =>
      let d := d' + 1
      [NOp.cx (gq c (d - 1)) (gq a d), NOp.cx (gq c (d - 1)) (gq b d),
        NOp.and (gq a d) (gq b d) (gq c d) true true, NOp.cx (gq c (d - 1)) (gq c d)]) ++
    [NOp.cx (gq c (w - 2)) (gq b (w - 1)), NOp.cx (gq a (w - 1)) (gq b (w - 1))] ++
    ((List.range (w - 2)).reverse.flatMap fun d' =>
      let d := d' + 1
      [NOp.cx (gq c (d - 1)) (gq c d), NOp.andAdj (gq a d) (gq b d) (gq c d) true true,
        NOp.cx (gq c (d - 1)) (gq a d), NOp.cx (gq a d) (gq b d)]) ++
    [NOp.andAdj (gq a 0) (gq b 0) (gq c 0) true true, NOp.cx (gq a 0) (gq b 0)]

/-- One forward step of `LessThanConstant` at MSB-first position `i` (qubit `q`, ancilla `a`, constant bit `bit`). -/
def ltFwd (tgt eq q a : ℕ) (bit : Bool) : NProg :=
  if bit then [NOp.x q, NOp.and q eq a true true, NOp.cx a tgt, NOp.cx a eq]
  else [NOp.and q eq a true true, NOp.cx a eq]

/-- The matching entries of the adjoint list (applied later, reversed). -/
def ltAdj (eq q a : ℕ) (bit : Bool) : NProg :=
  if bit then [NOp.x q, NOp.andAdj q eq a true true, NOp.cx a eq]
  else [NOp.andAdj q eq a true true, NOp.cx a eq]

/-- **Qualtran's `LessThanConstant(w, N)`** on `xs` (least significant first), target `tgt`, clean `eq` and `an`. -/
def ltConstN (xs : List ℕ) (N tgt eq : ℕ) (an : List ℕ) : NProg :=
  let w := xs.length
  if 2 ^ w ≤ N then [NOp.x tgt]
  else
    let step := fun (i : ℕ) => (gq xs.reverse i, gq an i, N.testBit (w - 1 - i))
    [NOp.x eq] ++
      ((List.range w).flatMap fun i => let (q, a, bit) := step i; ltFwd tgt eq q a bit) ++
      ((List.range w).flatMap fun i => let (q, a, bit) := step i; ltAdj eq q a bit).reverse ++
      [NOp.x eq]

/-- `CNOT(c, ·)` onto the set bits of `k` in `R` (Qualtran's controlled `XorK`). -/
def loadK (c : ℕ) (R : List ℕ) (k : ℕ) : NProg :=
  ((List.range R.length).filter fun t => k.testBit t).map fun t => NOp.cx c (gq R t)

/-- **IF's native U3** on `dc` (`n+1` qubits, least significant first) and `flag`, helpers `H` (`2n + 1`):
`LessThanConstant(n+1, N)` into the flag, `X` flag, then `dc += −N mod 2^{n+1}` controlled on the flag. -/
def u3N (n N : ℕ) (dc : List ℕ) (flag : ℕ) (H : List ℕ) : NProg :=
  let kreg := H.take (n + 1)
  let car := (H.drop (n + 1)).take n
  let k := (2 ^ (n + 1) - N % 2 ^ (n + 1)) % 2 ^ (n + 1)
  ltConstN dc N flag (gq H 0) ((H.drop 1).take (n + 1)) ++ [NOp.x flag] ++
    loadK flag kreg k ++ addN kreg dc car ++ loadK flag kreg k

/-! ## Claims -/

section Claims

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- The register of a qubit list. -/
def regOf (l : List ℕ) (h : l.Nodup) : Reg := ⟨l, h⟩

/-- **Qualtran's adder ket law.** Distinct `a`, `b` (width `w ≥ 1`) and carries `c` (`w − 1`): on a ket with clean
carries, `b := a + b mod 2^w`, everything else unchanged, AND-adjoint preconditions met. -/
def AddKet : Prop :=
  ∀ (a b c : Reg), a.width = b.width → 1 ≤ b.width → c.width + 1 = b.width →
    (a.qubits ++ b.qubits ++ c.qubits).Nodup →
    ∀ x : qs.Basis, RegEncoding.toNat c x = 0 →
      LowerGateClass.evalL (NProg.coh (addN a.qubits b.qubits c.qubits)) (qs.ket x) =
          qs.ket (RegEncoding.writeNat b ((RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ b.width) x) ∧
        AndOK (addN a.qubits b.qubits c.qubits) (qs.ket x)

/-- **Qualtran's constant comparator ket law.** Distinct `x`, `tgt`, `eq`, `an` (`|an| = |x|`): on a ket with `eq`
and `an` clean, `tgt ⊕= [x < N]`, everything else unchanged, preconditions met. -/
def LtConstKet : Prop :=
  ∀ (xr an : Reg) (N tgt eq : ℕ), an.width = xr.width →
    (xr.qubits ++ an.qubits ++ [tgt, eq]).Nodup →
    ∀ x : qs.Basis, RegEncoding.toNat an x = 0 → RegEncoding.bit eq x = false →
      LowerGateClass.evalL (NProg.coh (ltConstN xr.qubits N tgt eq an.qubits)) (qs.ket x) =
          qs.ket (RegEncoding.writeNat (qubitReg tgt)
            (if (RegEncoding.bit tgt x != decide (RegEncoding.toNat xr x < N)) then 1 else 0) x) ∧
        AndOK (ltConstN xr.qubits N tgt eq an.qubits) (qs.ket x)

/-- **(c) IF's native U3 has ForShor's step-3 ket law** (package). For distinct `dc` (`n+1` qubits), `flag` and
helpers `H` (`2n+1`), `1 ≤ n`, `N < 2^{n+1}`: on a ket with the flag and the helpers clean, the coherent native U3
writes `[N ≤ dc]` into the flag and `dc − N` (when set) into `dc` — the right-hand side of ForShor's
`eval_step3_clean_ket` — restoring the helpers, with every AND-adjoint precondition met. -/
def NativeU3Ket : Prop :=
  ∀ (n N : ℕ) (dc H : Reg) (flag : ℕ), 1 ≤ n → dc.width = n + 1 → H.width = 2 * n + 1 → N < 2 ^ (n + 1) →
    (dc.qubits ++ H.qubits ++ [flag]).Nodup →
    ∀ x : qs.Basis, RegEncoding.bit flag x = false → RegEncoding.toNat H x = 0 →
      LowerGateClass.evalL (NProg.coh (u3N n N dc.qubits flag H.qubits)) (qs.ket x) =
          qs.ket (RegEncoding.writeNat (qubitReg flag)
            (if N ≤ RegEncoding.toNat dc x then 1 else 0)
            (RegEncoding.writeNat dc
              (if N ≤ RegEncoding.toNat dc x then RegEncoding.toNat dc x - N else RegEncoding.toNat dc x) x)) ∧
        AndOK (u3N n N dc.qubits flag H.qubits) (qs.ket x)

end Claims

end Shor.VE2.Native
