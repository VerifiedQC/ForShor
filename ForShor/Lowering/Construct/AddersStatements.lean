import ForShor.Lowering.Construct.Adders
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement

/-!
# Statement layer of the `AdderSlot` adders (definitions only, no proofs)

`Adders.lean` proves, by hand and with 0 `sorry`, the exact construction (the gate list), the
exact costs (Toffoli/AND units, CNOT, X, measurements, rotation multiset, peak) and the
validator contracts (`Honours`, `HonoursX`) of the three adders of the adder slot. What is left
is their **semantics**: that each list really computes `b ← a + b mod 2 ^ w` with `a` and every
ancilla restored, that the measured Gidney form agrees with its coherent twin on every record
branch, and that the sliced adder is the shifted add `AddScaled dst src negSrc shift`.

Each claim below is a `Prop`, universally quantified over the registers, the widths and the
state; no width is ever fixed (fixed widths belong to the non-vacuity witnesses).

References: Cuccaro–Draper–Kutin–Moulton, quant-ph/0410184 (§4.1, the modulo-`2^n` adder);
Gidney, arXiv:1709.06648 (the temporary logical AND and its measured uncompute).
-/

namespace ForShor.Lowering.Construct.Adders

open Shor Shor.AF.Quotient Shor.Model ForShor.Lowering.Tree ForShor.Lowering.Construct.X

/-- The qubit layout of an adder: both registers and the carry ancillas are distinct qubits. -/
def Layout (w : ℕ) (A B C : ℕ → ℕ) : Prop :=
  (∀ i < w, ∀ j < w, A i = A j → i = j) ∧
  (∀ i < w, ∀ j < w, B i = B j → i = j) ∧
  (∀ i < w - 1, ∀ j < w - 1, C (i + 1) = C (j + 1) → i = j) ∧
  (∀ i < w, ∀ j < w, A i ≠ B j) ∧
  (∀ i < w, ∀ j < w - 1, A i ≠ C (j + 1)) ∧
  (∀ i < w, ∀ j < w - 1, B i ≠ C (j + 1))

/-- **The Cuccaro adder adds.** `b ← a + b mod 2 ^ w` for every width `w ≥ 2`, with `a` and the
clean ancilla `x` restored (`writeList` touches `b` only). -/
def cuccaroAddStmt : Prop :=
  ∀ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → (a ++ b ++ [x]).Nodup → s x = false →
    run (cuccaroAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s =
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **The reversed list subtracts**: `b ← b - a mod 2 ^ w`. -/
def cuccaroSubStmt : Prop :=
  ∀ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → (a ++ b ++ [x]).Nodup → s x = false →
    run (cuccaroSub b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s =
      writeList b ((toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) % 2 ^ b.length) s

/-- **The ancilla must be clean** (the negative control): with the ancilla in state `1` the
Cuccaro adder does not add. -/
def cuccaroDirtyAncillaStmt : Prop :=
  ∃ (a b : List ℕ) (x : ℕ) (s : ModelBasis),
    a.length = b.length ∧ 2 ≤ b.length ∧ (a ++ b ++ [x]).Nodup ∧ s x = true ∧
    run (cuccaroAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0) x) s ≠
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **Gidney's adder adds**, coherent form: `b ← a + b mod 2 ^ w`, with `a` and all `w - 1`
carry ancillas restored to `0`. -/
def gidneyAddStmt : Prop :=
  ∀ (a b c : List ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → c.length = b.length - 1 → (a ++ b ++ c).Nodup →
    (∀ q ∈ c, s q = false) →
    run (gidneyAdd b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
        (fun i => c.getD (i - 1) 0)) s =
      writeList b ((toNatList a s + toNatList b s) % 2 ^ b.length) s

/-- **The reversed Gidney list subtracts.** -/
def gidneySubStmt : Prop :=
  ∀ (a b c : List ℕ) (s : ModelBasis),
    a.length = b.length → 2 ≤ b.length → c.length = b.length - 1 → (a ++ b ++ c).Nodup →
    (∀ q ∈ c, s q = false) →
    run (gidneySub b.length (fun i => a.getD i 0) (fun i => b.getD i 0)
        (fun i => c.getD (i - 1) 0)) s =
      writeList b ((toNatList b s + (2 ^ b.length - toNatList a s % 2 ^ b.length)) % 2 ^ b.length) s

/-- **The measured form is the coherent form, branch by branch.** The `w - 1` AND uncomputes
make `2 ^ (w - 1)` equally weighted records, and on every one of them the state is the basis
state the coherent list computes, with every carry ancilla returned to `|0⟩`: the `condOnLast`
`CZ` fixups remove the whole outcome dependence. -/
def gidneyMeasuredStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (w : ℕ) (A B C : ℕ → ℕ) (b : qs.Basis),
    2 ≤ w → Layout w A B C → (∀ i < w - 1, RegEncoding.bit (C (i + 1)) b = false) →
      (evalChX (gidneyAddX w A B C) [⟨1, [], qs.ket b⟩]).length = 2 ^ (w - 1) ∧
      ∀ l ∈ evalChX (gidneyAddX w A B C) [⟨1, [], qs.ket b⟩],
        l.st = (((1 : ℂ) / Real.sqrt (2 : ℝ)) ^ (w - 1)) •
          qs.ket (runQ (gidneyAdd w A B C) b)

/-- **The `CZ` fixup is necessary** (the negative control): the same circuit with the
`condOnLast` corrections deleted does not agree with the coherent form on every branch. -/
def gidneyMeasuredNeedsCorrectionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs],
    ∃ (A B C : ℕ → ℕ) (b : qs.Basis),
      Layout 2 A B C ∧ RegEncoding.bit (C 1) b = false ∧
      ∃ l ∈ evalChX
          (.seq (.unitary (toLow (gidHead 0 A B C)))
            (.seq (.unitary (.H (C 1))) (.seq (.measureReset (C 1))
              (.unitary (toLow [QOp.cnot (A 0) (B 0)]))))) [⟨1, [], qs.ket b⟩],
        l.st ≠ ((1 : ℂ) / Real.sqrt (2 : ℝ)) • qs.ket (runQ (gidneyAdd 2 A B C) b)

/-- **The sliced adder is the shifted add.** At the surviving width `w - shift ≥ 2` the
construction performs `dst := dst + 2 ^ shift * src mod 2 ^ w`, the semantics of
`LowGate.AddScaled dst src false shift`: only the surviving bits of `src` are added, and the
bits shifted out of the register do not change the result. -/
def slicedAddStmt : Prop :=
  ∀ (src dst : List ℕ) (x shift : ℕ) (s : ModelBasis),
    src.length = dst.length → 2 ≤ dst.length - shift → (src ++ dst ++ [x]).Nodup →
    s x = false →
    run (slicedAdd dst.length shift false (fun i => src.getD i 0)
        (fun i => dst.getD i 0) x) s =
      writeList dst ((toNatList dst s + 2 ^ shift * toNatList src s) % 2 ^ dst.length) s

/-- The negated source: `dst := dst - 2 ^ shift * src mod 2 ^ w`. -/
def slicedSubStmt : Prop :=
  ∀ (src dst : List ℕ) (x shift : ℕ) (s : ModelBasis),
    src.length = dst.length → 2 ≤ dst.length - shift → (src ++ dst ++ [x]).Nodup →
    s x = false →
    run (slicedAdd dst.length shift true (fun i => src.getD i 0)
        (fun i => dst.getD i 0) x) s =
      writeList dst ((toNatList dst s +
        (2 ^ dst.length - (2 ^ shift * toNatList src s) % 2 ^ dst.length)) % 2 ^ dst.length) s

end ForShor.Lowering.Construct.Adders
