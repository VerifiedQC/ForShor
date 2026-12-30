import ForShor.Lowering.Construct.GidneyIncrement
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement

/-!
# Gidney's increment: the correctness statements

The exact counts, the wire support, the frame and the validator obligation of
`ForShor/Lowering/Construct/GidneyIncrement.lean` are proved there. What is stated here, and not
yet proved, is the circuit's action: that it increments, and that the borrowed ancilla comes back
in whatever state it was given, including an entangled one.

Each statement is a `Prop` about the library's classical `Shor.AF.Quotient.run` on
`Model.ModelBasis`. That is enough for every semantics: `Construct.Basic.bits_runQ` says the bits
after the lowered list at any `LowerGateClass qs` are `run` of the bits before, and
`Construct.Basic.evalL_toLow_ket` carries a basis ket to a basis ket, so a proof of the statements
below is a proof about the circuit at every `QSemantics`.

The borrowed ancilla is handled by the shape of the conclusion rather than by a hypothesis on its
value: the result is `writeList v _ b`, which differs from `b` only on the register's own qubits,
so `anc` holds exactly what it held, whatever that was, and no other qubit moves either
(`GidneyIncrement.increment_frame` proves the "no other qubit" half outright).

Reference circuit and reference checks: Craig Gidney, "Constructing Large Increment Gates", 2015,
`https://algassert.com/circuits/2015/06/12/Constructing-Large-Increment-Gates.html`; Barenco et
al., arXiv:quant-ph/9503016, Lemmas 7.2/7.3; Cuccaro et al., arXiv:quant-ph/0410184. The two
statements below were checked by exhaustive classical simulation of the same gate list over every
register value and both ancilla values for every width from 1 to 14, and on random and long-carry
inputs at larger widths.
-/

namespace ForShor.Lowering.Construct.GidneyIncrement

open Shor Shor.AF.Quotient

/-- **The increment is `x ↦ x + 1 (mod 2 ^ n)`**, for a register of any width whose qubits and
ancilla are distinct, from any state of the ancilla and of the register. -/
def IncrementCorrectStmt : Prop :=
  ∀ (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis), (v ++ [anc]).Nodup → 1 ≤ v.length →
    run (increment v anc) b = writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b

/-- **The negation is `x ↦ -x (mod 2 ^ n)`**, under the same hypotheses. -/
def NegateCorrectStmt : Prop :=
  ∀ (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis), (v ++ [anc]).Nodup → 1 ≤ v.length →
    run (negate v anc) b =
      writeList v ((2 ^ v.length - Model.toNatList v b % 2 ^ v.length) % 2 ^ v.length) b

/-- The multi-controlled NOT of the construction is correct for any number of borrowed bits: with
at least `ctrls.length - 2` of them it is the library's `mcx`, and the split branch agrees. -/
def McxGCorrectStmt : Prop :=
  ∀ (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (b : Model.ModelBasis),
    (ctrls ++ t :: borrow).Nodup → 1 ≤ borrow.length →
    run (mcxG ctrls t borrow) b = Function.update b t (xor (b t) (ctrls.all b))

/-- The ripple adder of the construction adds: `b ← b + a + c (mod 2 ^ b.length)`, with the carry
chain `c :: a` returned unchanged. -/
def CuccaroAddCorrectStmt : Prop :=
  ∀ (c : ℕ) (a bw : List ℕ) (b : Model.ModelBasis), (c :: a ++ bw).Nodup →
    1 ≤ a.length → a.length + 1 = bw.length →
    run (cuccaroAdd c a bw) b =
      writeList bw ((Model.toNatList bw b + Model.toNatList a b +
        (if b c then 1 else 0)) % 2 ^ bw.length) b

/-- The borrowed-bit increment increments, for any values of the borrowed garbage and carry. -/
def IncBorrowedCorrectStmt : Prop :=
  ∀ (v borrow : List ℕ) (b : Model.ModelBasis), (v ++ borrow).Nodup → 2 ≤ v.length →
    v.length ≤ borrow.length →
    run (incBorrowed v borrow) b = writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b

end ForShor.Lowering.Construct.GidneyIncrement
