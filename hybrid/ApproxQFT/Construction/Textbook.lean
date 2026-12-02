import ApproxQFT.Proofs.Permutation

namespace ArithmeticAQFT
open Shor

/-- Descending controls below the target at position `xs.length`.
Angles are rational multiples of π. -/
def textbookControls (xs : List ℕ) (q m : ℕ) : LowGate :=
  let descending := (List.finRange xs.length).reverse
  LowGate.sequence ((descending.filter fun i => xs.length + 1 - i.val ≤ m).map fun i =>
    LowGate.CPhase xs[i.val] q (2 / 2^(xs.length + 1 - i.val)))

/-- Process the highest remaining wire first, leaving the output in reversed wire order. -/
def textbookBody (xs : List ℕ) (m : ℕ) : LowGate :=
  xs.reverseRecOn (motive := fun _ => LowGate) .id fun lower target rest =>
    .seq (.H target) (.seq (textbookControls lower target m) rest)

@[simp] theorem textbookBody_nil (m : ℕ) : textbookBody [] m = .id := by
  simp [textbookBody]

@[simp] theorem textbookBody_snoc (xs : List ℕ) (q m : ℕ) :
    textbookBody (xs ++ [q]) m =
      .seq (.H q) (.seq (textbookControls xs q m) (textbookBody xs m)) := by
  simp [textbookBody]

/-- Textbook truncated QFT with the end-pair swaps on the supplied physical wires. -/
def textbookLadder (r : Reg) (m : ℕ) : LowGate :=
  .seq (textbookBody r.qubits m) (reverseSwaps r.qubits).circuit

end ArithmeticAQFT
