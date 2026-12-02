import ApproxQFT.Model.Bridge

namespace ArithmeticAQFT
open Shor

/-- Retained input/output bit product in turns. Order one supplies the Hadamard sign. -/
def truncTerm (n m x y i j : ℕ) : ℚ :=
  if 0 < n-(i+j) ∧ n-(i+j) ≤ m ∧ x.testBit i ∧ y.testBit j then 1 / 2^(n-(i+j)) else 0

def truncKernelTurns (n m x y : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, truncTerm n m x y i j

noncomputable def turnPhase (u : ℚ) : ℂ := Complex.exp ((2 * Real.pi * (u : ℝ) : ℝ) * Complex.I)

noncomputable def truncKernelState (r : Reg) (m : ℕ) (b : Model.qs.Basis) : Model.State :=
  (1 / Real.sqrt (ASize r : ℝ) : ℂ) • ∑ y : Fin (ASize r),
    turnPhase (truncKernelTurns (regSize r) m (RegEncoding.toNat r b) y.val) •
      Model.qs.ket (RegEncoding.writeNat r y.val b)

theorem turnPhase_add (s t : ℚ) : turnPhase (s+t) = turnPhase s * turnPhase t := by
  unfold turnPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end ArithmeticAQFT
