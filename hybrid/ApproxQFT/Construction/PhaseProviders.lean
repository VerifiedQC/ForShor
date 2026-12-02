import ApproxQFT.Proofs.PhaseResidual

namespace ArithmeticAQFT
open Shor

/-- A middle backend implements the retained product exactly on clean reserve inputs.
The ket on the right returns every reserve and spectator to its input assignment. -/
structure RetainedPhaseProvider (r : Reg) (t : ℕ) (reserve : List ℕ) where
  circuit : LowGate
  owned : circuit.usedQubits ⊆ r.qubits.toFinset ∪ reserve.toFinset
  exact_on_clean : ∀ b : Model.qs.Basis, (∀ q ∈ reserve, RegEncoding.bit q b = false) →
    evalLowCLM circuit (Model.ket b) =
      turnPhase (retainedTurns (leftReg r).width (rightReg r).width t t
        (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)) • Model.ket b

def directPhaseProvider (r : Reg) (t : ℕ) : RetainedPhaseProvider r t [] where
  circuit := phaseProgram (leadingPairs r t)
  owned := by simpa using phaseProgram_owned (leadingPairs r t)
  exact_on_clean := fun b _ => eval_leadingMiddle_ket r t b

end ArithmeticAQFT
