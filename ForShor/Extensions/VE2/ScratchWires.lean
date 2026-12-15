import ForShor.Extensions.VE2.LoweredLayout

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)

def auxScratch (s : Setup η) :=
  s.fq :: (s.w.anc.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits)

def scratchWires (i : ℕ) := R.hp.qubits ++ R.bank.qubits ++ [R.flag] ++ auxScratch (S i)

/-- No additional zero requirement at a successor window. -/
def SharedScratch : Prop := ∀ i, i + 1 < R.sched.length → R.scratchWires S (i + 1) ⊆ R.scratchWires S i

end Shor.VE2.Native.RunLayout
