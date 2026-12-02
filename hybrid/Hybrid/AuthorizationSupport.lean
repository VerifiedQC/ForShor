import Hybrid.LoanSchedule

namespace Hybrid
open Shor PhaseProduct.Physical

/-- Scoped chronological authorization constrains every literal addressed
identity, including each matched adjoint and every nested provider trace. -/
theorem QuantumAuthorized.support {e : Authority Nat} {g : LowGate} (h : QuantumAuthorized e g) :
    ∀ q ∈ g.usedQubits, q ∈ e.access := by
  induction h with
  | id => simp [LowGate.usedQubits]
  | seq ha hb ia ib =>
    intro q hq
    exact (Finset.mem_union.mp hq).elim (ia q) (ib q)
  | adj ha ih => exact ih
  | h q ha hc =>
    intro i hi
    have he : i = q := by simpa [LowGate.usedQubits] using hi
    exact he ▸ ha
  | radix r k hr =>
    intro q hq
    exact (hr q (List.mem_toFinset.mp hq)).1
  | physical u hu =>
    intro q hq
    apply hu.2.1
    cases u <;> simpa [StreamedComparator.ForShor.lowerPhaseGate,LowGate.usedQubits,
      PhaseProduct.Physical.Gate.address] using hq
  | phase p =>
    exact lowerPhysical_confined (fun u hu => (Trace.permitted p.authorized u hu).2.1)

#print axioms QuantumAuthorized.support
end Hybrid
