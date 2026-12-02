import Hybrid.CircuitIR
import Hybrid.CTProvider
import Hybrid.Construction

namespace Hybrid
open Shor

def Encodable (g : LowGate) : Prop := ∃ t : CircuitIR, CircuitIR.encode g = some t

namespace Encodable

theorem seq {a b : LowGate} (ha : Encodable a) (hb : Encodable b) : Encodable (a ;; b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨.seq x y,by simp [CircuitIR.encode,hx,hy]⟩

theorem adj {a : LowGate} (ha : Encodable a) : Encodable a.adj := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨.adj x,by simp [CircuitIR.encode,hx]⟩

theorem physical (p : PhaseProduct.Physical.Circuit Nat) : Encodable (lowerPhysical p) := by
  induction p with
  | nil => exact ⟨.id,rfl⟩
  | cons g p ih =>
    apply Encodable.seq _ ih
    cases g <;> simp [Encodable,StreamedComparator.ForShor.lowerPhaseGate,CircuitIR.encode]

theorem resolver (R : CTResolver) (x z : Reg) (θ : Angle) : Encodable (R.middle x z θ) := by
  by_cases h : Shor.Disjoint x z
  · rw [R.middle_of_disjoint x z θ h]
    exact physical _
  · rw [R.middle_of_overlap x z θ h]
    exact ⟨.id,rfl⟩

theorem ct (m : Middle) (hm : ∀ x z θ, Encodable (m x z θ)) (a : ℤ) (r : Reg) :
    Encodable (scaledCT m a r) := by
  rw [scaledCT]
  split
  · exact ⟨.id,rfl⟩
  · split
    · exact ⟨.h _,rfl⟩
    · exact (ct m hm a _).seq ((hm _ _ _).seq ((ct m hm a _).seq ⟨.radix _ _,rfl⟩))
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]; apply Nat.sub_lt (by omega); exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]; exact Nat.div_lt_self (by omega) (by decide)

theorem split (m : Middle) (hm : ∀ x z θ, Encodable (m x z θ)) (a : ℤ) (x high z : Reg) :
    Encodable (splitTransferWithHigh m a x high z) := by
  have f := ct m hm 1 z
  have l := (ct m hm a x).seq (ct m hm 1 x).adj
  unfold splitTransferWithHigh
  split
  · exact f.seq ((hm _ _ _).seq (l.seq ((hm _ _ _).seq f.adj)))
  · exact f.seq (((hm _ _ _).seq (hm _ _ _)).seq (l.seq ((hm _ _ _).seq f.adj)))

theorem comparator (R : CTResolver) (l : Layout) (M : Nat) :
    Encodable (streamedComparator R.middle l M) := by
  have c : Encodable (maskedCopy l) :=
    (show Encodable (.X l.top) from ⟨.x _,rfl⟩).seq
      ((show Encodable (.Toffoli l.top l.helper l.flag) from ⟨.ccx _ _ _,rfl⟩).seq ⟨.x _,rfl⟩)
  have b := split R.middle (resolver R) (-(M:ℤ)) l.lowWork l.highWork l.accum
  exact c.seq (b.seq (c.seq b.adj))

theorem gradient (wires : List Nat) (rate : ℚ) : Encodable (gradientWires wires rate) := by
  induction wires generalizing rate with
  | nil => exact ⟨.id,rfl⟩
  | cons q qs ih => exact (show Encodable (.Phase q (2*rate)) from ⟨.phase _ _,rfl⟩).seq (ih _)

theorem step3 (R : CTResolver) {data : Reg} {helper flag : Nat}
    (l : Step3.Layout data helper flag) (N : Nat) : Encodable (Step3.step3 R.middle l N) := by
  have f := ct R.middle (resolver R) 1 (Step3.wide l)
  have a := f.seq ((gradient (Step3.wide l).qubits ((-(N:ℤ):ℚ)/ASize (Step3.wide l))).seq f.adj)
  have c : Encodable (.CNOT helper flag) := ⟨.cx _ _,rfl⟩
  have cmp := (c.seq (a.seq (c.seq a.adj))).seq (show Encodable (.X flag) from ⟨.x _,rfl⟩)
  have fs := ct R.middle (resolver R) 1 data
  exact cmp.seq (fs.seq ((resolver R (qubitReg flag) data _).seq fs.adj))

#print axioms step3
#print axioms physical
#print axioms ct
#print axioms split
#print axioms comparator
end Encodable
end Hybrid
