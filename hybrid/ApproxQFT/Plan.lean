import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel

namespace ArithmeticAQFT

open Shor

/-- Backend and provider selections. Compilation functions below expose only implemented domains. -/
inductive PhaseBackend where
  | direct
  | table (lowerer : PhaseProductLowerer)

inductive ProviderChoice where
  | upstreamExact (lowerer : PhaseProductLowerer)
  | directExact
  | triangular (cutoff : ℕ)
  | rectangular (retainedWidth : ℕ) (backend : PhaseBackend)

/-- Logical positions local to each half, in increasing little-endian order. -/
abbrev CrossPair (r : Reg) := Fin (leftReg r).width × Fin (rightReg r).width

namespace CrossPair

def all (r : Reg) : List (CrossPair r) :=
  (List.finRange (leftReg r).width).flatMap fun i =>
    (List.finRange (rightReg r).width).map fun j => (i, j)

theorem mem_all {r : Reg} (p : CrossPair r) : p ∈ all r := by
  rcases p with ⟨i, j⟩
  simp [all]

theorem all_nodup (r : Reg) : (all r).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

def control {r : Reg} (p : CrossPair r) := (leftReg r).get p.1

def target {r : Reg} (p : CrossPair r) := (rightReg r).get p.2

def angle {r : Reg} (p : CrossPair r) : Angle :=
  2 * 2 ^ (p.1.val + p.2.val) / 2 ^ regSize r

theorem angle_pos {r : Reg} (p : CrossPair r) : 0 < p.angle := by
  unfold angle
  positivity

theorem distinct {r : Reg} (p : CrossPair r) : p.control ≠ p.target := by
  have hd := List.disjoint_take_drop r.nodup (le_refl (regSize r / 2))
  intro he
  have hc : p.control ∈ (leftReg r).qubits := List.get_mem _ _
  have ht : p.target ∈ (rightReg r).qubits := List.get_mem _ _
  exact hd hc (he ▸ ht)

theorem control_mem {r : Reg} (p : CrossPair r) : p.control ∈ r.qubits :=
  List.mem_of_mem_take (List.getElem_mem (l := (leftReg r).qubits) _)

theorem target_mem {r : Reg} (p : CrossPair r) : p.target ∈ r.qubits :=
  List.mem_of_mem_drop (List.getElem_mem (l := (rightReg r).qubits) _)

def gate {r : Reg} (p : CrossPair r) : LowGate := LowGate.CPhase p.control p.target p.angle

end CrossPair

/-- The indices enforce both child layouts even on shuffled physical registers. -/
inductive QFTPlan : Reg → Type where
  | empty (r : Reg) (h : regSize r = 0) : QFTPlan r
  | singleton (r : Reg) (h : regSize r = 1) : QFTPlan r
  | split (r : Reg) (h : 2 ≤ regSize r) (right : QFTPlan (rightReg r))
      (pairs : List (CrossPair r)) (left : QFTPlan (leftReg r)) : QFTPlan r

theorem child_widths_lt (r : Reg) (h : 2 ≤ regSize r) :
    regSize (rightReg r) < regSize r ∧ regSize (leftReg r) < regSize r := by
  simp only [regSize_rightReg, regSize_leftReg]
  omega

def directPlan (r : Reg) : QFTPlan r :=
  if h₀ : regSize r = 0 then .empty r h₀
  else if h₁ : regSize r = 1 then .singleton r h₁
  else .split r (by omega) (directPlan (rightReg r)) (CrossPair.all r) (directPlan (leftReg r))
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

def phaseProgram {r : Reg} (pairs : List (CrossPair r)) : LowGate :=
  LowGate.sequence (pairs.map CrossPair.gate)

/-- Middle-phase emitters receive both physical half-register views through the parent index. -/
abbrev MiddleEmitter := (r : Reg) → List (CrossPair r) → LowGate

def directMiddle : MiddleEmitter := fun _ pairs => phaseProgram pairs

/-- Lower the same logical tree with the supplied phase and permutation circuits. -/
def QFTPlan.lowerWith (middle : MiddleEmitter) (perm : Reg → ℕ → LowGate) {r : Reg} : QFTPlan r → LowGate
  | .empty .. => .id
  | .singleton r h => .H (r.lowQubit (by omega))
  | .split r _ right pairs left =>
      .seq (right.lowerWith middle perm) (.seq (middle r pairs)
        (.seq (left.lowerWith middle perm) (perm r (regSize r / 2))))

def lowerPlan {r : Reg} (p : QFTPlan r) : LowGate := p.lowerWith directMiddle .RadixReverse

theorem phaseProgram_owned {r : Reg} (pairs : List (CrossPair r)) :
    (phaseProgram pairs).usedQubits ⊆ r.qubits.toFinset := by
  induction pairs with
  | nil => simp [phaseProgram, LowGate.sequence, LowGate.usedQubits]
  | cons p ps ih =>
    simp only [phaseProgram, List.map_cons, LowGate.sequence, LowGate.usedQubits, Finset.union_subset_iff]
    refine ⟨?_, ih⟩
    simp [CrossPair.gate, LowGate.CPhase, p.distinct, LowGate.usedQubits]
    exact Finset.insert_subset (List.mem_toFinset.mpr p.control_mem)
      (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr p.target_mem))

theorem lowerPlan_owned {r : Reg} (p : QFTPlan r) :
    (lowerPlan p).usedQubits ⊆ r.qubits.toFinset := by
  induction p with
  | empty => simp [lowerPlan, QFTPlan.lowerWith, LowGate.usedQubits]
  | singleton r h =>
    simp [lowerPlan, QFTPlan.lowerWith, LowGate.usedQubits, Reg.lowQubit]
  | split r h right pairs left ihr ihl =>
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    exact Finset.union_subset (ihr.trans hr) (Finset.union_subset (phaseProgram_owned pairs)
      (Finset.union_subset (ihl.trans hl) (Finset.Subset.refl _)))

end ArithmeticAQFT
