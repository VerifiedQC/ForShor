/-
Provenance (W1 task T13, qubits of the phase triple products). New. The two lowerer-footprint bullets are copied
from ForShor's `PTP.AF.shaved_qubits` (`PhaseTripleProduct/AF/Proofs.lean`, 7cbf0752d), which states the same fact
for the signed `lower` (flags `true`). 
-/
import ForShor.Extensions.W1.PTP

/-!
# W1: U1 and U5 touch only their three operands (T13)

`ptpU` (flags `false`) uses only the qubits of its three operands, so at most `|X| + |Y| + |Z|`:
- U1 uses `2048 + 2048 + 2106` qubits;
- U5 uses `2049 + 2048 + 2106` qubits;

all of them already owned by the window: the table words, the data with its carry, and the work register. No
ancilla is used. `ptpU_qubits`, `ptpU_card`.
-/

namespace Shor.W1.PTP

open Shor Shor.PTP Shor.PTP.AF

theorem ptpU_qubits (Pt : PTPPolicy) (P : ShorLoweringPolicy) (a : Angle) (X Y Z : Reg) :
    LowGate.usedQubits (ptpU Pt P a X Y Z) ⊆ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset := by
  refine lowerFuel_qubits Pt (PhaseProductLowerer.ofPolicyShaved P) ?_ ?_ _ a X Y Z false false false
  · intro θ x z p hp
    exact (Shor.AFP3.n7_shape P θ x z _ _ rfl).2.2.2 ((x.active.qubits ++ z.active.qubits).toFinset)
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq]))
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq])) p hp
  · intro c θ x z p hp
    exact (Shor.AFP3.n7_cshape P c θ x z _ _ rfl).2.2.2 ((c :: (x.active.qubits ++ z.active.qubits)).toFinset)
      (by simp)
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq]))
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq])) p hp

theorem ptpU_card (Pt : PTPPolicy) (P : ShorLoweringPolicy) (a : Angle) (X Y Z : Reg) :
    (LowGate.usedQubits (ptpU Pt P a X Y Z)).card ≤ X.width + Y.width + Z.width := by
  refine (Finset.card_le_card (ptpU_qubits Pt P a X Y Z)).trans ((List.toFinset_card_le _).trans ?_)
  simp [Reg.width]; omega

end Shor.W1.PTP

/-- info: 'Shor.W1.PTP.ptpU_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.PTP.ptpU_card
