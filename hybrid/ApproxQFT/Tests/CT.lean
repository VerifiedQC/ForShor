import ApproxQFT.Model.Certificates
import ApproxQFT.Proofs.CTCounts

namespace ArithmeticAQFT.CTChecks
open Shor

private def r4 : Reg := ⟨[13, 2, 7, 4], by decide +kernel⟩
private def r5 : Reg := ⟨[13, 2, 7, 9, 4], by decide +kernel⟩
private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }

example : phaseResidual 2 2 1 1 = 5/16 ∧ phaseResidual 2 2 2 2 = 0 := by decide +kernel
example : leadingPlan Reg.empty 1 = .empty Reg.empty rfl := by rw [leadingPlan]; rfl
example : lowerPlan (leadingPlan (Reg.singleton 7) 1) = LowGate.H 7 := by rw [leadingPlan]; rfl
example : ctAdmits 0 1 0 ∧ ctAdmits 1 1 0 ∧ ctAdmits 4 2 0 := by decide +kernel
example : ctAdmits 4 0 2 = false ∧ ctAdmits 4 2 (-1/9) = false ∧
    ctAdmits 4 1 (55/28) ∧ ctAdmits 4 1 (55/28 - 1/1000000) = false := by decide +kernel
example : (logicalCPHistogram (leadingPlan r5 2)).card = 8 ∧
    (logicalCPHistogram (truncPlan r5 4)).card = 9 := by decide +kernel
example : (logicalCPHistogram (leadingPlan r4 1)).count (1/2) = 3 ∧
    (phaseHistogram (lowerPlan (leadingPlan r4 1))).count (1/4) = 6 ∧
    (phaseHistogram (lowerPlan (leadingPlan r4 1))).count (-1/4) = 3 := by decide +kernel
example : upstreamAbstractReport P (leadingPlan r4 1) = { h := 4, cnot := 9, rz := 9 } ∧
    fixedWireBlockSwapReport P (leadingPlan r4 1) = { h := 4, cnot := 18, rz := 9 } := by decide +kernel
example : ctCPCount 2048 17 = 49951 := by decide +kernel
example : (ctAngleSupport 2048 17).card = 33 := by decide +kernel
example : (ctSignedSupport 2048 17).card = 66 := by decide +kernel
example (r : ExtReg) (t : ℕ) (ψ : Model.State) :
    ‖evalLowCLM (lowerPlan (leadingPlan r.active t)).adj ψ - evalHighCLM (.adj (.QFT r)) ψ‖ ≤
      (ctBound (regSize r.active) t : ℝ) * ‖ψ‖ := by
  let D := ctProvider r t
  exact D.provider.inverse_error ψ (by rw [D.ready_eq]; exact Submodule.mem_top)

#print axioms leadingPlan
#print axioms leadingPairs_nodup
#print axioms leadingPairs_length
#print axioms leadingPlan_full
#print axioms highPart_add_rem
#print axioms residual_mono
#print axioms residual_expansion
#print axioms phaseResidual_max
#print axioms leadingTerm_sum
#print axioms eval_leadingMiddle_ket
#print axioms eval_productMiddle_ket
#print axioms retained_chord
#print axioms leadingMiddle_error
#print axioms ctBound_split
#print axioms ctTail_full
#print axioms ctBound_nonneg
#print axioms ctAdmits
#print axioms directPhaseProvider
#print axioms ct_direct_error
#print axioms ct_error
#print axioms ctProvider
#print axioms ctProvider_owned
#print axioms ctProvider_circuit
#print axioms ctProvider_bound
#print axioms eval_ct_full
#print axioms ct_logicalCPCount
#print axioms leadingPairs_orders
#print axioms ct_angleSupport
#print axioms ct_phaseHistogram
#print axioms ct_phaseOccurrences
#print axioms ct_signedSupport
#print axioms ct_gateCount
#print axioms realizedReport_eq

end ArithmeticAQFT.CTChecks
