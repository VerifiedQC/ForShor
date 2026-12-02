import ApproxQFT.Proofs.Truncation
import ApproxQFT.Proofs.TextbookKernel
import ApproxQFT.Construction.Realized

namespace ArithmeticAQFT.TruncatedChecks
open Shor

private def r4 : Reg := ⟨[13, 2, 7, 4], by decide +kernel⟩
private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }

example : truncCPCount 4 2 = 3 := by decide +kernel
example : truncCPCount 4 4 = 6 := by decide +kernel
example : truncCPCount 2048 21 = 40750 := by rw [truncCPCount_closed] <;> decide +kernel
example : truncTail 4 2 = 5/16 := by decide +kernel
example : truncTail 4 4 = 0 ∧ truncTail 4 9 = 0 := by decide +kernel
example : truncAdmits 0 1 0 ∧ truncAdmits 4 4 0 ∧ truncAdmits 4 9 0 := by decide +kernel
example : truncAdmits 4 2 0 = false ∧ truncAdmits 4 4 (-1/9) = false ∧
    truncAdmits 4 0 2 = false := by decide +kernel
example : truncAdmits 4 2 (55/28) ∧ truncAdmits 4 2 (55/28 - 1/1000000) = false := by decide +kernel
example : (logicalCPHistogram (truncPlan r4 2)).count (1/2) = 3 ∧
    (phaseHistogram (lowerPlan (truncPlan r4 2))).count (1/4) = 6 ∧
    (phaseHistogram (lowerPlan (truncPlan r4 2))).count (-1/4) = 3 := by decide +kernel
example : phaseOccurrences (lowerPlan (truncPlan r4 2)) = 9 ∧
    distinctPhaseAngles (lowerPlan (truncPlan r4 2)) = 2 := by decide +kernel
example : upstreamAbstractReport P (truncPlan r4 2) = { h := 4, cnot := 9, rz := 9 } ∧
    fixedWireBlockSwapReport P (truncPlan r4 2) = { h := 4, cnot := 18, rz := 9 } := by decide +kernel
example : lowerPlan (truncPlan Reg.empty 1) = LowGate.id := by rw [truncPlan]; rfl
example : lowerPlan (truncPlan (Reg.singleton 7) 1) = LowGate.H 7 := by rw [truncPlan]; rfl
example : truncKernelTurns 3 2 1 1 = 0 ∧ truncKernelTurns 3 2 1 2 = 1/4 := by decide +kernel
example (r : ExtReg) (m : ℕ) (ψ : Model.State) :
    ‖evalLowCLM (lowerPlan (truncPlan r.active m)).adj ψ - evalHighCLM (.adj (.QFT r)) ψ‖ ≤
      (truncBound (regSize r.active) m : ℝ) * ‖ψ‖ := by
  let D := truncProvider r m
  exact D.provider.inverse_error ψ (by rw [D.ready_eq]; exact Submodule.mem_top)
example (r : Reg) (m : ℕ) : (lowerPlan (truncPlan r m)).usedQubits ⊆ r.qubits.toFinset :=
  lowerPlan_owned _

#print axioms diagonal_error
#print axioms deleted_cphase_error
#print axioms truncPlan
#print axioms truncTail
#print axioms truncBound
#print axioms truncAdmits
#print axioms trunc_exact_limit
#print axioms truncTail_full
#print axioms truncTail_nonneg
#print axioms truncBound_nonneg
#print axioms truncPlan_saturates
#print axioms trunc_count_at
#print axioms trunc_histogram
#print axioms trunc_phaseHistogram
#print axioms trunc_logicalCPCount
#print axioms trunc_gateCount
#print axioms truncCPCount_closed
#print axioms truncTail_closed
#print axioms truncAdmits_zero_iff
#print axioms truncAdmits_negative
#print axioms GateError.seq
#print axioms mask_phase_error
#print axioms trunc_error
#print axioms truncProvider
#print axioms truncProvider_bound
#print axioms truncProvider_circuit
#print axioms truncTerm
#print axioms truncKernelTurns
#print axioms turnPhase
#print axioms truncKernelState
#print axioms turnPhase_add
#print axioms truncKernel_split
#print axioms eval_truncMiddle_ket
#print axioms eval_truncPlan_kernel

private def shuffled : Reg := ⟨[13, 2, 7], by decide +kernel⟩

example : textbookLadder Reg.empty 1 = .seq .id .id := by
  simp [textbookLadder, Reg.empty, reverseSwaps, WireSwaps.circuit, LowGate.sequence]

example : textbookLadder (Reg.singleton 7) 1 = .seq (.seq (.H 7) (.seq .id .id)) .id := by
  rw [textbookLadder, show (Reg.singleton 7).qubits = [] ++ [7] from rfl,
    textbookBody_snoc, textbookBody_nil]
  simp [reverseSwaps, WireSwaps.circuit, LowGate.sequence, textbookControls]

/-- Full three-wire retention pins both descending control order and the physical end swap. -/
example : textbookLadder shuffled 3 =
    .seq (.seq (.H 7) (.seq (LowGate.sequence [LowGate.CPhase 2 7 (1/2), LowGate.CPhase 13 7 (1/4)])
      (.seq (.H 2) (.seq (LowGate.sequence [LowGate.CPhase 13 2 (1/2)])
        (.seq (.H 13) (.seq .id .id)))))) (LowGate.sequence [swapCircuit 13 7]) := by
  rw [textbookLadder, show shuffled.qubits = [13,2] ++ [7] from rfl, textbookBody_snoc,
    show [13,2] = [13] ++ [2] from rfl, textbookBody_snoc,
    show [13] = [] ++ [13] from rfl, textbookBody_snoc, textbookBody_nil]
  have hs : reverseSwaps [13,2,7] = [(13,7)] := by
    change reverseSwaps (13 :: ([2] ++ [7])) = _
    rw [reverseSwaps_cons_append]
    simp [reverseSwaps]
  rw [show ([] ++ [13] ++ [2] ++ [7] : List ℕ) = [13,2,7] from rfl, hs]
  rw [show (1/2 : Angle) = 2/2^2 by norm_num, show (1/4 : Angle) = 2/2^3 by norm_num]
  rfl

example : textbookControls [13,2] 7 1 = .id := by rfl
example : textbookControls [13,2] 7 2 = LowGate.sequence [LowGate.CPhase 2 7 (1/2)] := by
  rw [show (1/2 : Angle) = 2/2^2 by norm_num]
  rfl

example (b : Model.qs.Basis) : evalLowCLM (textbookLadder Reg.empty 1) (Model.qs.ket b) =
    truncKernelState Reg.empty 1 b := eval_textbookLadder_kernel _ _ (by decide) _
example (q : ℕ) (b : Model.qs.Basis) : evalLowCLM (textbookLadder (Reg.singleton q) 1) (Model.qs.ket b) =
    truncKernelState (Reg.singleton q) 1 b := eval_textbookLadder_kernel _ _ (by decide) _
example (b : Model.qs.Basis) : evalLowCLM (textbookLadder shuffled 1) (Model.qs.ket b) =
    truncKernelState shuffled 1 b := eval_textbookLadder_kernel _ _ (by decide) _
example (ψ : Model.State) : evalLowCLM (textbookLadder shuffled 3) ψ =
    evalLowCLM (lowerPlan (truncPlan shuffled 3)) ψ := eval_textbookLadder_eq_truncPlan _ _ (by decide) _
example (r : Reg) (m : ℕ) (hm : 1 ≤ m) (ψ : Model.State) :
    evalLowCLM (textbookLadder r m).adj ψ = evalLowCLM (lowerPlan (truncPlan r m)).adj ψ :=
  eval_textbookLadder_adj_eq_truncPlan r m hm ψ

#print axioms textbookControls
#print axioms textbookBody
#print axioms textbookLadder
#print axioms eval_textbookLadder_kernel
#print axioms eval_textbookLadder_eq_truncPlan
#print axioms eval_textbookLadder_adj_eq_truncPlan

end ArithmeticAQFT.TruncatedChecks
