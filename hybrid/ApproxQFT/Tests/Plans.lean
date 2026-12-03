import ApproxQFT.Construction.Exact
import ApproxQFT.Construction.DirectExact
import ApproxQFT.Construction.Realized
import ApproxQFT.Proofs.Resources

namespace ArithmeticAQFT.PlanChecks

open Shor

private def leafPolicy : ShorLoweringPolicy := { bands := [], sorted := by simp }
private theorem admissible : leafPolicy.Admissible := by simp [ShorLoweringPolicy.Admissible, leafPolicy]
private abbrev leafLowerer : PhaseProductLowerer := PhaseProductLowerer.ofPolicy leafPolicy

private def two : Reg := ⟨[9, 2], by decide +kernel⟩
private def three : Reg := ⟨[7, 19, 2], by decide +kernel⟩

example : ¬ ∃ r : Reg, r.qubits = [9, 9] := by
  rintro ⟨r, hr⟩
  simpa [hr] using r.nodup

example : lowerPlan (directPlan Reg.empty) = LowGate.id := by
  rw [directPlan]
  rfl

example : lowerPlan (directPlan (Reg.singleton 9)) = LowGate.H 9 := by
  rw [directPlan]
  rfl

example : (CrossPair.all three).map (fun p => (p.control, p.target, p.angle)) =
    [(7, 19, 1/4), (7, 2, 1/2)] := by decide +kernel

-- Inspect the emitted ordering, including the actual odd-width radix argument.
private def hAndRadixTrace : LowGate → List (Sum ℕ (List ℕ × ℕ))
  | .seq u v => hAndRadixTrace u ++ hAndRadixTrace v
  | .H q => [.inl q]
  | .RadixReverse r a => [.inr (r.qubits, a)]
  | _ => []

example : hAndRadixTrace (lowerPlan (directPlan three)) =
    [.inl 2, .inl 19, .inr ([19, 2], 1), .inl 7, .inr ([7, 19, 2], 1)] := by decide +kernel

-- For each one-hot input, the old low bit moves last; 19 and 2 move down one slot.
example : ([7, 19, 2] : List ℕ).map (fun q =>
    Model.mToNat three (radixReverseBasis three 1 (fun i => decide (i = q)))) = [4, 1, 2] := by
  decide

example : (upstreamAbstractModel leafPolicy).radixReverse two 1 = {} := by decide +kernel
example : (fixedWireBlockSwapModel leafPolicy).radixReverse two 1 = { cnot := 3 } := by decide +kernel

example : upstreamAbstractReport leafPolicy (directPlan two) = { h := 2, cnot := 2, rz := 3 } := by decide +kernel
example : fixedWireBlockSwapReport leafPolicy (directPlan three) =
    { h := 3, cnot := 15, rz := 9 } := by decide +kernel
example : LowGate.gateCount (fixedWireBlockSwapModel leafPolicy).toCostModel
    (lowerPlan (directPlan three)) = 27 := by decide +kernel
-- Two sequential supplied macro leaves reuse one temporary negation ancilla.
example : (planResourcesWith leafPolicy.resourceModel (fun r _ => .Negate (ExtReg.ofReg r))
    (fun _ _ => .id) (directPlan three)).cleanAnc = 1 := by decide +kernel
example : (logicalCPHistogram (directPlan two)).count (1/2) = 1 := by decide +kernel
example : (phaseHistogram (lowerPlan (directPlan two))).count (1/4) = 2 ∧
    (phaseHistogram (lowerPlan (directPlan two))).count (-(1/4)) = 1 := by decide +kernel
example : (phaseHistogram (lowerPlan (directPlan two)).adj).count (-(1/4)) = 2 := by decide +kernel
example : phaseOccurrences (lowerPlan (directPlan three)) = 9 ∧
    distinctPhaseAngles (lowerPlan (directPlan three)) = 4 := by decide +kernel
example : (phaseHistogram (LowGate.CPhase 9 2 0)).count 0 = 3 := by decide +kernel

-- The third reserve bit is an unrestricted spectator of the upstream exact provider.
private def exactReg : ExtReg :=
  ExtReg.withReserve two ⟨[14, 6, 27], by decide +kernel⟩ (by simp [Shor.Disjoint, two])
private theorem reserveOK : leafLowerer.QFTReserveOK exactReg := ⟨by decide +kernel⟩
example : exactReserve leafLowerer exactReg = [14, 6] := by decide +kernel
private noncomputable def exactExample := exactProvider leafLowerer admissible exactReg reserveOK
example : exactExample.provider.bound = 0 := rfl
example : exactExample.provider.circuit = leafLowerer.lowerQFT exactReg reserveOK := rfl
-- Lowering the signed two-by-two leaf includes both clean sign bits in the emitted census.
example : LowGate.resources leafPolicy.resourceModel (leafLowerer.lowerQFT exactReg reserveOK) =
    { h := 2, cnot := 8, rz := 12 } := by decide +kernel
example : Model.ket (fun q => decide (q = 27)) ∈ exactExample.provider.ready := by
  rw [exactExample.ready_eq]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  change ∀ q ∈ exactReserve leafLowerer exactReg, decide (q = 27) = false
  rw [show exactReserve leafLowerer exactReg = [14, 6] by decide +kernel]
  simp

private def four : Reg := ⟨[31, 5, 8, 2], by decide +kernel⟩

example : balancedSwaps Reg.empty = [] := by decide +kernel
example : balancedSwaps (Reg.singleton 9) = [] := by decide +kernel
example : balancedSwaps two = [(9,2)] := by decide +kernel
example : balancedSwaps three = [(19,2), (7,2)] := by decide +kernel
example : balancedSwaps four = [(31,8), (5,2)] := by decide +kernel
example : LowGate.resources leafPolicy.resourceModel (balancedPermutation two) =
    { cnot := 3 } := by decide +kernel
example : LowGate.resources leafPolicy.resourceModel (balancedPermutation three) =
    { cnot := 6 } := by decide +kernel
example : LowGate.resources leafPolicy.resourceModel (balancedPermutation four) =
    { cnot := 6 } := by decide +kernel
example (b : Model.ModelBasis) :
    (balancedSwaps three).run b 27 = b 27 := by
  have h := (blockSwaps_action (leftReg three).qubits (rightReg three).qubits
    (by decide +kernel) b).2
  exact h 27 (by decide +kernel)
example (ψ : Model.State) :
    evalLowCLM (directExactProvider exactReg).provider.circuit.adj ψ =
      evalHighCLM (.adj (.QFT exactReg)) ψ := by
  have ready : ψ ∈ (directExactProvider exactReg).provider.ready := by
    rw [(directExactProvider exactReg).ready_eq]
    exact Submodule.mem_top
  have h := (directExactProvider exactReg).provider.inverse_error ψ ready
  rw [evalLowCLM_apply, evalHighCLM_apply]
  simpa only [directExactProvider_bound, Rat.cast_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using h

#print axioms eval_phaseProgram_ket
#print axioms unsignedTerm_sum
#print axioms eval_fullPhase_ket
#print axioms eval_direct_split
#print axioms eval_directPlan
#print axioms directExactProvider
#print axioms directExactProvider_circuit
#print axioms directExactProvider_bound
#print axioms eval_swapCircuit_ket
#print axioms WireSwaps.eval_ket
#print axioms WireSwaps.run_append
#print axioms WireSwaps.resources
#print axioms reverseSwaps_cons_append
#print axioms reverseSwaps_action
#print axioms reverseSwaps_length
#print axioms matchedSwaps_action
#print axioms blockSwaps_action
#print axioms balancedSwaps_basis
#print axioms balancedSwaps_length
#print axioms eval_balancedPermutation
#print axioms balancedPermutation_resources
#print axioms eval_realizedPlan
#print axioms realizedReport_eq
#print axioms CrossPair.mem_all
#print axioms CrossPair.all_nodup
#print axioms CrossPair.angle_pos
#print axioms CrossPair.distinct
#print axioms child_widths_lt
#print axioms phaseProgram_owned
#print axioms lowerPlan_owned
#print axioms exactReserve_disjoint
#print axioms workspaceClean_iff
#print axioms blockMap_preserves_reserve
#print axioms inverseQFT_preserves_reserve
#print axioms exactProvider
#print axioms exactProvider_circuit
#print axioms exactProvider_bound
#print axioms exactExample
#print axioms planResourcesWith_eq
#print axioms planResources_eq
#print axioms resources_total_eq_gateCount
#print axioms planResources_gateCount
#print axioms phaseHistogram_adjoint
#print axioms cphase_histogram
#print axioms cphase_resources
#print axioms phaseOccurrences_upstream
#print axioms phaseOccurrences_fixedWire

end ArithmeticAQFT.PlanChecks
