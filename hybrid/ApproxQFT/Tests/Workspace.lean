import ApproxQFT.Proofs.TableResources

namespace ArithmeticAQFT.TablePhaseChecks
open Shor

private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }
private theorem hP : P.Admissible := by simp [ShorLoweringPolicy.Admissible, P]
private abbrev L : PhaseProductLowerer := PhaseProductLowerer.ofPolicy P
private def r3 : Reg := ⟨[7,2,11], by decide⟩
private def r5 : Reg := ⟨[7,2,11,5,9], by decide⟩
private def pool : Reg := ⟨[13,17], by decide⟩
private def e3 := ExtReg.withReserve r3 pool (by simp [Shor.Disjoint, r3, pool])
private def e5 := ExtReg.withReserve r5 pool (by simp [Shor.Disjoint, r5, pool])
private def eShort := ExtReg.withReserve r3 (Reg.singleton 13) (by simp [Shor.Disjoint, r3, Reg.singleton])
private theorem hs3 : TableReserveOK L 2 e3 := ⟨by decide +kernel⟩
private theorem hs5 : TableReserveOK L 2 e5 := ⟨by decide +kernel⟩
private def g3 := tableMiddle hs3.explicitWorkspace (by decide +kernel)
private def g5 := tableMiddle hs5.explicitWorkspace (by decide +kernel)

example : ¬ TableReserveOK L 2 eShort := fun h => (by decide +kernel : ¬
    (tableWorkspaceNeed L 2 eShort.width).1 + (tableWorkspaceNeed L 2 eShort.width).2 ≤ eShort.capacity)
    h.reserve_large_enough

example : tableReserve L 2 e3 = [13,17] ∧ tableWorkspaceNeed L 2 3 = (1,1) ∧
    tableWorkspaceNeed L 2 0 = (0,0) ∧ tableWorkspaceNeed L 2 1 = (0,0) := by decide +kernel
example : (highReg (leftReg r3) 2).qubits = [7] ∧ (highReg (rightReg r3) 2).qubits = [2,11] ∧
    tableAngle r3 2 = 1/4 ∧ retainedTurns 1 2 2 2 1 3 = 3/8 := by decide +kernel
example : let ws := tableWorkspace hs3.explicitWorkspace (by decide +kernel)
    (ws.xExt.grow 1).active.qubits = [7,13] ∧ (ws.zExt.grow 1).active.qubits = [2,11,17] := by decide +kernel
example : let ws := tableWorkspace hs3.explicitWorkspace (by decide +kernel)
    (LowGate.naiveSignedPhaseGates (tableAngle r3 2) (ws.xExt.grow 1) (ws.zExt.grow 1)).length = 6 := by
  decide +kernel
example : g3.usedQubits = ([7,2,11,13,17] : List ℕ).toFinset ∧
    LowGate.resources P.resourceModel g3 = { cnot := 12, rz := 18 } ∧
    phaseOccurrences g3 = 18 ∧ distinctPhaseAngles g3 = 8 := by decide +kernel

example : ([(1/8:Angle),-1/8,1/4,-1/4,1/2,-1/2,1,-1].map (phaseHistogram g3).count) =
    [2,1,3,3,2,4,2,1] := by decide +kernel

example : (highReg (leftReg r5) 2).qubits = [7,2] ∧ (highReg (rightReg r5) 2).qubits = [5,9] ∧
    tableAngle r5 2 = 1/8 ∧ retainedTurns 2 3 2 2 3 4 = 3/8 ∧
    retainedTurns 2 3 2 2 3 5 = 3/8 ∧ 11 ∉ g5.usedQubits := by decide +kernel

example {ψ : Model.State} (h : ψ ∈ cleanReserveCode Model.qs (tableReserve L 2 e5)) :
    evalLowCLM g5 ψ = evalLowCLM (phaseProgram (leadingPairs r5 2)) ψ :=
  tableMiddle_agrees hP hs5.explicitWorkspace _ h

private def whole3 := tableCT L 2 e3.active (qftXWorkOf (tableWorkspaceNeed L 2) e3)
  (qftZWorkOf (tableWorkspaceNeed L 2) e3)
private def whole5 := tableCT L 2 e5.active (qftXWorkOf (tableWorkspaceNeed L 2) e5)
  (qftZWorkOf (tableWorkspaceNeed L 2) e5)

example : whole3.usedQubits = ([7,2,11,13,17] : List ℕ).toFinset ∧
    LowGate.resources P.resourceModel whole3 = { h := 3, cnot := 20, rz := 30 } ∧
    phaseOccurrences whole3 = 30 ∧ distinctPhaseAngles whole3 = 8 := by decide +kernel
example : ([(1/8:Angle),-1/8,1/4,-1/4,1/2,-1/2,1,-1].map (phaseHistogram whole3).count) =
    [2,1,5,4,4,8,4,2] := by decide +kernel

example : whole5.usedQubits = ([7,2,11,5,9,13,17] : List ℕ).toFinset ∧
    LowGate.resources P.resourceModel whole5 = { h := 5, cnot := 49, rz := 69 } ∧
    phaseOccurrences whole5 = 69 ∧ distinctPhaseAngles whole5 = 10 := by decide +kernel
example : ([(1/16:Angle),-1/16,1/8,-1/8,1/4,-1/4,1/2,-1/2,1,-1].map (phaseHistogram whole5).count) =
    [2,1,6,3,11,10,8,16,8,4] := by decide +kernel

example (ψ : Model.State) (hψ : ψ ∈ cleanReserveCode Model.qs (tableReserve L 2 e5)) :
    evalLowCLM whole5.adj ψ = evalLowCLM (lowerPlan (leadingPlan r5 2)).adj ψ :=
  tableCT_adj_agrees hP hs5.explicitWorkspace ψ hψ
example (ψ : Model.State) (hψ : ψ ∈ cleanReserveCode Model.qs (tableReserve L 2 e5)) :
    evalLowCLM whole5.adj ψ ∈ cleanReserveCode Model.qs (tableReserve L 2 e5) :=
  (tableCTProvider L hP 2 e5 hs5).provider.inverse_preserves_ready ψ hψ

#print axioms read_zero_iff
#print axioms highReg
#print axioms retainedSignedNeed
#print axioms tableWorkspaceNeed
#print axioms TableReserveOK
#print axioms TableWorkspaceOK
#print axioms tableReserve
#print axioms tableAngle
#print axioms highReg_width
#print axioms highReg_read
#print axioms retainedTurns_highReg
#print axioms tableReserve_subset
#print axioms tableReserve_disjoint
#print axioms tableWorkspace
#print axioms tableWorkspace_static
#print axioms tableMiddle
#print axioms eval_tableMiddle_ket
#print axioms tableMiddle_agrees
#print axioms tableMiddle_preserves
#print axioms tableReserve_length
#print axioms tableMiddle_resources
#print axioms tableMiddle_histogram
#print axioms tableMiddle_total_of_stops

#print axioms lowerSignedPhaseProd_owned
#print axioms tableMiddle_used
#print axioms tableMiddle_owned
#print axioms tablePhaseProvider
#print axioms tableEmitter
#print axioms tableCT
#print axioms tableCT_split
#print axioms lowerPlan_frames
#print axioms tableCT_agrees
#print axioms tableCT_adj_agrees
#print axioms tableCT_owned
#print axioms tableCTProvider
#print axioms tableCTProvider_bound
#print axioms tableCTProvider_circuit
#print axioms tableCTProvider_owned
#print axioms tableCTResources
#print axioms tableCTResources_eq
#print axioms tableCTResources_split
#print axioms tableCTHistogram_split
#print axioms tableCTPhaseOccurrences_eq

end ArithmeticAQFT.TablePhaseChecks
