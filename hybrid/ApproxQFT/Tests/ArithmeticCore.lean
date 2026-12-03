import ApproxQFT.Integration.ArithmeticLowering

namespace ArithmeticAQFT.ArithmeticChecks
open Shor

private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }
private abbrev L : PhaseProductLowerer := PhaseProductLowerer.ofPolicy P

private def reg (qs : List ℕ) (h : qs.Nodup := by decide) : Reg := ⟨qs, h⟩
local instance (e : ExtReg) (n : ℕ) : Decidable (e.CanGrow n) :=
  inferInstanceAs (Decidable (n ≤ e.capacity))

local instance (a b : ExtReg) : Decidable (a.OwnedDisjoint b) :=
  decidable_of_iff (∀ q ∈ a.ownedQubits, q ∉ b.ownedQubits) List.disjoint_left.symm

private def data := ExtReg.withReserve (reg [0]) (reg [1,2,3]) (by simp [Shor.Disjoint, reg])
private def work := ExtReg.withReserve (reg [4,5]) (reg [6,7]) (by simp [Shor.Disjoint, reg])
private def scratch := ExtReg.withReserve (reg [8,9,10,11,12,13]) (reg [14,15]) (by simp [Shor.Disjoint, reg])

private def ctx : ArithmeticContext where
  c := 1
  N := 2
  ctrl := 16
  flag := 17
  data := data
  work := work
  scratch := scratch
  hworkspace := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  hstep4 := {
    data_can_grow := by decide +kernel
    mulWorkspace := Gate.PhaseProdWorkspace.ofExtRegs work scratch
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    mul_xReserve_eq := rfl
    mul_zReserve_eq := rfl
    data_work_disjoint := by decide +kernel
    data_scratch_disjoint := by decide +kernel
    work_scratch_disjoint := by decide +kernel
    flag_not_data := by decide +kernel
    flag_not_work := by decide +kernel
    flag_not_scratch := by decide +kernel
    scratch_width := by decide +kernel }

private def mixed : ArithmeticPolicy := ⟨L, fun
  | .work => .classic 1
  | .dataCarry => .directCT 1
  | .scratch => .arithmeticCT 1⟩

set_option maxRecDepth 4096 in
private theorem hw : L.GateWorkspaceOK ctx.coreGate := by
  dsimp only [ArithmeticContext.coreGate, CmodMulInPlaceCore, step1, step2, step3, step4, step5,
    cmpLtNW, cmpLtNWDifference, fastConstMulInto, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing,
    H_reg, regQubits, ctx, work, reg, ExtReg.withReserve, List.foldl, PhaseProductLowerer.GateWorkspaceOK]
  all_goals repeat' first | decide +kernel | constructor

private theorem fits (s : Site) :
    (mixed.choice (siteRole s)).Fits L (siteRegister ctx s) := by
  cases s <;> constructor <;>
    first | exact Nat.succ_le_succ (Nat.zero_le _) | exact True.intro | exact ⟨by decide +kernel⟩

/-- Read the eight root radix permutations from the actual emitted program in execution
order. Nested radix nodes use proper subregisters and are ignored by this fixture. -/
private def rootRadices : LowGate → Bool → List (Role × Direction)
  | .seq a b, false => rootRadices a false ++ rootRadices b false
  | .seq a b, true => rootRadices b true ++ rootRadices a true
  | .adj a, inv => rootRadices a (!inv)
  | .RadixReverse r _, inv =>
    let d := if inv then Direction.inverse else .forward
    if r.qubits == work.active.qubits then [(.work,d)]
    else if r.qubits == (data.grow 1).active.qubits then [(.dataCarry,d)]
    else if r.qubits == scratch.active.qubits then [(.scratch,d)]
    else []
  | _, _ => []

private def actual := buildCore mixed ctx hw

#eval coreResources mixed ctx hw
example : rootRadices actual false = coreSites.map (fun s => (siteRole s, siteDirection s)) := by
  decide +kernel
#guard coreResources mixed ctx hw == { h := 36, x := 189, cnot := 891, toffoli := 331, rz := 474, cleanAnc := 1 }
#guard (coreHistogram mixed ctx hw).toFinset.card == 19

/-- Mutation controls act on the emitted low syntax. -/
private def omitStep2Inverse : LowGate → LowGate
  | .seq a (.seq (.seq f (.seq m (.adj u))) tail) => .seq a (.seq (.seq f (.seq m u)) tail)
  | g => g

private def omitStep5Adjoint : LowGate → LowGate
  | .seq a (.seq b (.seq c (.seq d (.adj e)))) => .seq a (.seq b (.seq c (.seq d e)))
  | g => g

example : rootRadices (omitStep2Inverse actual) false ≠ rootRadices actual false := by decide +kernel
example : rootRadices (omitStep5Adjoint actual) false ≠ rootRadices actual false := by decide +kernel

example (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (hw : L.GateWorkspaceOK ctx.coreGate) :
    buildCore (.baseline L) ctx hw = L.lowerGate ctx.coreGate hw :=
  buildCore_baseline L ctx hw

#print axioms FourierChoice.declared_circuit
#print axioms FourierChoice.declared_bound
#print axioms siteRegister_eq_of_role
#print axioms ArithmeticPlan.budget_eq_calls
#print axioms ArithmeticPlan.lower_baseline
#print axioms ArithmeticPlan.lower_error
#print axioms buildCore_baseline
#print axioms buildCore_baseline_correct
#print axioms corePlan_budget
#print axioms buildCore_substitution_bound
#print axioms coreHistogram_card

end ArithmeticAQFT.ArithmeticChecks
