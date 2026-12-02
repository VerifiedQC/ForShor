import Hybrid.LoanSchedule

namespace Hybrid
open Shor ArithmeticAQFT PhaseProduct.Physical

theorem CTResolver.authorized_on_data (R : CTResolver) (e : Authority Nat) (wires : List Nat)
    (hm : ∀ q ∈ wires, e.role q = .data ∧ q ∉ e.controls) :
    MiddleAuthorized e wires R.middle := by
  intro x z θ hd hx hz
  have ha : SiteAccess e ⟨R.tag x z θ,x.qubits,z.qubits,none,θ⟩ := by
    constructor
    · intro q hq
      exact hm q ((List.mem_append.mp hq).elim (fun h => hx h) (fun h => hz h))
    · simp
  simp only [CTResolver.middle,dite_eq_left hd]
  exact QuantumAuthorized.phase ((R.choose x z θ hd).bindAt (R.root x z θ hd) ha)

namespace Step3Choices

def Authorized (p : Step3Choices) (e : Authority Nat) (wires : List Nat) : Prop :=
  MiddleAuthorized e wires p.comparisonCT ∧ MiddleAuthorized e wires p.subtractionCT ∧
    MiddleAuthorized e wires p.subtractionProduct

private theorem gradient_authorized (e : Authority Nat) (wires : List Nat)
    (h : ∀ q ∈ wires, q ∈ e.access) (rate : ℚ) :
    QuantumAuthorized e (gradientWires wires rate) := by
  induction wires generalizing rate with
  | nil => exact .id
  | cons q qs ih =>
    have hp : Permitted e (.phase q (2*rate)) := by
      simp [Permitted,PhaseProduct.Physical.Gate.Valid,PhaseProduct.Physical.Gate.address,
        PhaseProduct.Physical.Gate.writes,h q (by simp)]
    exact .seq (.physical _ hp) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)

theorem circuit_authorized (p : Step3Choices) {e : Authority Nat} {wires : List Nat}
    (hp : p.Authorized e wires) (hm : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls)
    {data : Reg} {helper flag : Nat} (l : Step3.Layout data helper flag) (N : Nat)
    (hdata : data.qubits ⊆ wires) (hh : helper ∈ wires) (hf : flag ∈ wires) :
    QuantumAuthorized e (p.circuit l N) := by
  have hwide : (Step3.wide l).qubits ⊆ wires := by
    intro q hq
    change q ∈ data.qubits ++ [helper] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hdata hq
    · rwa [List.mem_singleton.mp hq]
  have hflag : (qubitReg flag).qubits ⊆ wires := by
    intro q hq
    change q ∈ [flag] at hq
    rwa [List.mem_singleton.mp hq]
  have hdis : Shor.Disjoint (qubitReg flag) data := by
    intro q hq hd
    change q ∈ [flag] at hq
    exact l.flagOutside (List.mem_singleton.mp hq ▸ hd)
  have hF := scaledCT_authorized e wires p.comparisonCT hp.1 hm 1 (Step3.wide l) hwide
  have hG : QuantumAuthorized e (phaseGradient (Step3.wide l) (-(N:Int))) :=
    gradient_authorized e _ (fun q hq => (hm q (hwide hq)).1) _
  have hA : QuantumAuthorized e (constantTranslation p.comparisonCT (Step3.wide l) (-(N:Int))) :=
    .seq hF (.seq hG (.adj hF))
  have hCX : Permitted e (.cx helper flag) := by
    simp [Permitted,PhaseProduct.Physical.Gate.Valid,PhaseProduct.Physical.Gate.address,
      PhaseProduct.Physical.Gate.writes,Set.insert_subset_iff,l.distinct,(hm _ hh).1,(hm _ hf).1,(hm _ hf).2]
  have hX : Permitted e (.x flag) := by
    simp [Permitted,PhaseProduct.Physical.Gate.Valid,PhaseProduct.Physical.Gate.address,
      PhaseProduct.Physical.Gate.writes,(hm _ hf).1,(hm _ hf).2]
  have hcopy : QuantumAuthorized e (.CNOT helper flag) := .physical _ hCX
  have hS := scaledCT_authorized e wires p.subtractionCT hp.2.1 hm 1 data hdata
  have hP := hp.2.2 _ _ (2 * (-(N:ℤ):ℚ) / ASize data) hdis hflag hdata
  exact .seq (.seq (.seq hcopy (.seq hA (.seq hcopy (.adj hA)))) (.physical _ hX))
    (.seq hS (.seq hP (.adj hS)))

end Step3Choices

/-- Before Step 4 starts, the work reserve retains its clean role. In
Step 3 only the actual work-input helper, data-carry and flag are mutable. -/
theorem core_step3_authorization {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (comparisonCT subtractionCT subtractionProduct : CTResolver) :
    let ctx := configContext cfg
    let p : Step3Choices := ⟨comparisonCT.middle,subtractionCT.middle,subtractionProduct.middle⟩
    QuantumAuthorized (PreparedComparator.root (coreLayout ctx) ctx.ctrl)
      (p.circuit (coreStep3Layout cfg profile) ctx.N) := by
  let ctx := configContext cfg
  let l := coreLayout ctx
  let e := PreparedComparator.root l ctx.ctrl
  let wires := PreparedComparator.operands l
  have adm := (core_preparedComparator ctx iso).admission
  have hw : ∀ q ∈ wires, e.role q = .data ∧ q ∉ e.controls := by
    intro q hq
    have hr : e.role q = .data := (adm.dataRole q).mpr hq
    have hn : q ≠ ctx.ctrl := by
      rintro rfl
      exact (core_preparedComparator ctx iso).ctrl_outside hq
    refine ⟨hr,?_⟩
    change ¬(q = ctx.ctrl ∨ e.role q = .control ∨ e.origin q = .rootControl)
    rw [hr]
    have hq' : q ∈ PreparedComparator.operands l := hq
    have ho : e.origin q ≠ .rootControl := by
      change (if q = ctx.ctrl then .rootControl else if q = l.helper then .callerClean
        else if q ∈ PreparedComparator.operands l then .rootData else .protected) ≠ Origin.rootControl
      rw [ite_eq_right hn,ite_eq_left hq']
      split <;> decide
    exact fun h => h.elim hn (fun hh => hh.elim (by decide) ho)
  have hdata : (ctx.data.grow 1).active.qubits ⊆ wires := by
    intro q hq
    rw [dataCarry_qubits] at hq
    change q ∈ ctx.flag :: dataTop ctx :: ((coreLayout ctx).work.qubits ++ ctx.data.active.qubits)
    rcases List.mem_append.mp hq with hd | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hd))
    · rw [List.mem_singleton.mp ht]
      simp
  have hhelper : step3Helper ctx ∈ wires := by
    change step3Helper ctx ∈ ctx.flag :: dataTop ctx :: ((coreLayout ctx).work.qubits ++ ctx.data.active.qubits)
    rw [coreLayout_work]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (step3Helper_mem cfg profile)))
  have hflag : ctx.flag ∈ wires := by
    change ctx.flag ∈ ctx.flag :: _
    simp
  have hm : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls :=
    fun q hq => ⟨by simp [Authority.access,(hw q hq).1],(hw q hq).2⟩
  exact Step3Choices.circuit_authorized _
    ⟨comparisonCT.authorized_on_data e wires hw, subtractionCT.authorized_on_data e wires hw,
      subtractionProduct.authorized_on_data e wires hw⟩
    hm (coreStep3Layout cfg profile) _ hdata hhelper hflag

#print axioms CTResolver.authorized_on_data
#print axioms Step3Choices.circuit_authorized
#print axioms core_step3_authorization
end Hybrid
