import ApproxQFT.Submission.FixtureLayout

namespace ArithmeticAQFT.ValidCoreChecks
open Shor

set_option maxRecDepth 8192 in
theorem initialized_bound :
    ‖Model.evalLG (buildCore mixed ctx capacity) (Model.ket (initializedBasis ctx 1 false)) -
      Model.evalG cfg.approxGate (Model.ket (initializedBasis ctx 1 false))‖ ≤
    (coreQFTBudget mixed ctx : ℝ) * ‖Model.ket (initializedBasis ctx 1 false)‖ :=
  core_qft_error cfg mixed hP iso fits capacity (initialized_mem cfg iso (by decide) false)

theorem initialized_unit : ‖Model.ket (initializedBasis ctx 1 false)‖ = 1 :=
  ket_norm_one Model.qs _

example : Model.ket (initializedBasis ctx 0 false) ∈ coreInputCode ctx :=
  initialized_mem cfg iso (by decide) false

example (z w : ℂ) : z • Model.ket (initializedBasis ctx 1 false) +
    w • Model.ket (initializedBasis ctx 2 true) ∈ coreInputCode ctx :=
  correlated_input cfg iso (by decide) (by decide) z w

example : Model.evalG (.H ctx.ctrl) (Model.ket (initializedBasis ctx 1 false)) ∈ coreInputCode ctx :=
  control_H_mem iso (initialized_mem cfg iso (by decide) false)

example (o : ℕ) (θ : Angle) {ψ} (h : ψ ∈ coreInputCode ctx) :
    Model.evalG (.X ctx.ctrl) (Model.measFilter (qubitReg ctx.ctrl) o
      (Model.evalG (.H ctx.ctrl) (Model.evalLG (.Phase ctx.ctrl θ)
        (Model.evalG cfg.idealGate (Model.evalG (.H ctx.ctrl) ψ))))) ∈ coreInputCode ctx :=
  control_X_mem iso (control_project_mem o (control_H_mem iso (control_phase_mem θ
    (ideal_mul_mem cfg (control_H_mem iso h)))))

example : [⟨2, by decide, 0, false⟩, ⟨1, by decide, 1/2, true⟩].foldl
    (fun v (r : RecycledCoreRound cfg.env.N) => idealCoreBranch cfg r v)
    (Model.ket (initializedBasis ctx 1 false)) ∈ coreInputCode ctx :=
  idealCorePrefix_mem cfg iso _ (initialized_mem cfg iso (by decide) false)

#guard coreAllocated ctx == 28
#guard corePeak mixed ctx capacity == 29
#guard coreResources mixed ctx capacity == { h := 74, x := 403, cnot := 2700, toffoli := 729, rz := 2111, cleanAnc := 1 }
#guard (coreHistogram mixed ctx capacity).toFinset.card == 82
#eval coreResources mixed ctx capacity
#eval (coreHistogram mixed ctx capacity).toFinset.card
#guard coreQFTBudget mixed ctx == 517/896
#eval coreQFTBudget mixed ctx

#print axioms coreReserve_le_provider
#print axioms corePlan_providerReady
#print axioms coreGate_reserve_frame
#print axioms coreInput_valid
#print axioms coreInput_reserve
#print axioms coreInput_compilerClean
#print axioms coreInput_compilerReady
#print axioms initialized_mem
#print axioms correlated_input
#print axioms ideal_mul_mem
#print axioms control_H_mem
#print axioms control_X_mem
#print axioms control_phase_mem
#print axioms control_project_mem
#print axioms roundConfig_code
#print axioms idealCoreBranch_mem
#print axioms idealCorePrefix_mem
#print axioms core_qft_error
#print axioms arithmetic_error_homogeneous
#print axioms core_total_error
#print axioms initialized_bound
#print axioms initialized_unit

end ArithmeticAQFT.ValidCoreChecks
