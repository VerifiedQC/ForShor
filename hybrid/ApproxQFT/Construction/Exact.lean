import ApproxQFT.Proofs.Workspace
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness

namespace ArithmeticAQFT

open Shor

noncomputable section

/-- The pinned lowering at zero error on exactly its selected clean workspace pools. -/
def exactProvider (P : ShorLoweringPolicy) (hP : P.Admissible) (r : ExtReg)
    (hs : Policy.QFTReserveOK P r) :
    DeclaredQFT Model.qs r (cleanReserveCode Model.qs (exactReserve P r)) := by
  let S := cleanReserveCode Model.qs (exactReserve P r)
  let U := Policy.lowerQFT P r hs
  have ready (ψ : Model.State) (hψ : ψ ∈ S) : Policy.QFTWorkspaceStateOK Model.qs P r ψ :=
    ⟨hs, (workspaceClean_iff _ _ _).mpr hψ⟩
  have forward (ψ : Model.State) (hψ : ψ ∈ S) :
      evalLowCLM U ψ = evalHighCLM (.QFT r) ψ :=
    Policy.evalL_lowerQFT Model.qs P hP r ψ (ready ψ hψ)
  have inverseIdeal (ψ : Model.State) (hψ : ψ ∈ S) :
      evalHighCLM (.adj (.QFT r)) ψ ∈ S :=
    inverseQFT_preserves_reserve r _ (exactReserve_disjoint P r hs) hψ
  let cert := certifiedOnCode r U S 0 le_rfl
    (fun ψ hψ => by simp [forward ψ hψ])
    inverseIdeal
    (fun ψ hψ => (workspaceClean_iff _ _ _).mp
      (Policy.qftPlan_ready_and_clean Model.qs P hP r ψ (ready ψ hψ)).2)
    (fun ψ hψ => by
      let x := evalHighCLM (.adj (.QFT r)) ψ
      have hx : x ∈ S := inverseIdeal ψ hψ
      have he : evalLowCLM U x = ψ := (forward x hx).trans (evalHigh_adj_right _ ψ)
      rw [← he, evalLow_adj_left]
      exact hx)
  exact cert.forReserve (exactReserve P r) rfl (RegEncoding.zero (Basis := Model.qs.Basis))
    (fun q _ => RegEncoding.bit_zero q)

@[simp] theorem exactProvider_circuit (P : ShorLoweringPolicy) (hP : P.Admissible)
    (r : ExtReg) (hs : Policy.QFTReserveOK P r) :
    (exactProvider P hP r hs).provider.circuit = Policy.lowerQFT P r hs := rfl

@[simp] theorem exactProvider_bound (P : ShorLoweringPolicy) (hP : P.Admissible)
    (r : ExtReg) (hs : Policy.QFTReserveOK P r) : (exactProvider P hP r hs).provider.bound = 0 := rfl

end
end ArithmeticAQFT
