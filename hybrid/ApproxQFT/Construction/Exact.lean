import ApproxQFT.Proofs.Workspace
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness
import ForShor.ShorVerification.Implementation.Lowerer.QFT

namespace ArithmeticAQFT

open Shor

noncomputable section

/-- The pinned lowering at zero error on exactly its selected clean workspace pools. -/
def exactProvider (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg)
    (hs : L.QFTReserveOK r) :
    DeclaredQFT Model.qs r (cleanReserveCode Model.qs (exactReserve L r)) := by
  let S := cleanReserveCode Model.qs (exactReserve L r)
  let U := L.lowerQFT r hs
  have ready (ψ : Model.State) (hψ : ψ ∈ S) : L.QFTWorkspaceStateOK Model.qs r ψ :=
    ⟨hs, (workspaceClean_iff _ _ _).mpr hψ⟩
  have forward (ψ : Model.State) (hψ : ψ ∈ S) :
      evalLowCLM U ψ = evalHighCLM (.QFT r) ψ :=
    PhaseProductLowerer.evalL_lowerQFT Model.qs L hP r ψ (ready ψ hψ)
  have inverseIdeal (ψ : Model.State) (hψ : ψ ∈ S) :
      evalHighCLM (.adj (.QFT r)) ψ ∈ S :=
    inverseQFT_preserves_reserve r _ (exactReserve_disjoint L r hs) hψ
  let cert := certifiedOnCode r U S 0 le_rfl
    (fun ψ hψ => by simp [forward ψ hψ])
    inverseIdeal
    (fun ψ hψ => (workspaceClean_iff _ _ _).mp
      (PhaseProductLowerer.qftPlan_ready_and_clean Model.qs L hP r ψ (ready ψ hψ)).2)
    (fun ψ hψ => by
      let x := evalHighCLM (.adj (.QFT r)) ψ
      have hx : x ∈ S := inverseIdeal ψ hψ
      have he : evalLowCLM U x = ψ := (forward x hx).trans (evalHigh_adj_right _ ψ)
      rw [← he, evalLow_adj_left]
      exact hx)
  exact cert.forReserve (exactReserve L r) rfl (RegEncoding.zero (Basis := Model.qs.Basis))
    (fun q _ => RegEncoding.bit_zero q)

@[simp] theorem exactProvider_circuit (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (r : ExtReg) (hs : L.QFTReserveOK r) :
    (exactProvider L hP r hs).provider.circuit = L.lowerQFT r hs := rfl

@[simp] theorem exactProvider_bound (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (r : ExtReg) (hs : L.QFTReserveOK r) : (exactProvider L hP r hs).provider.bound = 0 := rfl

end
end ArithmeticAQFT
