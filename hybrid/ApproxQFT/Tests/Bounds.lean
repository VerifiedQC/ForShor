import ApproxQFT.Model.Bridge

namespace ArithmeticAQFT.BoundsChecks

open Shor

noncomputable section

/-- A standard-model witness exercises construction, the top-code admission,
and the derived adjoint bound. A uniform budget of two suffices for any pair of isometries. -/
private def directWitness (r : ExtReg) : DeclaredQFT Model.qs r ⊤ :=
  (certifiedOnCode r .id ⊤ 2 (by decide) (by
    intro ψ _
    calc
      _ ≤ ‖evalLowCLM .id ψ‖ + ‖evalHighCLM (.QFT r) ψ‖ := norm_sub_le _ _
      _ = (↑(2 : ℚ) : ℝ) * ‖ψ‖ := by rw [evalLow_norm, evalHigh_norm]; norm_num; ring)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    (fun _ _ => Submodule.mem_top)).forDirect rfl (fun _ => false)

example (r : ExtReg) (ψ : Model.State) :
    ‖evalLowCLM LowGate.id.adj ψ - evalHighCLM (.adj (.QFT r)) ψ‖ ≤ 2 * ‖ψ‖ := by
  simpa [directWitness, CertifiedQFT.forDirect, certifiedOnCode] using
    (directWitness r).provider.inverse_error ψ Submodule.mem_top

example (reserve : List ℕ) (r : ExtReg) (P : CertifiedQFT Model.qs r)
    (hp : P.ready = cleanReserveCode Model.qs reserve) :
    (P.forReserve reserve hp (fun _ => false) (fun _ _ => rfl)).provider = P := rfl

-- At the second gate the actual input is off the horizontal axis. The reflection
-- has zero error on that axis, and provably changes the actual intermediate state.
private abbrev Plane := ℝ × ℝ

private def axis : Submodule ℝ Plane := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)

private def reflect : Plane →ₗᵢ[ℝ] Plane where
  toLinearMap := (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)).toLinearMap
  norm_map' := by
    rintro ⟨a, b⟩
    change max ‖a‖ ‖-b‖ = max ‖a‖ ‖b‖
    rw [norm_neg]

private def actual : ℕ → Plane →ₗᵢ[ℝ] Plane
  | 0 => (LinearIsometryEquiv.prodComm ℝ ℝ ℝ).toLinearIsometry
  | _+1 => reflect

private def ideal (_ : ℕ) : Plane →ₗᵢ[ℝ] Plane := LinearIsometry.id
private def allowance : ℕ → ℝ | 0 => 2 | _+1 => 0

private theorem local_bound (i : ℕ) (x : Plane) (hx : x ∈ axis) :
    ‖actual i x - ideal i x‖ ≤ allowance i * ‖x‖ := by
  cases i with
  | zero =>
    exact (norm_sub_le _ _).trans_eq (by rw [(actual 0).norm_map, (ideal 0).norm_map]; simp [allowance, two_mul])
  | succ i =>
    change x.2 = 0 at hx
    have h : actual (i+1) x = ideal (i+1) x := Prod.ext rfl (show -x.2 = x.2 by simp [hx])
    simp [h, allowance]

example :
    prefixState actual (1, 0) 1 ∉ axis ∧
    actual 1 (prefixState actual (1, 0) 1) ≠ ideal 1 (prefixState actual (1, 0) 1) ∧
    ‖prefixState actual (1, 0) 2 - prefixState ideal (1, 0) 2‖ ≤ 2 := by
  refine ⟨(by change ¬ (1 : ℝ) = 0; norm_num), ?_, ?_⟩
  · intro h
    have h' := congrArg Prod.snd h
    change -(1 : ℝ) = 1 at h'
    norm_num at h'
  · have h := hybrid_bound actual ideal (fun _ => axis) allowance (1, 0) 2 (by
      intro i hi
      interval_cases i <;> rfl) (fun i _ => local_bound i)
    simpa [Finset.sum_range_succ, allowance, Prod.norm_def] using h

#print axioms CertifiedQFT
#print axioms cleanReserveCode
#print axioms DeclaredQFT
#print axioms CertifiedQFT.forDirect
#print axioms CertifiedQFT.forReserve
#print axioms evalLowCLM
#print axioms evalHighCLM
#print axioms evalLowCLM_apply
#print axioms evalHighCLM_apply
#print axioms evalLow_norm
#print axioms evalHigh_norm
#print axioms evalLow_opNorm_le
#print axioms evalHigh_opNorm_le
#print axioms evalLow_adj_left
#print axioms evalLow_adj_right
#print axioms evalHigh_adj_left
#print axioms evalHigh_adj_right
#print axioms prefixState
#print axioms prefixState_norm
#print axioms hybrid_bound
#print axioms inverse_error_on
#print axioms certifiedOnCode
#print axioms directWitness

end
end ArithmeticAQFT.BoundsChecks
