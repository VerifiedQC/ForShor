import ApproxQFT.Integration.CoreValidity

namespace ArithmeticAQFT.Submission
open Shor

theorem core_total_error_1600 {η : ℝ} (cfg : ModMulConfig η) (A : ArithmeticPolicy)
    (hp : A.compiler.Admissible) (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext cfg) s))
    (hw : Policy.GateWorkspaceOK A.compiler (configContext cfg).coreGate) {ψ}
    (h : ψ ∈ coreInputCode (configContext cfg)) :
    ‖Model.evalLG (buildCore A (configContext cfg) hw) ψ - Model.evalG cfg.idealGate ψ‖ ≤
        ((coreQFTBudget A (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖ := by
  obtain ⟨K, _, hK, he⟩ := core_total_error
  have hη := cfg.env.precision.1
  have hstep : stepErr K η ≤ stepErr 1600 η := by
    unfold stepErr
    apply Real.sqrt_le_sqrt
    gcongr
  exact (he η cfg A hp iso fits hw h).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hstep) (norm_nonneg _))

theorem stepErr1600_le_iff {η δ : ℚ} (hδ : 0 ≤ δ) :
    stepErr 1600 (η : ℝ) ≤ (δ : ℝ) ↔ 3200 * η ≤ δ^2 := by
  rw [stepErr, Real.sqrt_le_left (by exact_mod_cast hδ : 0 ≤ (δ : ℝ))]
  have e : 2 * (1600 * (η : ℝ)) = 3200 * (η : ℝ) := by ring
  rw [e]
  exact_mod_cast Iff.rfl

end ArithmeticAQFT.Submission
