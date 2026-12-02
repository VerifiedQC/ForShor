import ApproxQFT.Proofs.DirectPhase
import ApproxQFT.Model.Bridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ArithmeticAQFT

open Shor Shor.LowerGateClass

/-- A uniform diagonal multiplier estimate extends to every finitely supported ambient state. -/
theorem diagonal_error (F G : Model.State →ₗ[ℂ] Model.State)
    (d e : Model.ModelBasis → ℂ)
    (hF : ∀ b, F (Model.ket b) = d b • Model.ket b)
    (hG : ∀ b, G (Model.ket b) = e b • Model.ket b)
    (ε : ℝ) (hn : 0 ≤ ε) (h : ∀ b, ‖d b - e b‖ ≤ ε) (ψ : Model.State) :
    ‖F ψ - G ψ‖ ≤ ε * ‖ψ‖ := by
  classical
  let δ := F ψ - G ψ
  have maps : F - G = Model.liftMap (fun b => (d b - e b) • Model.ket b) := by
    apply Model.lift_ext
    intro b
    simp only [LinearMap.sub_apply, hF, hG, Model.liftMap_ket, sub_smul]
  have coeff (b : Model.ModelBasis) : δ b = (d b - e b) * ψ b := by
    change ((F - G) ψ) b = _
    rw [maps, Model.liftMap_eq_sum, Finset.sum_apply']
    simp only [Finsupp.smul_apply, Model.ket, Finsupp.single_apply, smul_eq_mul]
    by_cases hb : b ∈ ψ.support
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro c _ hc
        simp [hc]
      · simp [hb]
    · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
      exact Finset.sum_eq_zero fun c hc => by simp [show c ≠ b from fun he => hb (he ▸ hc)]
  have sub : δ.support ⊆ ψ.support := by
    intro b hb
    by_contra he
    exact (Finsupp.mem_support_iff.mp hb) (by rw [coeff, Finsupp.notMem_support_iff.mp he, mul_zero])
  have sq : ‖δ‖^2 ≤ (ε * ‖ψ‖)^2 := by
    rw [mul_pow, Model.norm_sq_eq_sum δ, Model.norm_sq_eq_sum ψ, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => Complex.normSq_nonneg _)).trans ?_
    apply Finset.sum_le_sum
    intro b _
    rw [coeff, Complex.normSq_mul, ← Complex.sq_norm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h b) 2) (Complex.normSq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg δ) (mul_nonneg hn (norm_nonneg ψ))).mp sq

/-- Removing a controlled phase costs at most its unsigned angle in radians. -/
theorem deleted_cphase_error (q t : ℕ) (θ : Angle) (hθ : 0 ≤ θ) (ψ : Model.State) :
    ‖evalLowCLM (.CPhase q t θ) ψ - ψ‖ ≤ ((θ : ℝ) * Real.pi) * ‖ψ‖ := by
  let d (b : Model.qs.Basis) := Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I *
    ((basisBitInt q b : ℂ) * (basisBitInt t b : ℂ)))
  apply diagonal_error (evalLowCLM (.CPhase q t θ)).toLinearMap LinearMap.id d (fun _ => 1)
    (LowerGateClass.evalL_CPhase_ket (qs := Model.qs) q t θ) (fun _ => (one_smul ℂ _).symm) _
    (mul_nonneg (by exact_mod_cast hθ) Real.pi_pos.le)
  intro b
  have hpos : 0 ≤ Angle.toReal θ := mul_nonneg (by exact_mod_cast hθ) Real.pi_pos.le
  have chord := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Angle.toReal θ)
  rw [Real.norm_eq_abs, abs_of_nonneg hpos] at chord
  cases hq : b q <;> cases ht : b t <;>
    simp [d, basisBitInt, hq, ht, mul_comm Complex.I, Angle.toReal] at chord ⊢ <;> first | exact hpos | exact chord

end ArithmeticAQFT
