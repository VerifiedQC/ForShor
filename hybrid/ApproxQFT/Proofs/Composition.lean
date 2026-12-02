import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ArithmeticAQFT

variable {𝕜 E : Type*} [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]

/-- Apply the first n transformations, in execution order. -/
def prefixState (steps : ℕ → E →ₗᵢ[𝕜] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | n+1 => steps n (prefixState steps ψ n)

theorem prefixState_norm (steps : ℕ → E →ₗᵢ[𝕜] E) (ψ : E) (n : ℕ) :
    ‖prefixState steps ψ n‖ = ‖ψ‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [prefixState, LinearIsometry.norm_map] using ih

/-- Local errors are needed only on ready ideal-prefix states. Approximate gates
transport the existing discrepancy isometrically throughout the ambient space. -/
theorem hybrid_bound (actual ideal : ℕ → E →ₗᵢ[𝕜] E) (ready : ℕ → Submodule 𝕜 E)
    (ε : ℕ → ℝ) (ψ : E) (n : ℕ)
    (hready : ∀ i < n, prefixState ideal ψ i ∈ ready i)
    (hlocal : ∀ i < n, ∀ x ∈ ready i, ‖actual i x - ideal i x‖ ≤ ε i * ‖x‖) :
    ‖prefixState actual ψ n - prefixState ideal ψ n‖ ≤ (∑ i ∈ Finset.range n, ε i) * ‖ψ‖ := by
  induction n with
  | zero => simp [prefixState]
  | succ n ih =>
    have prior := ih (fun i hi => hready i (Nat.lt_succ_of_lt hi))
      (fun i hi => hlocal i (Nat.lt_succ_of_lt hi))
    have last := hlocal n (Nat.lt_succ_self n) _ (hready n (Nat.lt_succ_self n))
    rw [prefixState_norm] at last
    rw [Finset.sum_range_succ, add_mul]
    change ‖actual n (prefixState actual ψ n) - ideal n (prefixState ideal ψ n)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (actual n (prefixState ideal ψ n)) _).trans
      (add_le_add ?_ last)
    simpa only [← map_sub, LinearIsometry.norm_map] using prior

/-- Evaluate forward error on the ideal inverse image, then transport back using
the implemented isometry. Inverse invariance of the ideal code is explicit. -/
theorem inverse_error_on (U F : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) (ε : ℝ)
    (hF : ∀ y ∈ S, F.symm y ∈ S)
    (hf : ∀ x ∈ S, ‖U x - F x‖ ≤ ε * ‖x‖) (y : E) (hy : y ∈ S) :
    ‖U.symm y - F.symm y‖ ≤ ε * ‖y‖ := by
  have h := hf _ (hF y hy)
  rw [F.apply_symm_apply, F.symm.norm_map, norm_sub_rev] at h
  rwa [← U.norm_map (U.symm y - F.symm y), map_sub, U.apply_symm_apply]

end ArithmeticAQFT
