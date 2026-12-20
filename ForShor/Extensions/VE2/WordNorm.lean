import ForShor.Extensions.VE2.WordSynthesis
import ForShor.ShorVerification.Model.QuantumLib.Denote

open Shor Shor.Model Shor.Model.QuantumLib Shor.VE2.GradQFT

namespace Shor.VE2.Native.Words

section
open scoped Classical

/-- A written ket selects one row, provided the spectator bits agree. -/
private theorem wordNorm_row (r : Reg) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (b d : ModelBasis) (x : Fin (ASize r)) :
    inner ℂ (ket (mWriteNat r x.val b)) (blockVec r M d) =
      if ∀ p, p ∉ r.qubits → b p = d p then M x (blockIdx r d) else 0 := by
  rw [blockVec_eq, inner_sum]
  by_cases hoff : ∀ p, p ∉ r.qubits → b p = d p
  · rw [if_pos hoff, Finset.sum_eq_single x]
    · have heq : mWriteNat r x.val b = mWriteNat r x.val d :=
        (mWriteNat_eq_iff x.isLt x.isLt).mpr ⟨rfl, hoff⟩
      rw [inner_smul_right, heq, inner_eq_innerS, innerS_ket_self, mul_one]
    · intro y _ hy
      have hne : mWriteNat r x.val b ≠ mWriteNat r y.val d := by
        intro h
        exact hy (Fin.ext ((mWriteNat_eq_iff x.isLt y.isLt).mp h).1.symm)
      rw [inner_smul_right, inner_eq_innerS, innerS_ket_of_ne hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ x) h
  · rw [if_neg hoff]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : mWriteNat r x.val b ≠ mWriteNat r y.val d :=
      fun h => hoff ((mWriteNat_eq_iff x.isLt y.isLt).mp h).2
    rw [inner_smul_right, inner_eq_innerS, innerS_ket_of_ne hne, mul_zero]

private theorem wordNorm_gram_ket (r : Reg) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (b d : ModelBasis) :
    inner ℂ (blockVec r M b) (blockVec r M d) =
      inner ℂ (ket b) (blockVec r (star M * M) d) := by
  have hrow := wordNorm_row r (star M * M) b d (blockIdx r b)
  rw [mWriteNat_blockIdx] at hrow
  rw [hrow]
  by_cases hoff : ∀ p, p ∉ r.qubits → b p = d p
  · rw [if_pos hoff, star_mul_apply, blockVec_eq r M b, sum_inner]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_smul_left, wordNorm_row r M b d y, if_pos hoff]
  · rw [if_neg hoff, inner_eq_innerS, innerS_blockVec_of_disagree r M b d hoff]

end

/-- No unitarity hypothesis: the difference of the two matrices need not be unitary. -/
theorem wordLift_gram (q : ℕ) (M : CSquare 2) (ψ φ : Model.State) :
    inner ℂ (liftMap (blockVec (qubitReg q) M) ψ)
        (liftMap (blockVec (qubitReg q) M) φ) =
      inner ℂ ψ (liftMap (blockVec (qubitReg q) (star M * M)) φ) := by
  let L := liftMap (blockVec (qubitReg q) M)
  let G := liftMap (blockVec (qubitReg q) (star M * M))
  have hket (b : ModelBasis) : inner ℂ (L (ket b)) (L φ) = inner ℂ (ket b) (G φ) := by
    refine Model.qs.state_induction (fun v : Model.State =>
      inner ℂ (L (ket b)) (L v) = inner ℂ (ket b) (G v)) ?_ ?_ ?_ ?_ φ
    · simp only [map_zero, inner_zero_right]
    · intro v w hv hw
      rw [map_add, map_add, inner_add_right, inner_add_right, hv, hw]
    · intro a v hv
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right, hv]
    · intro d
      change inner ℂ (L (ket b)) (L (ket d)) = inner ℂ (ket b) (G (ket d))
      simp only [L, G, liftMap_ket]
      exact wordNorm_gram_ket (qubitReg q) M b d
  refine Model.qs.state_induction (fun v : Model.State =>
    inner ℂ (L v) (L φ) = inner ℂ v (G φ)) ?_ ?_ ?_ ?_ ψ
  · simp only [map_zero, inner_zero_left]
  · intro v w hv hw
    rw [map_add, inner_add_left, inner_add_left, hv, hw]
  · intro a v hv
    rw [map_smul, inner_smul_left, inner_smul_left, hv]
  · exact hket

theorem wordLift_complement (M : CSquare 2) :
    ∃ N : CSquare 2, star M * M + star N * N =
      (↑(∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2 : ℝ) : ℂ) • (1 : CSquare 2) := by
  let N : CSquare 2 := !![star (M 0 1), -star (M 0 0); star (M 1 1), -star (M 1 0)]
  refine ⟨N, ?_⟩
  have hsq (z : ℂ) : (↑(‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.ofReal_pow, mul_comm]
    exact (Complex.mul_conj' z).symm
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Complex.ofReal_add, hsq]
  fin_cases i <;> fin_cases j <;> simp [N, Matrix.one_apply] <;> ring

/-- Transport a sum of two matrices equal to a scalar identity to the full state space. -/
private theorem wordNorm_scalar (r : Reg) (A B : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (c : ℂ) (h : A + B = c • 1) :
    liftMap (blockVec r A) + liftMap (blockVec r B) =
      c • (LinearMap.id : Model.State →ₗ[ℂ] Model.State) := by
  apply lift_ext
  intro b
  rw [LinearMap.add_apply, liftMap_ket, liftMap_ket, LinearMap.smul_apply, LinearMap.id_apply]
  calc
    blockVec r A b + blockVec r B b = blockVec r (A + B) b := by
      simp only [blockVec_eq, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    _ = c • ket b := by
      rw [h, blockVec_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
      rw [sum_one_smul_ket, mWriteNat_blockIdx]

theorem wordLift_frobenius (q : ℕ) (M : CSquare 2) (ψ : Model.State) :
    ‖liftMap (blockVec (qubitReg q) M) ψ‖ ≤
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2) * ‖ψ‖ := by
  let F : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2
  have hF : 0 ≤ F :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨N, hN⟩ := wordLift_complement M
  have hsum := LinearMap.congr_fun
    (wordNorm_scalar (qubitReg q) (star M * M) (star N * N) (F : ℂ) hN) ψ
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hsum
  have hinner := congrArg₂ (fun x y : ℂ => x + y)
    (wordLift_gram q M ψ ψ) (wordLift_gram q N ψ ψ)
  rw [← inner_add_right, hsum, inner_smul_right] at hinner
  simp only [inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖liftMap (blockVec (qubitReg q) M) ψ‖ ^ 2 +
      ‖liftMap (blockVec (qubitReg q) N) ψ‖ ^ 2 = F * ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    exact hinner
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg ψ))).mp
  rw [mul_pow, Real.sq_sqrt hF, ← hsq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Shor.VE2.Native.Words
