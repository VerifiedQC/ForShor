import ForShor.Lowering.Construct.SynthesisStatements
import ForShor.ShorVerification.Implementation.Readout.Proofs.Deferred

/-!
# Proofs of the operator-norm and basis-ket synthesis error transfers

Proves `word_ket_err : wordKetErrStmt` and `word_err : wordErrStmt` over any
`QSemantics` without extra axioms.
-/

namespace ForShor.Lowering.Construct.Synthesis

open Shor Shor.VE2 ForShor.Lowering.Tree

set_option linter.unusedSimpArgs false

section Proofs

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem norm_omegaC : ‖omegaC‖ = 1 := by
  unfold omegaC
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

theorem norm_omegaC_pow (n : ℕ) : ‖omegaC ^ n‖ = 1 := by
  rw [norm_pow, norm_omegaC, one_pow]

theorem wr_zero_ne_wr_one (q : ℕ) (b : qs.Basis) : wr q 0 b ≠ wr q 1 b := by
  intro h
  have h0 : RegEncoding.bit q (wr q 0 b) = false := bit_wr_zero q b
  have h1 : RegEncoding.bit q (wr q 1 b) = true := bit_wr_one q b
  rw [h] at h0
  exact Bool.false_ne_true (h0.symm.trans h1)

theorem norm_ketComb_sq (q : ℕ) (b : qs.Basis) (α β : ℂ) :
    ‖ketComb (qs := qs) q b α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  unfold ketComb
  have hne := wr_zero_ne_wr_one (qs := qs) q b
  have horth : inner ℂ (qs.ket (wr q 0 b)) (qs.ket (wr q 1 b)) = 0 :=
    qs.ket_inner_eq_zero_of_ne hne
  have hsmul_orth : inner ℂ (α • qs.ket (wr q 0 b)) (β • qs.ket (wr q 1 b)) = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (α • qs.ket (wr q 0 b)) (β • qs.ket (wr q 1 b)) hsmul_orth
  have hn0 : ‖qs.ket (wr q 0 b)‖ = 1 := ket_norm_one qs (wr q 0 b)
  have hn1 : ‖qs.ket (wr q 1 b)‖ = 1 := ket_norm_one qs (wr q 1 b)
  rw [norm_smul, norm_smul, hn0, hn1, mul_one, mul_one] at hpyth
  linarith

private theorem sq_le_sq_imp {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

/-- **C2 (`word_ket_err`).** Basis-ket bound up to one shared unit global phase `z`. -/
theorem word_ket_err : wordKetErrStmt := by
  intro qs _ _ q a ε w hε ⟨φ, hφ, hfrob⟩
  let u : ℂ := φ * omegaC ^ wCount w
  have hu_norm : ‖u‖ = 1 := by
    show ‖φ * omegaC ^ wCount w‖ = 1
    rw [norm_mul, hφ, norm_omegaC_pow, mul_one]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  refine ⟨u⁻¹, by rw [norm_inv, hu_norm, inv_one], ?_⟩
  intro b
  set v : qs.State :=
    LowerGateClass.evalL (lowerWord q w) (qs.ket b)
      - u⁻¹ • LowerGateClass.evalL (LowGate.Phase q a) (qs.ket b)
  have hnorm_eq : ‖v‖ = ‖u • v‖ := by
    rw [norm_smul, hu_norm, one_mul]
  have huv : u • v =
      φ • ((omegaC ^ wCount w) • LowerGateClass.evalL (lowerWord q w) (qs.ket b))
        - LowerGateClass.evalL (LowGate.Phase q a) (qs.ket b) := by
    dsimp [v]
    rw [smul_sub, smul_smul u u⁻¹, mul_inv_cancel₀ hu_ne, one_smul]
    dsimp [u]
    rw [smul_smul]
  rw [hnorm_eq, huv, evalL_lowerWord_ket q w b, LowerGateClass.evalL_Phase_ket q a b]
  have hε_real : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
  cases hb : RegEncoding.bit q b
  · have hb0 : wr q 0 b = b := by
      have hh := wr_bit_self (qs := qs) q b
      rwa [hb, ite_eq_right Bool.false_ne_true] at hh
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcomb :
        φ • ketComb q b (act (wordMat w) 1 0).1 (act (wordMat w) 1 0).2 - qs.ket b
          = ketComb q b (φ * (wordMat w).ea - 1) (φ * (wordMat w).ec) := by
      rw [← hb0]
      simp only [ketComb, act, mul_one, mul_zero, add_zero, zero_add, wr_wr_zero, wr_wr_one]
      module
    rw [hcomb]
    refine sq_le_sq_imp (norm_nonneg _) hε_real ?_
    rw [norm_ketComb_sq]
    unfold frobSqErr at hfrob
    have h1 : 0 ≤ ‖φ * (wordMat w).eb‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖φ * (wordMat w).ed - Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
      sq_nonneg _
    linarith
  · have hb1 : wr q 1 b = b := by
      have hh := wr_bit_self (qs := qs) q b
      rwa [hb, ite_eq_left rfl] at hh
    simp only [↓reduceIte]
    have hcomb :
        φ • ketComb q b (act (wordMat w) 0 1).1 (act (wordMat w) 0 1).2
          - Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) • qs.ket b
          = ketComb q b (φ * (wordMat w).eb)
              (φ * (wordMat w).ed - Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)) := by
      rw [← hb1]
      simp only [ketComb, act, mul_one, mul_zero, add_zero, zero_add, wr_wr_zero, wr_wr_one]
      module
    rw [hcomb]
    refine sq_le_sq_imp (norm_nonneg _) hε_real ?_
    rw [norm_ketComb_sq]
    unfold frobSqErr at hfrob
    have h1 : 0 ≤ ‖φ * (wordMat w).ea - 1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖φ * (wordMat w).ec‖ ^ 2 := sq_nonneg _
    linarith

/-! ### Helper lemmas for `word_err` (`C1`) -/

/-- Flipping qubit `q` on a basis state. -/
def flipBit (q : ℕ) (b : qs.Basis) : qs.Basis :=
  wr q (if RegEncoding.bit q b then 0 else 1) b

theorem flipBit_involutive (q : ℕ) (b : qs.Basis) :
    flipBit q (flipBit q b) = b := by
  unfold flipBit
  cases hb : RegEncoding.bit q b
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, bit_wr_one, wr_wr_zero]
    have hh := wr_bit_self (qs := qs) q b
    rwa [hb, ite_eq_right Bool.false_ne_true] at hh
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, bit_wr_zero, wr_wr_one]
    have hh := wr_bit_self (qs := qs) q b
    rwa [hb, ite_eq_left rfl] at hh

theorem flipBit_injective (q : ℕ) : Function.Injective (flipBit (qs := qs) q) :=
  Function.Involutive.injective (flipBit_involutive q)

theorem evalL_X_ket_eq_flipBit (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (LowGate.X q) (qs.ket b) = qs.ket (flipBit q b) := by
  rw [LowerGateClass.evalL_X_ket, ← wr_def]
  rfl

theorem inner_evalL_X (q : ℕ) (φ χ : qs.State) :
    inner ℂ (LowerGateClass.evalL (qs := qs) (LowGate.X q) φ)
      (LowerGateClass.evalL (qs := qs) (LowGate.X q) χ) = inner ℂ φ χ := by
  refine qs.state_induction
    (fun φ => ∀ χ, inner ℂ (LowerGateClass.evalL (qs := qs) (LowGate.X q) φ)
      (LowerGateClass.evalL (qs := qs) (LowGate.X q) χ) = inner ℂ φ χ)
    ?_ ?_ ?_ ?_ φ χ
  · intro χ
    have h0 : LowerGateClass.evalL (qs := qs) (LowGate.X q) 0 = 0 :=
      map_zero (Shor.Readout.lowL (qs := qs) (LowGate.X q))
    rw [h0, inner_zero_left, inner_zero_left]
  · intro ψ₁ ψ₂ ih₁ ih₂ χ
    rw [LowerGateClass.evalL_add, inner_add_left, inner_add_left, ih₁ χ, ih₂ χ]
  · intro c ψ₁ ih χ
    rw [LowerGateClass.evalL_smul, inner_smul_left, inner_smul_left, ih χ]
  · intro b₁ χ
    refine qs.state_induction
      (fun χ => inner ℂ (LowerGateClass.evalL (qs := qs) (LowGate.X q) (qs.ket b₁))
        (LowerGateClass.evalL (qs := qs) (LowGate.X q) χ) = inner ℂ (qs.ket b₁) χ)
      ?_ ?_ ?_ ?_ χ
    · have h0 : LowerGateClass.evalL (qs := qs) (LowGate.X q) 0 = 0 :=
        map_zero (Shor.Readout.lowL (qs := qs) (LowGate.X q))
      rw [h0, inner_zero_right, inner_zero_right]
    · intro χ₁ χ₂ ih₁ ih₂
      rw [LowerGateClass.evalL_add, inner_add_right, inner_add_right, ih₁, ih₂]
    · intro c χ₁ ih
      rw [LowerGateClass.evalL_smul, inner_smul_right, inner_smul_right, ih]
    · intro b₂
      rw [evalL_X_ket_eq_flipBit, evalL_X_ket_eq_flipBit]
      by_cases h : b₁ = b₂
      · subst h
        rw [qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
      · have hflip : flipBit q b₁ ≠ flipBit q b₂ := fun hf => h (flipBit_injective q hf)
        rw [qs.ket_inner_eq_zero_of_ne hflip, qs.ket_inner_eq_zero_of_ne h]

theorem norm_evalL_X (q : ℕ) (φ : qs.State) :
    ‖LowerGateClass.evalL (qs := qs) (LowGate.X q) φ‖ = ‖φ‖ := by
  have hsq : ‖LowerGateClass.evalL (qs := qs) (LowGate.X q) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_evalL_X]
  have h1 : 0 ≤ ‖LowerGateClass.evalL (qs := qs) (LowGate.X q) φ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖φ‖ := norm_nonneg _
  nlinarith

/-- **C1 (`word_err`).** Operator-norm transfer up to one global phase over any `QSemantics`. -/
theorem word_err : wordErrStmt := by
  intro qs _ _ _ q a ε w hε ⟨φ, hφ, hfrob⟩
  let u : ℂ := φ * omegaC ^ wCount w
  have hu_norm : ‖u‖ = 1 := by
    show ‖φ * omegaC ^ wCount w‖ = 1
    rw [norm_mul, hφ, norm_omegaC_pow, mul_one]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  refine ⟨u⁻¹, by rw [norm_inv, hu_norm, inv_one], ?_⟩
  intro ψ
  let P₀ : qs.State →ₗ[ℂ] qs.State :=
    (MeasureClass.measProj (qs := qs) (qubitReg q) 0).toLinearMap
  let P₁ : qs.State →ₗ[ℂ] qs.State :=
    (MeasureClass.measProj (qs := qs) (qubitReg q) 1).toLinearMap
  let Xq : qs.State →ₗ[ℂ] qs.State := Shor.Readout.lowL (qs := qs) (LowGate.X q)
  let α₀₀ : ℂ := φ * (wordMat w).ea - 1
  let α₀₁ : ℂ := φ * (wordMat w).eb
  let α₁₀ : ℂ := φ * (wordMat w).ec
  let α₁₁ : ℂ := φ * (wordMat w).ed - Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)
  let Lw : qs.State →ₗ[ℂ] qs.State :=
    u • Shor.Readout.lowL (qs := qs) (lowerWord q w)
      - Shor.Readout.lowL (qs := qs) (LowGate.Phase q a)
  let Rw : qs.State →ₗ[ℂ] qs.State :=
    P₀ ∘ₗ (α₀₀ • P₀ + α₀₁ • (Xq ∘ₗ P₁)) + P₁ ∘ₗ (α₁₀ • (Xq ∘ₗ P₀) + α₁₁ • P₁)
  have hLR : Lw ψ = Rw ψ := by
    refine Shor.Readout.linearMap_ext_ket Lw Rw (fun b => ?_) ψ
    simp only [Lw, Rw, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, P₀, P₁, Xq, ContinuousLinearMap.coe_coe, Shor.Readout.lowL_apply]
    have hu_smul :
        u • LowerGateClass.evalL (lowerWord q w) (qs.ket b)
          = φ • ((omegaC ^ wCount w) • LowerGateClass.evalL (lowerWord q w) (qs.ket b)) := by
      dsimp [u]
      rw [← smul_smul]
    rw [hu_smul, evalL_lowerWord_ket q w b, LowerGateClass.evalL_Phase_ket q a b]
    rw [Shor.Readout.measProj_qubitReg_ket, Shor.Readout.measProj_qubitReg_ket]
    have h0_zero : ∀ g : LowGate, LowerGateClass.evalL (qs := qs) g 0 = 0 :=
      fun g => map_zero (Shor.Readout.lowL (qs := qs) g)
    have hP0_zero : MeasureClass.measProj (qs := qs) (qubitReg q) 0 0 = 0 := map_zero _
    have hP1_zero : MeasureClass.measProj (qs := qs) (qubitReg q) 1 0 = 0 := map_zero _
    cases hb : RegEncoding.bit q b
    · have hb0 : wr q 0 b = b := by
        have hh := wr_bit_self (qs := qs) q b
        rwa [hb, ite_eq_right Bool.false_ne_true] at hh
      simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero, h0_zero, smul_zero,
        add_zero, zero_add]
      rw [evalL_X_ket_eq_flipBit]
      have hflip0 : flipBit q b = wr q 1 b := by unfold flipBit; simp [hb]
      rw [hflip0, ← hb0]
      simp only [ketComb, act, mul_one, mul_zero, add_zero, zero_add, wr_wr_zero, wr_wr_one]
      rw [map_smul, map_smul,
          Shor.Readout.measProj_qubitReg_ket, Shor.Readout.measProj_qubitReg_ket]
      simp only [bit_wr_zero, bit_wr_one, Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_zero, add_zero, zero_add]
      dsimp [α₀₀, α₁₀]
      module
    · have hb1 : wr q 1 b = b := by
        have hh := wr_bit_self (qs := qs) q b
        rwa [hb, ite_eq_left rfl] at hh
      simp only [hb, ↓reduceIte, zero_ne_one, one_ne_zero, h0_zero, smul_zero, add_zero, zero_add]
      rw [evalL_X_ket_eq_flipBit]
      have hflip1 : flipBit q b = wr q 0 b := by unfold flipBit; simp [hb]
      rw [hflip1, ← hb1]
      simp only [ketComb, act, mul_one, mul_zero, add_zero, zero_add, wr_wr_zero, wr_wr_one]
      rw [map_smul, map_smul,
          Shor.Readout.measProj_qubitReg_ket, Shor.Readout.measProj_qubitReg_ket]
      simp only [bit_wr_zero, bit_wr_one, Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_zero, add_zero, zero_add]
      dsimp [α₀₁, α₁₁]
      module
  set v : qs.State :=
    LowerGateClass.evalL (lowerWord q w) ψ
      - u⁻¹ • LowerGateClass.evalL (LowGate.Phase q a) ψ
  have hnorm_v : ‖v‖ = ‖Lw ψ‖ := by
    have huv : u • v = Lw ψ := by
      dsimp [v, Lw]
      rw [smul_sub, smul_smul u u⁻¹, mul_inv_cancel₀ hu_ne, one_smul]
    rw [← huv, norm_smul, hu_norm, one_mul]
  rw [hnorm_v, hLR]
  let u₀ : qs.State :=
    α₀₀ • MeasureClass.measProj (qubitReg q) 0 ψ
      + α₀₁ • LowerGateClass.evalL (LowGate.X q) (MeasureClass.measProj (qubitReg q) 1 ψ)
  let u₁ : qs.State :=
    α₁₀ • LowerGateClass.evalL (LowGate.X q) (MeasureClass.measProj (qubitReg q) 0 ψ)
      + α₁₁ • MeasureClass.measProj (qubitReg q) 1 ψ
  have hRw_eq : Rw ψ =
      MeasureClass.measProj (qubitReg q) 0 u₀ + MeasureClass.measProj (qubitReg q) 1 u₁ := rfl
  rw [hRw_eq]
  have horth : inner ℂ (MeasureClass.measProj (qubitReg q) 0 u₀)
      (MeasureClass.measProj (qubitReg q) 1 u₁) = 0 := by
    rw [MeasureClass.measProj_selfAdjoint,
      MeasureClass.measProj_orthogonal (qubitReg q) 0 1 u₁ (by decide), inner_zero_right]
  have hpyth_out := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hP0_le : ‖MeasureClass.measProj (qubitReg q) 0 u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    have hp := sf_proj_pyth (qs := qs) q u₀
    have hnn : 0 ≤ ‖MeasureClass.measProj (qubitReg q) 1 u₀‖ ^ 2 := sq_nonneg _
    linarith
  have hP1_le : ‖MeasureClass.measProj (qubitReg q) 1 u₁‖ ^ 2 ≤ ‖u₁‖ ^ 2 := by
    have hp := sf_proj_pyth (qs := qs) q u₁
    have hnn : 0 ≤ ‖MeasureClass.measProj (qubitReg q) 0 u₁‖ ^ 2 := sq_nonneg _
    linarith
  have hcs : ∀ (a b x y : ℝ), (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    intro a b x y
    have : 0 ≤ (a * y - b * x) ^ 2 := sq_nonneg _
    nlinarith
  have hu0_sq : ‖u₀‖ ^ 2 ≤ (‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2) * ‖ψ‖ ^ 2 := by
    have htri : ‖u₀‖ ≤ ‖α₀₀‖ * ‖MeasureClass.measProj (qubitReg q) 0 ψ‖
        + ‖α₀₁‖ * ‖MeasureClass.measProj (qubitReg q) 1 ψ‖ := by
      dsimp [u₀]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, norm_evalL_X]
    have hsq1 : ‖u₀‖ ^ 2 ≤ (‖α₀₀‖ * ‖MeasureClass.measProj (qubitReg q) 0 ψ‖
        + ‖α₀₁‖ * ‖MeasureClass.measProj (qubitReg q) 1 ψ‖) ^ 2 := by
      have hnn : 0 ≤ ‖u₀‖ := norm_nonneg _
      nlinarith
    have hsq2 := hcs ‖α₀₀‖ ‖α₀₁‖
      ‖MeasureClass.measProj (qubitReg q) 0 ψ‖ ‖MeasureClass.measProj (qubitReg q) 1 ψ‖
    rw [sf_proj_pyth (qs := qs) q ψ] at hsq2
    linarith
  have hu1_sq : ‖u₁‖ ^ 2 ≤ (‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2) * ‖ψ‖ ^ 2 := by
    have htri : ‖u₁‖ ≤ ‖α₁₀‖ * ‖MeasureClass.measProj (qubitReg q) 0 ψ‖
        + ‖α₁₁‖ * ‖MeasureClass.measProj (qubitReg q) 1 ψ‖ := by
      dsimp [u₁]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, norm_evalL_X]
    have hsq1 : ‖u₁‖ ^ 2 ≤ (‖α₁₀‖ * ‖MeasureClass.measProj (qubitReg q) 0 ψ‖
        + ‖α₁₁‖ * ‖MeasureClass.measProj (qubitReg q) 1 ψ‖) ^ 2 := by
      have hnn : 0 ≤ ‖u₁‖ := norm_nonneg _
      nlinarith
    have hsq2 := hcs ‖α₁₀‖ ‖α₁₁‖
      ‖MeasureClass.measProj (qubitReg q) 0 ψ‖ ‖MeasureClass.measProj (qubitReg q) 1 ψ‖
    rw [sf_proj_pyth (qs := qs) q ψ] at hsq2
    linarith
  have hsum_sq :
      ‖MeasureClass.measProj (qubitReg q) 0 u₀ + MeasureClass.measProj (qubitReg q) 1 u₁‖ ^ 2
        ≤ ((ε : ℝ) * ‖ψ‖) ^ 2 := by
    have hfrob' : ‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2 + ‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2 ≤ (ε : ℝ) ^ 2 := hfrob
    have hpsi_nn : 0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
    have hmul_le :
        (‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2 + ‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2) * ‖ψ‖ ^ 2 ≤ (ε : ℝ) ^ 2 * ‖ψ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hfrob' hpsi_nn
    have hpyth_sq :
        ‖MeasureClass.measProj (qubitReg q) 0 u₀ + MeasureClass.measProj (qubitReg q) 1 u₁‖ ^ 2
          = ‖MeasureClass.measProj (qubitReg q) 0 u₀‖ ^ 2
            + ‖MeasureClass.measProj (qubitReg q) 1 u₁‖ ^ 2 := by
      rw [sq, sq, sq]; linarith
    nlinarith
  have hε_psi : 0 ≤ (ε : ℝ) * ‖ψ‖ := mul_nonneg (by exact_mod_cast hε) (norm_nonneg _)
  exact sq_le_sq_imp (norm_nonneg _) hε_psi hsum_sq

end Proofs

end ForShor.Lowering.Construct.Synthesis
