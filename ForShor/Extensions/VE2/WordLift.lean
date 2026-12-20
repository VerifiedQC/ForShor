import ForShor.Extensions.VE2.WordNorm

open Shor Shor.Model Shor.Model.QuantumLib Shor.VE2.GradQFT

namespace Shor.VE2.Native.Words

/-- The one-wire denotation acts on the selected wire of the full model. -/
theorem wordLift_actual (k q : ℕ) (hk : 2 ≤ k) (ψ : Model.State) :
    LowerGateClass.evalL (qs := Model.qs) (actualWord q k) ψ =
      liftMap (blockVec (qubitReg q) (denote 1 (actualWord 0 k))) ψ := by
  let Acts (U V : LowGate) : Prop :=
    (evalLG U).toLinearEquiv.toLinearMap = liftMap (blockVec (qubitReg q) (denote 1 V))
  have onKets (U V : LowGate) (h : ∀ b, evalLG U (ket b) =
      blockVec (qubitReg q) (denote 1 V) b) : Acts U V := by
    apply lift_ext
    intro b
    rw [liftMap_ket]
    exact h b
  have hid : Acts .id .id := by
    apply onKets
    intro b
    change ket b = _
    rw [denote]
    erw [blockVec_eq (qubitReg q), sum_one_smul_ket (qubitReg q), mWriteNat_blockIdx]
  have hH : Acts (.H q) (.H 0) := by
    have hm : hMatrix 1 0 = hadamardMatrix := by
      have entries : hadamardMatrix =
          !![QuantumLib.hs, QuantumLib.hs; QuantumLib.hs, -QuantumLib.hs] := by
        simp [hadamardMatrix, QuantumLib.hs]
      rw [entries]
      apply Matrix.ext
      intro i j
      change Fin 2 at i
      change Fin 2 at j
      fin_cases i <;> fin_cases j <;>
        first | exact mul_one QuantumLib.hs | exact mul_neg_one QuantumLib.hs
    apply onKets
    intro b
    rw [evalLG, hadamardLift, denote, hm]
    exact blockLift_ket (qubitReg q) hadamardMatrix _ b
  have hX : Acts (.X q) (.X 0) := by
    apply onKets
    intro b
    rw [evalLG, permLift_ket, xPerm_apply, xBasis, denote]
    change _ = ∑ y : Fin 2, permMatrix 1 (xPerm 0) y (blockIdx (qubitReg q) b) •
      ket (mWriteNat (qubitReg q) y.val b)
    rw [Fin.sum_univ_two, blockIdx_qubitReg]
    have h0 : permIdx 1 (xPerm 0) 0 = 1 := rfl
    have h1 : permIdx 1 (xPerm 0) 1 = 0 := rfl
    cases hb : b q <;> simp [permMatrix, h0, h1]
  have hp (θ : Angle) : Acts (.Phase q θ) (.Phase 0 θ) := by
    apply onKets
    intro b
    have hbit : idxBasis 1 (blockIdx (qubitReg q) b) 0 = b q := by
      rw [blockIdx_qubitReg]
      cases b q <;> rfl
    rw [evalLG, diagLift_ket, denote]
    erw [blockVec_eq (qubitReg q), Finset.sum_eq_single (blockIdx (qubitReg q) b)]
    · simp [diagMatrix, mWriteNat_blockIdx, lowPhaseDiag, hbit]
      intro h
      exact (h rfl).elim
    · intro y _ hy
      simp [diagMatrix]
      intro e
      exact (hy e).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have seq {U V S T : LowGate} (hU : Acts U V) (hS : Acts S T) :
      Acts (.seq U S) (.seq V T) := by
    apply onKets
    intro b
    change (evalLG S).toLinearEquiv.toLinearMap
      ((evalLG U).toLinearEquiv.toLinearMap (ket b)) = _
    unfold Acts at hU hS
    rw [hS, hU, liftMap_ket, denote]
    exact liftMap_blockVec (qubitReg q) (denote 1 V) (denote 1 T) b
  have hw : Acts (actualWord q k) (actualWord 0 k) := by
    have hk1 : k ≠ 1 := by omega
    simp only [actualWord, if_neg hk1]
    induction (entry k).pulses.toList with
    | nil => exact hid
    | cons c cs ih =>
      simp only [List.foldr_cons]
      refine seq ?_ ih
      -- Expose the imported private match by definitional equality at both wires.
      change (fun f : ℕ → LowGate => Acts (f q) (f 0)) (fun i =>
        match c with
        | 'h' => LowGate.H i
        | 'x' => LowGate.X i
        | 's' => LowGate.Phase i (1 / 2)
        | 't' => LowGate.Phase i (1 / 4)
        | 'z' => LowGate.Phase i 1
        | _ => LowGate.id)
      try dsimp only
      split <;> first
        | exact hH
        | exact hX
        | exact hp _
        | exact hid
        | (split <;> first | contradiction | exact hid)
  exact LinearMap.congr_fun hw ψ

theorem wordLift_phase (k q : ℕ) (ψ : Model.State) :
    LowerGateClass.evalL (qs := Model.qs) (dyadic q k) ψ =
      liftMap (blockVec (qubitReg q)
        (phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k)))) ψ := by
  let θ : Angle := (-2 : ℚ) / 2 ^ k
  have h : (evalLG (.Phase q θ)).toLinearEquiv.toLinearMap =
      liftMap (blockVec (qubitReg q) (phaseShift (Angle.toReal θ))) := by
    apply lift_ext
    intro b
    change evalLG (.Phase q θ) (ket b) = _
    rw [evalLG, diagLift_ket, liftMap_ket]
    change _ = ∑ y : Fin 2, phaseShift (Angle.toReal θ) y (blockIdx (qubitReg q) b) •
      ket (mWriteNat (qubitReg q) y.val b)
    have hw := mWriteNat_blockIdx (qubitReg q) b
    rw [blockIdx_qubitReg] at hw
    rw [Fin.sum_univ_two, blockIdx_qubitReg]
    cases hb : b q <;> simp [hb] at hw <;> simp [lowPhaseDiag, hb, phaseShift, hw]
  exact LinearMap.congr_fun h ψ

theorem wordLift_residual (k q : ℕ) (hk : 2 ≤ k) (ψ : Model.State) :
    sf_ex ((entry k).phasePi : ℝ) • LowerGateClass.evalL (qs := Model.qs) (actualWord q k) ψ -
        LowerGateClass.evalL (qs := Model.qs) (dyadic q k) ψ =
      liftMap (blockVec (qubitReg q)
        (sf_ex ((entry k).phasePi : ℝ) • denote 1 (actualWord 0 k) -
          phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k)))) ψ := by
  have lin (z : ℂ) (A B : CSquare 2) :
      z • liftMap (blockVec (qubitReg q) A) - liftMap (blockVec (qubitReg q) B) =
        liftMap (blockVec (qubitReg q) (z • A - B)) := by
    apply lift_ext
    intro b
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, liftMap_ket]
    unfold blockVec
    simp only [Finset.smul_sum, smul_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← sub_smul]
    rfl
  rw [wordLift_actual k q hk, wordLift_phase]
  exact LinearMap.congr_fun (lin (sf_ex ((entry k).phasePi : ℝ)) (denote 1 (actualWord 0 k))
    (phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k)))) ψ

/-- ZS and ZST have zero mathematical error despite positive interval allowances. -/
theorem wordLift_exact (k : ℕ) (hk : k = 2 ∨ k = 3) (q : ℕ) (ψ : Model.State) :
    sf_ex ((entry k).phasePi : ℝ) • LowerGateClass.evalL (qs := Model.qs) (actualWord q k) ψ =
      LowerGateClass.evalL (qs := Model.qs) (dyadic q k) ψ := by
  have hperiod (a b : ℝ) (h : a = b + 2) : sf_ex a = sf_ex b := by
    have h1 : sf_ex 1 = -1 := by simp only [sf_ex, mul_one, Complex.exp_pi_mul_I]
    have h2 : sf_ex 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, sf_ex_add', h1]
      norm_num
    rw [h, sf_ex_add', h2, mul_one]
  have hphase : (entry k).phasePi = 0 := by rcases hk with rfl | rfl <;> rfl
  rw [hphase, Rat.cast_zero, sf_ex_zero, one_smul]
  have seq (U V : LowGate) (φ : Model.State) : evalLG (.seq U V) φ = evalLG V (evalLG U φ) := rfl
  have hid (φ : Model.State) : evalLG .id φ = φ := rfl
  have hp (θ : Angle) (b : ModelBasis) : evalLG (.Phase q θ) (ket b) =
      (if b q then sf_ex (θ : ℝ) else 1) • ket b := by
    rw [evalLG, diagLift_ket, lowPhaseDiag, sf_ex, Angle.toReal, mul_comm (θ : ℝ) Real.pi]
  have h : (evalLG (actualWord q k)).toLinearEquiv.toLinearMap =
      (evalLG (dyadic q k)).toLinearEquiv.toLinearMap := by
    apply lift_ext
    intro b
    change evalLG (actualWord q k) (ket b) = evalLG (dyadic q k) (ket b)
    have zs : actualWord q 2 = .seq (.Phase q 1) (.seq (.Phase q (1 / 2)) .id) := rfl
    have zst : actualWord q 3 = .seq (.Phase q 1)
        (.seq (.Phase q (1 / 2)) (.seq (.Phase q (1 / 4)) .id)) := rfl
    rcases hk with rfl | rfl
    all_goals
      simp only [zs, zst, dyadic, seq, hid, hp, map_smul, smul_smul]
      cases hb : b q
      · simp
      · simp [sf_ex_add]
        apply congrArg (fun z : ℂ => z • ket b)
        apply hperiod
        norm_num
  exact LinearMap.congr_fun h ψ

/-- WordLift: only the thirty scalar Frobenius inequalities remain as input. -/
theorem wordAccuracy_of_frobenius
    (hnum : ∀ k : ℕ, 4 ≤ k → k ≤ 33 →
      let E : CSquare 2 := sf_ex ((entry k).phasePi : ℝ) • denote 1 (actualWord 0 k) -
        phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k))
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖E i j‖ ^ 2) ≤ ((entry k).error : ℝ)) :
    WordAccuracy Model.qs := by
  intro k hk hmax q ψ
  by_cases hs : k = 2 ∨ k = 3
  · rw [wordLift_exact k hs q ψ, sub_self, norm_zero]
    have he : 0 ≤ (entry k).error := by
      rcases hs with rfl | rfl <;> decide +kernel
    refine mul_nonneg ?_ (norm_nonneg _)
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr he
  · rw [wordLift_residual k q hk]
    exact (wordLift_frobenius q _ ψ).trans
      (mul_le_mul_of_nonneg_right (hnum k (by omega) hmax) (norm_nonneg ψ))

end Shor.VE2.Native.Words
