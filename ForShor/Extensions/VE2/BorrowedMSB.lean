import ForShor.Extensions.VE2.BorrowedSite

/-! A measured native example: kick the gradient's most significant bit
controlled by a temporary AND. One actual AND-adjoint record is written.
This is a primitive witness, not a transcription of a selected31 site. -/
namespace Shor.VE2.Native.Borrowed
open Grad LowerGateClass

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {B : Reg} {j a b t : ℕ}

/-- The most significant gradient bit is a minus state. Pair the two terms
of the final VE-P8 step instead of assuming a tensor decomposition. -/
theorem x_msb (hw : B.width = j + 1) (x : qs.Basis) :
    evalL (.X (W1.Lookup.qAt B j)) (gradState B x) = (-1 : ℂ) • gradState B x := by
  have hj : j < B.width := by omega
  have last : gradState B x = evalL (Grad.sf_step B j)
      (∑ k ∈ Finset.range (2 ^ j), Grad.sf_c B.width j k • qs.ket (RegEncoding.writeNat B k x)) := by
    rw [sf_step_invariant B j x hj, ← hw]
    unfold gradState
    simp only [Grad.sf_c, sf_sqrt_norm]
  have minus : Complex.exp (-(2 * Real.pi * (2 ^ j : ℝ) / 2 ^ B.width : ℝ) * Complex.I) = -1 := by
    have e : (2 * Real.pi * (2 ^ j : ℝ) / 2 ^ B.width : ℝ) = Real.pi := by
      rw [hw, pow_succ]
      field_simp
    rw [e, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  rw [last, sf_evalL_sum, sf_evalL_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  let q := W1.Lookup.qAt B j
  have flip : flipB q (RegEncoding.writeNat B k x) = RegEncoding.writeNat B (k + 2 ^ j) x := by
    have hz : RegEncoding.bit q (RegEncoding.writeNat B k x) = false := by
      rw [sf_bit_qAt_writeNat B j k x hj (hk'.trans_le (Nat.pow_le_pow_right (by decide) hj.le))]
      exact Nat.testBit_lt_two_pow hk'
    unfold flipB
    rw [hz]
    simpa using sf_insert_bit B j k 1 x hj hk' (by decide)
  have back : flipB q (RegEncoding.writeNat B (k + 2 ^ j) x) = RegEncoding.writeNat B k x :=
    by rw [← flip, flipB_flipB]
  rw [evalL_smul, sf_step_ket B j x hj k hk', minus]
  rw [evalL_smul, evalL_smul, evalL_add, evalL_smul, evalL_X_flip, evalL_X_flip, flip, back,
    neg_one_smul, neg_one_smul, neg_one_smul, ← smul_neg, ← smul_neg, neg_add_rev, neg_neg]

private theorem cx_msb (hw : B.width = j + 1) (ht : t ∉ B.qubits) (x : qs.Basis) :
    evalL (.CNOT t (W1.Lookup.qAt B j)) (gradState B x) =
      (if RegEncoding.bit t x then (-1 : ℂ) else 1) • gradState B x := by
  have hn : t ≠ W1.Lookup.qAt B j := fun e => ht (e.symm ▸ W1.Lookup.qAt_mem B (by omega))
  cases h : RegEncoding.bit t x
  · simp only [Bool.false_eq_true, ite_false, one_smul]
    unfold gradState
    rw [sf_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [evalL_smul, evalL_CNOT_flip hn, RegEncoding.bit_writeNat_out _ _ _ _ ht, h,
      Bool.false_eq_true, ite_false]
  · rw [ite_eq_left rfl, ← x_msb hw]
    unfold gradState
    rw [sf_evalL_sum, sf_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [evalL_smul, evalL_CNOT_flip hn, RegEncoding.bit_writeNat_out _ _ _ _ ht, h,
      ite_true, evalL_X_flip]

def msbProgram (B : Reg) (j a b t : ℕ) : NProg :=
  [.and a b t true true, .cx t (W1.Lookup.qAt B j), .andAdj a b t true true]

private theorem compute_and (ha : a ∉ B.qubits) (hb : b ∉ B.qubits) (ht : t ∉ B.qubits)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : qs.Basis) :
    evalL (andL a b t true true) (gradState B x) = gradState B (andB a b t true true x) := by
  unfold gradState
  rw [sf_evalL_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalL_smul, evalL_andL_ket hab hat hbt]
  unfold andB
  rw [RegEncoding.bit_writeNat_out _ _ _ _ ha, RegEncoding.bit_writeNat_out _ _ _ _ hb]
  split
  · rw [show RegEncoding.writeNat B k (flipB t x) = flipB t (RegEncoding.writeNat B k x)
      from W1.Frame.writeNat_flipB ht k x]
  · rfl

theorem msb_agree (hw : B.width = j + 1) (ha : a ∉ B.qubits) (hb : b ∉ B.qubits) (ht : t ∉ B.qubits)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    OnGrad qs B (fun x => RegEncoding.toNat (qubitReg t) x = 0) (msbProgram B j a b t).coh (czL a b) := by
  intro x _ hx
  have e : RegEncoding.bit t x = false := by simpa [Readout.toNat_qubitReg] using hx
  let y := andB a b t true true x
  have ey : RegEncoding.bit t y = (RegEncoding.bit a x && RegEncoding.bit b x) := by
    cases h1 : RegEncoding.bit a x <;> cases h2 : RegEncoding.bit b x <;> simp [y, andB, e, h1, h2]
  have back : andB a b t true true y = x := by
    cases h1 : RegEncoding.bit a x <;> cases h2 : RegEncoding.bit b x <;>
      simp [y, andB, bit_flipB_ne hat, bit_flipB_ne hbt, h1, h2, flipB_flipB]
  refine ⟨czSign (RegEncoding.bit a x) (RegEncoding.bit b x), ?_, ?_⟩
  · simp only [msbProgram, NProg.coh, NOp.coh, evalL_seq, evalL_id]
    rw [compute_and ha hb ht hab hat hbt, cx_msb hw ht, evalL_smul,
      compute_and ha hb ht hab hat hbt, back, ey]
    rfl
  · unfold gradState
    rw [sf_evalL_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalL_smul, evalL_czL_ket hab, RegEncoding.bit_writeNat_out _ _ _ _ ha,
      RegEncoding.bit_writeNat_out _ _ _ _ hb, smul_comm]

theorem msb_ok (hw : B.width = j + 1) (ha : a ∉ B.qubits) (hb : b ∉ B.qubits) (ht : t ∉ B.qubits)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : qs.Basis)
    (hx : RegEncoding.toNat (qubitReg t) x = 0) : AndOK (msbProgram B j a b t) (gradState B x) := by
  have e : RegEncoding.bit t x = false := by simpa [Readout.toNat_qubitReg] using hx
  refine ⟨trivial, trivial, ⟨hab, hat, hbt, ?_⟩, trivial⟩
  simp only [NOp.coh]
  rw [compute_and ha hb ht hab hat hbt, cx_msb hw ht]
  apply CleanClosure.smul
  unfold gradState
  apply Finset.sum_induction _ _ (fun _ _ h₁ h₂ => CleanClosure.add h₁ h₂) CleanClosure.zero
  intro k _
  refine .smul _ (.ket _ ?_)
  unfold AndHolds
  rw [RegEncoding.bit_writeNat_out _ _ _ _ ht, RegEncoding.bit_writeNat_out _ _ _ _ ha,
    RegEncoding.bit_writeNat_out _ _ _ _ hb]
  cases h1 : RegEncoding.bit a x <;> cases h2 : RegEncoding.bit b x <;>
    simp [andB, bit_flipB_ne hat, bit_flipB_ne hbt, h1, h2, e]

end Shor.VE2.Native.Borrowed
