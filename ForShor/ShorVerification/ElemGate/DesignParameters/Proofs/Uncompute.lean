import ForShor.ShorVerification.ElemGate.DesignParameters.Statement
import ForShor.ShorVerification.ElemGate.Program.Main

/-!
# Uncomputing a logical AND by measurement

`evalE_cz_ket`: the controlled-`Z` gate multiplies a basis ket by `-1` exactly when both its qubits are set.
`uncomputeAnd_implements`: on the basis states where `t` holds `a ∧ b`, the program `uncomputeAnd a b t c` clears
`t`, with two branches of weight `1 / √2`, from the projector laws of `MeasureClass` and the gate laws.
-/

namespace Shor

open RegEncoding ElemGate

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs]

theorem bit_writeNat_qubitReg_of_ne {Basis : Type*} [RegEncoding Basis] {p q : ℕ} (h : p ≠ q) (v : ℕ) (b : Basis) :
    bit p (writeNat (qubitReg q) v b) = bit p b :=
  bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using h)

/-- A `CNOT` whose control is clear does nothing. -/
theorem evalE_CNOT_ket_of_ctrl_false {a b : ℕ} (γ : qs.Basis) (h : bit a γ = false) :
    ElemGateClass.evalE (.CNOT a b) (qs.ket γ) = qs.ket γ := by
  rw [ElemGateClass.evalE_CNOT_ket]
  unfold cnotBasis
  split <;> simp [h]

/-- A `CNOT` whose control is set flips its target. -/
theorem evalE_CNOT_ket_of_ctrl_true {a b : ℕ} (hab : a ≠ b) (γ : qs.Basis) (h : bit a γ = true) :
    ElemGateClass.evalE (.CNOT a b) (qs.ket γ) = qs.ket (writeNat (qubitReg b) (if bit b γ then 0 else 1) γ) := by
  rw [ElemGateClass.evalE_CNOT_ket]
  unfold cnotBasis
  simp [hab, h]

theorem evalE_cz_ket {a b : ℕ} (hab : a ≠ b) (γ : qs.Basis) :
    ElemGateClass.evalE (cz a b) (qs.ket γ) = (if bit a γ && bit b γ then (-1 : ℂ) else 1) • qs.ket γ := by
  have hba : b ≠ a := Ne.symm hab
  have hself := writeNat_qubitReg_self b γ
  have h00 := writeNat_overwrite_same_reg (qubitReg b) 0 0 γ
  have h10 := writeNat_overwrite_same_reg (qubitReg b) 1 0 γ
  have h01 := writeNat_overwrite_same_reg (qubitReg b) 0 1 γ
  have h11 := writeNat_overwrite_same_reg (qubitReg b) 1 1 γ
  have ha0 := bit_writeNat_qubitReg_of_ne hab 0 γ
  have ha1 := bit_writeNat_qubitReg_of_ne hab 1 γ
  show ElemGateClass.evalE (.seq (.H b) (.seq (.CNOT a b) (.H b))) (qs.ket γ) = _
  rw [ElemGateClass.evalE_seq, ElemGateClass.evalE_seq]
  cases ha : bit a γ
  · have hfix : ElemGateClass.evalE (.CNOT a b) (ElemGateClass.evalE (.H b) (qs.ket γ)) =
        ElemGateClass.evalE (.H b) (qs.ket γ) := by
      rw [ElemGateClass.evalE_H_ket, ElemGateClass.evalE_smul, ElemGateClass.evalE_add, ElemGateClass.evalE_smul,
        evalE_CNOT_ket_of_ctrl_false _ (by rw [ha0, ha]), evalE_CNOT_ket_of_ctrl_false _ (by rw [ha1, ha])]
    rw [hfix, ElemGate.H_H_ket]
    simp
  · rw [ElemGateClass.evalE_H_ket]
    simp only [ElemGateClass.evalE_smul, ElemGateClass.evalE_add]
    rw [evalE_CNOT_ket_of_ctrl_true hab _ (by rw [ha0, ha]), evalE_CNOT_ket_of_ctrl_true hab _ (by rw [ha1, ha])]
    simp only [LowerGateClass.bit_writeNat_qubitReg_zero, LowerGateClass.bit_writeNat_qubitReg_one, ite_true,
      Bool.false_eq_true, ite_false, h10, h01]
    simp only [ElemGateClass.evalE_H_ket]
    simp only [LowerGateClass.bit_writeNat_qubitReg_zero, LowerGateClass.bit_writeNat_qubitReg_one, ite_true,
      Bool.false_eq_true, ite_false, h00, h10, h01, h11]
    cases hb : bit b γ
    · rw [hb] at hself
      simp only [Bool.false_eq_true, ite_false] at hself
      simp only [Bool.true_and, Bool.false_eq_true, ite_false]
      rw [show qs.ket γ = qs.ket (writeNat (qubitReg b) 0 γ) from by rw [hself]]
      trans (((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2) • qs.ket (writeNat (qubitReg b) 0 γ)
      · module
      · rw [invSqrtTwo_sq_mul_two, one_smul]
    · rw [hb] at hself
      simp only [ite_true] at hself
      simp only [Bool.true_and, ite_true]
      rw [show qs.ket γ = qs.ket (writeNat (qubitReg b) 1 γ) from by rw [hself]]
      trans (-(((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2)) •
        qs.ket (writeNat (qubitReg b) 1 γ)
      · module
      · rw [invSqrtTwo_sq_mul_two]

theorem uncomputeAnd_implements [MeasureClass qs] {a b t c : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (uncomputeAnd a b t c).Implements qs (fun β => bit t β = (bit a β && bit b β))
      (fun β => writeNat (qubitReg t) 0 β) := by
  intro σ
  refine ⟨[(1 / Real.sqrt (2 : ℝ) : ℂ), (1 / Real.sqrt (2 : ℝ) : ℂ)], ?_, ?_⟩
  · rw [weighted_iff_forall₂]
    simp only [uncomputeAnd, Prog.branches, seqBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, Branch.andThen, Cond.eval, Function.update_self,
      Bool.false_eq_true, ite_false, ite_true]
    have h0 : ∀ β : qs.Basis, toNat (qubitReg t) (writeNat (qubitReg t) 0 β) = 0 := fun β =>
      toNat_writeNat_of_lt _ _ _ (by show 0 < 2 ^ 1; norm_num)
    have h1 : ∀ β : qs.Basis, toNat (qubitReg t) (writeNat (qubitReg t) 1 β) = 1 := fun β =>
      toNat_writeNat_of_lt _ _ _ (by show 1 < 2 ^ 1; norm_num)
    refine .cons (fun β _ => ?_) (.cons (fun β hβ => ?_) .nil)
    · show (MeasureClass.measProj (qubitReg t) 0) (ElemGateClass.evalE (.H t) (qs.ket β)) = _
      rw [ElemGateClass.evalE_H_ket, map_smul, map_add, map_smul, MeasureClass.measProj_ket,
        MeasureClass.measProj_ket, h0, h1]
      simp
    · show ElemGateClass.evalE (.seq (cz a b) (.X t))
        ((MeasureClass.measProj (qubitReg t) 1) (ElemGateClass.evalE (.H t) (qs.ket β))) = _
      rw [ElemGateClass.evalE_H_ket, map_smul, map_add, map_smul, MeasureClass.measProj_ket,
        MeasureClass.measProj_ket, h0, h1]
      simp only [zero_ne_one, ite_false, ite_true, zero_add]
      rw [ElemGateClass.evalE_smul, ElemGateClass.evalE_smul, ElemGateClass.evalE_seq, evalE_cz_ket hab,
        ElemGateClass.evalE_smul, ElemGateClass.evalE_X_ket, bit_writeNat_qubitReg_of_ne hat,
        bit_writeNat_qubitReg_of_ne hbt, LowerGateClass.bit_writeNat_qubitReg_one, writeNat_overwrite_same_reg, hβ]
      cases bit a β && bit b β
      · simp
      · simp only [ite_true, smul_smul]
        congr 1
        ring
  · simp [normSqSum]
    norm_num

end Shor
