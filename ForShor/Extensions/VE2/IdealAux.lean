import ForShor.Extensions.VE2.Proofs.Erase
import ForShor.Extensions.VE2.Setup

/-! Ideal auxiliary outcomes preserve the entire correlated input predicate
when the measured register starts clean. Use the proved P6 branch formula. -/
namespace Shor.VE2.Native.RunLayout

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

private theorem chain_clean {Q : qs.Basis → Prop} (B : Reg)
    (hz : ∀ x, Q x → RegEncoding.toNat B x = 0) (z : Record) (hlen : z.length = B.width)
    {φ : qs.State} (hφ : CleanClosure Q φ) :
    CleanClosure Q (sf_Mchain B.qubits z (qs.eval (H_reg B) φ)) := by
  induction hφ with
  | zero => rw [QSemantics.eval_zero, sf_Mchain_zero]; exact .zero
  | add _ _ ha hb => rw [QSemantics.eval_add, sf_Mchain_add]; exact .add ha hb
  | smul a _ ih => rw [QSemantics.eval_smul, sf_Mchain_smul]; exact .smul a ih
  | ket x hx =>
    have hk := sf_HK (qs := qs) B.qubits.reverse x
    rw [List.reverse_reverse] at hk
    rw [sf_H_reg_eq, hk, sf_chain B.nodup z hlen, sf_clrL_eq_writeNat, ← hz x hx,
      RegEncoding.writeNat_toNat]
    exact .smul _ (.ket x hx)

theorem auxBank_clean {Q : qs.Basis → Prop} (B : Reg)
    (hz : ∀ x, Q x → RegEncoding.toNat B x = 0) {k : ℕ} {ψ : MState qs}
    (hs : ∀ r : Record, r.length ≠ k → ψ r = 0) (hc : ∀ r, CleanClosure Q (ψ r)) :
    ∀ r, CleanClosure Q ((auxBank B).eval ψ r) := by
  intro r
  by_cases hr : r.length = k + B.width
  · have he : (r.drop k).length = B.width := by simp [hr]
    conv_rhs => rw [← List.take_append_drop k r]
    rw [auxBank, eval_seq, sf_eval_measureList _ _ _ _ he]
    exact chain_clean B hz _ he (hc _)
  · rw [eval_support _ hs r (by simpa [auxBank, MGateX.numMeas, numMeas_measureList, Reg.width] using hr)]
    exact .zero

theorem auxFlag_clean {Q : qs.Basis → Prop} (q : ℕ)
    (hz : ∀ x, Q x → RegEncoding.toNat (qubitReg q) x = 0) {k : ℕ} {ψ : MState qs}
    (hs : ∀ r : Record, r.length ≠ k → ψ r = 0) (hc : ∀ r, CleanClosure Q (ψ r)) :
    ∀ r, CleanClosure Q ((auxFlag q).eval ψ r) := by
  have he : (auxFlag q).eval ψ = (auxBank (qubitReg q)).eval ψ := by
    funext r
    simp [auxFlag, auxBank, qubitReg, Reg.singleton, H_reg, regQubits, measureList, MGateX.eval,
      QSemantics.eval_id]
  rw [he]
  exact auxBank_clean _ hz hs hc

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem idealX_isom {η : ℝ} (s : Setup η) : s.idealX.Isom qs := by
  have hm (l : List ℕ) : (measureList l).Isom qs := by
    induction l with
    | nil => trivial
    | cons q l ih => exact ⟨trivial, ih⟩
  exact ⟨trivial, ⟨trivial, trivial⟩, trivial, hm _⟩

#print axioms auxBank_clean
#print axioms auxFlag_clean
#print axioms idealX_isom
end Shor.VE2.Native.RunLayout
