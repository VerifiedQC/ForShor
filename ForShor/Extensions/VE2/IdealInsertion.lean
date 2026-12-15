/- VE-2: branch law for one compact auxiliary block. VE-P6's H/measure chain
on a zero register has no parity sign. It returns the entire input branch. -/
import ForShor.Extensions.VE2.IdealAux

namespace Shor.VE2.Run

open W1.Step

noncomputable def auxAmp (l : ℕ) (_ : Record) : ℂ := sf_c ^ l

theorem auxAmp_normalized (l : ℕ) :
    ∑ z : Fin l → Bool, ‖auxAmp l (List.ofFn z)‖ ^ 2 = 1 := by
  simp only [auxAmp, sf_c_pow]
  exact weight_sum l

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

private theorem zero_chain (B : Reg) (z : Record) (hz : z.length = B.width)
    {φ : qs.State} (h : CleanClosure (fun x => RegEncoding.toNat B x = 0) φ) :
    sf_Mchain B.qubits z (qs.eval (H_reg B) φ) = sf_c ^ B.width • φ := by
  induction h with
  | zero => rw [QSemantics.eval_zero, sf_Mchain_zero, smul_zero]
  | add _ _ ha hb => rw [QSemantics.eval_add, sf_Mchain_add, ha, hb, smul_add]
  | smul a _ ih => rw [QSemantics.eval_smul, sf_Mchain_smul, ih, smul_comm]
  | ket x hx =>
    have hk := sf_HK (qs := qs) B.qubits.reverse x
    rw [List.reverse_reverse] at hk
    have hσ := sf_sigma_eq_dotSign B.qubits z hz x (RegEncoding.toNat B x)
      (fun i hi => sf_bit_qubits_get B x i hi)
    have hsign : dotSign z 0 = 1 := by simp [dotSign, dotParity]
    rw [sf_H_reg_eq, hk, sf_chain B.nodup z hz, hσ, hx, hsign, mul_one,
      sf_clrL_eq_writeNat, ← hx, RegEncoding.writeNat_toNat]
    rfl

private theorem bank_branch (B : Reg) (ψ : MState qs) (r z : Record) (hz : z.length = B.width)
    (h : CleanClosure (fun x => RegEncoding.toNat B x = 0) (ψ r)) :
    (auxBank B).eval ψ (r ++ z) = sf_c ^ B.width • ψ r := by
  rw [auxBank, eval_seq, sf_eval_measureList _ _ _ _ hz, eval_unitary]
  exact zero_chain B z hz h

/-- A flag first, then the bank. No product-state assumption on the remaining wires. -/
theorem insert_aux (q : ℕ) (B : Reg) {ψ : MState qs} {k : ℕ}
    (hs : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hf : ∀ r, CleanClosure (fun x => RegEncoding.toNat (qubitReg q) x = 0) (ψ r))
    (hb : ∀ r, CleanClosure (fun x => RegEncoding.toNat B x = 0) (ψ r)) :
    Emb k (1 + B.width) (auxAmp (1 + B.width))
      ((auxBank B).eval ((auxFlag q).eval ψ)) ψ := by
  have hid : (MGateX.unitary Gate.id).eval ψ = ψ := funext fun r => GateSemanticsCore.eval_id (ψ r)
  conv_rhs => rw [← hid]
  apply emb_of_block Gate.id hs
  · have h := eval_support (MGateX.seq (auxFlag q) (auxBank B)) hs
    simpa only [eval_seq, MGateX.numMeas, auxFlag, auxBank, numMeas_measureList, Reg.width,
      zero_add] using h
  · intro r z _ hz
    cases z with
    | nil => simp only [List.length_nil] at hz; omega
    | cons a z =>
      have hl : z.length = B.width := by simp only [List.length_cons] at hz; omega
      have hflag : (auxFlag q).eval ψ (r ++ [a]) = sf_c ^ 1 • ψ r := by
        have e : (auxFlag q).eval ψ = (auxBank (qubitReg q)).eval ψ := by
          funext x
          simp [auxFlag, auxBank, qubitReg, Reg.singleton, H_reg, regQubits, measureList,
            MGateX.eval, QSemantics.eval_id]
        rw [e]
        exact bank_branch _ ψ r [a] rfl (hf r)
      have hc : CleanClosure (fun x => RegEncoding.toNat B x = 0) ((auxFlag q).eval ψ (r ++ [a])) := by
        rw [hflag]
        exact .smul _ (hb r)
      rw [show r ++ a :: z = (r ++ [a]) ++ z by simp, bank_branch B _ _ z hl hc,
        hflag, smul_smul, QSemantics.eval_id, auxAmp, pow_add, mul_comm]

end Shor.VE2.Run
