import ApproxQFT.Construction.PhaseProviders
import ApproxQFT.Proofs.Truncation
import ApproxQFT.Construction.Realized

namespace ArithmeticAQFT
open Shor

theorem ct_direct_error (r : Reg) (t : ℕ) :
    GateError (lowerPlan (leadingPlan r t)) (lowerPlan (directPlan r)) (44/7 * ctTail (regSize r) t) := by
  rw [leadingPlan, directPlan]
  split
  · rename_i h
    simpa [h, ctTail] using GateError.refl (lowerPlan (QFTPlan.empty r h))
  · split
    · rename_i h
      simpa [h, ctTail] using GateError.refl (lowerPlan (QFTPlan.singleton r h))
    · have h : 2 ≤ regSize r := by omega
      have hm : GateError _ _ _ := leadingMiddle_error r t
      have step := (ct_direct_error (rightReg r) t).seq
        (hm.seq ((ct_direct_error (leftReg r) t).seq (GateError.refl (.RadixReverse r (regSize r/2)))))
      rw [ctTail, dite_eq_left h, mul_add, mul_add, add_assoc]
      have widths (a : ℕ) : a - min a t = a-t := by omega
      simpa only [add_zero, lowerPlan, QFTPlan.lowerWith, directMiddle, regSize_leftReg,
        regSize_rightReg, show (leftReg r).width = regSize r/2 from regSize_leftReg r,
        show (rightReg r).width = regSize r-regSize r/2 from regSize_rightReg r,
        phaseResidual, highPart, widths] using step
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem ct_error (r : Reg) (t : ℕ) (ψ : Model.State) :
    ‖evalLowCLM (lowerPlan (leadingPlan r t)) ψ - evalHighCLM (.QFT (.ofReg r)) ψ‖ ≤
      (ctBound (regSize r) t : ℝ) * ‖ψ‖ := by
  have h := ct_direct_error r t ψ
  rw [evalLowCLM_apply (lowerPlan (directPlan r)), eval_directPlan] at h
  have cap := norm_sub_le (evalLowCLM (lowerPlan (leadingPlan r t)) ψ) (evalHighCLM (.QFT (.ofReg r)) ψ)
  rw [evalLow_norm, evalHigh_norm, ← two_mul] at cap
  rw [ctBound, Rat.cast_min, min_mul_of_nonneg _ _ (norm_nonneg _)]
  exact le_min (by simpa using cap) h

noncomputable def ctProvider (r : ExtReg) (t : ℕ) : DeclaredQFT Model.qs r ⊤ := by
  let U := lowerPlan (leadingPlan r.active t)
  let cert := certifiedOnCode r U ⊤ (ctBound (regSize r.active) t) (ctBound_nonneg _ _)
    (fun ψ _ => by
      have h := ct_error r.active t ψ
      rw [evalHighCLM_apply, eval_QFT_eq_of_active_eq Model.qs (.ofReg r.active) r rfl ψ] at h
      exact h)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
  exact cert.forDirect rfl (RegEncoding.zero (Basis := Model.qs.Basis))

@[simp] theorem ctProvider_circuit (r : ExtReg) (t : ℕ) :
    (ctProvider r t).provider.circuit = lowerPlan (leadingPlan r.active t) := rfl

@[simp] theorem ctProvider_bound (r : ExtReg) (t : ℕ) :
    (ctProvider r t).provider.bound = ctBound (regSize r.active) t := rfl

theorem ctProvider_owned (r : ExtReg) (t : ℕ) :
    (ctProvider r t).provider.circuit.usedQubits ⊆ r.active.qubits.toFinset :=
  lowerPlan_owned _

theorem eval_ct_full (r : Reg) (t : ℕ) (ht : regSize r-regSize r/2 ≤ t) (ψ : Model.State) :
    evalLowCLM (lowerPlan (leadingPlan r t)) ψ = evalHighCLM (.QFT (.ofReg r)) ψ := by
  rw [leadingPlan_full r t ht]
  exact eval_directPlan r ψ

end ArithmeticAQFT
