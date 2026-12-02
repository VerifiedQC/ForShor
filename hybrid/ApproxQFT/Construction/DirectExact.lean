import ApproxQFT.Proofs.Decomposition
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.PlanSemantics

namespace ArithmeticAQFT
open Shor

theorem eval_directPlan (r : Reg) (ψ : Model.State) :
    LowerGateClass.evalL (qs := Model.qs) (lowerPlan (directPlan r)) ψ =
      Model.qs.eval (.QFT (.ofReg r)) ψ := by
  rw [directPlan]
  split
  · rename_i h
    exact (QFTSemantics.eval_QFT_size0 (qs := Model.qs) (r := .ofReg r) (ψ := ψ) h).symm
  · split
    · rename_i h
      exact (QFTSemantics.eval_QFT_size1 (qs := Model.qs) (r := .ofReg r) (ψ := ψ) h).symm
    · simp only [lowerPlan, QFTPlan.lowerWith, LowerGateClass.evalL_seq]
      have hr := eval_directPlan (rightReg r)
      have hl := eval_directPlan (leftReg r)
      simp only [lowerPlan] at hr hl
      rw [hr, hl]
      exact eval_direct_split r ψ
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

noncomputable def directExactProvider (r : ExtReg) : DeclaredQFT Model.qs r ⊤ := by
  let U := lowerPlan (directPlan r.active)
  have forward (ψ : Model.State) : evalLowCLM U ψ = evalHighCLM (.QFT r) ψ :=
    (eval_directPlan r.active ψ).trans (eval_QFT_eq_of_active_eq Model.qs _ r rfl ψ)
  let cert := certifiedOnCode r U ⊤ 0 le_rfl (fun ψ _ => by simp [forward ψ])
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
  exact cert.forDirect rfl (RegEncoding.zero (Basis := Model.qs.Basis))

@[simp] theorem directExactProvider_circuit (r : ExtReg) :
    (directExactProvider r).provider.circuit = lowerPlan (directPlan r.active) := rfl

@[simp] theorem directExactProvider_bound (r : ExtReg) :
    (directExactProvider r).provider.bound = 0 := rfl

end ArithmeticAQFT
