import ForShor.Extensions.VE2.LoweredFlagCorrection
import ForShor.Extensions.VE2.LoweredFlagFrame

/-! The six propagation fields of Q1 `WinHyp` at the canonical `winInv`,
    `winIa`, `winIb`. No input-range premise or ideal-prefix assumption. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ)
  (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

structure FlagSteps : Prop where
  p7 : ∀ φ, R.winInv qs S i 7 φ → R.winInv qs S i 8 (qs.eval (S i).w.G3 φ)
  p8 : ∀ φ, R.winInv qs S i 8 φ → R.winIa qs S i (qs.eval (Gate.H (S i).w.flag) φ)
  p8m : ∀ φ z, R.winIa qs S i φ → R.winIb qs S i z (measureResetBranch (S i).w.flag z φ)
  p8z : ∀ z, R.winIb qs S i z 0
  p8t : ∀ φ, R.winIb qs S i true φ → R.winInv qs S i 9 (LowerGateClass.evalL (u4G (S i)) φ)
  p8f : ∀ φ, R.winIb qs S i false φ → R.winInv qs S i 9 φ

variable {R S i qs}

theorem Linked.flagSteps (h : R.Linked S) (hi : i < R.sched.length) : R.FlagSteps S i qs := by
  refine ⟨h.flag_p7 hi, h.flag_p8 hi, h.flag_p8m hi, ?_, ?_, fun _ hφ => hφ⟩
  · exact fun _ => ⟨0, .zero, (MGate.lowGate_evalL_zero_state _).symm⟩
  · intro φ hφ
    change Prep qs R.cat (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ at hφ
    refine h.correction_prepared hi (fun x hx => ⟨hx.1.2.2.2.2, ?_⟩) hφ
    rw [← (h.window i hi).flag]
    exact hx.2

#print axioms Linked.flagSteps
end Shor.VE2.Native.RunLayout
