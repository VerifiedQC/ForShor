import ForShor.Extensions.VE2.LoweredWinFinal
import ForShor.Extensions.VE2.LoweredWinAgree
import ForShor.Extensions.VE2.LoweredWinFlag
import ForShor.Extensions.VE2.LoweredWinU4
import ForShor.Extensions.VE2.NativeU4

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- The body witness at every real slot prefix. Transitions between distinct
windows are supplied separately to `PulseWindows.of_shared`. -/
theorem Linked.winHyp_selected (h : R.Linked S) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) :
    ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (Native.Slots.pattern i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i := by
  intro i hi
  have fs := h.flagSteps (qs := qs) hi
  exact h.winHyp_of_fields hi (phases i hi) fs.p7 fs.p8 fs.p8m fs.p8z fs.p8t fs.p8f
    (h.win_aLk hi) (h.win_aQ1 hi) (h.win_aQ2 hi) (h.win_aQ3 hi) (h.win_aQ4 hi) (h.win_aU3 hi)
    (aU4_of (sf_NativeU4Spec qs) h hi) (aU4f_of h hi)

end Shor.VE2.Native.RunLayout
