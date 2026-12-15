import ForShor.Extensions.VE2.NativePulse
import ForShor.Extensions.VE2.NativeTail

namespace Shor.VE2.Native

theorem readout_sim {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
    {i : ℕ} {Ψ Φ : MState qs} {amp : Record → ℂ} (h : R.Linked S) (hi : i < R.sched.length)
    (hs : Sim 0 (Slots.pattern i ++ winTail R i) amp Ψ Φ)
    (hn : FiberNorm 0 (Slots.pattern i ++ winTail R i) amp) :
    ∃ a : Record → ℂ, Sim 0 (Slots.pattern (i+1)) a
      ((Words.replay (R.window i).readout).eval Ψ)
      ((Words.pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (Run.offset S i) (Run.addr S i).width).eval Φ) ∧
      FiberNorm 0 (Slots.pattern (i+1)) a := by
  rw [Slots.tail_eq h.shape hi] at hs hn
  exact Slots.replay_sim h hi hs hn

#print axioms readout_sim
end Shor.VE2.Native
