import ForShor.Extensions.VE2.ParticipantPulse

/-! # W04 · participant readout simulation, schedule-general

The schedule-general form of `NativeReadout.readout_sim`: the raw window
readout and the compact pulse window agree on the executed schedule. -/

namespace Shor.VE2.Native.Participant.Pulse

open Shor.VE2.Native
open Shor.VE2.Native.Words
open Shor.VE2.Native.RunLayout
open Shor.VE2.Native.Participant.Tape

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
  {ws : List ℕ} {i : ℕ} {Ψ Φ : MState qs} {amp : Record → ℂ}

theorem readout_sim_on (h : R.LinkedOn S ws) (hE : EraseFits R) (hi : i < R.sched.length)
    (hs : Sim 0 (mask R i ++ winTail R i) amp Ψ Φ)
    (hn : FiberNorm 0 (mask R i ++ winTail R i) amp) :
    ∃ a : Record → ℂ, Sim 0 (mask R (i + 1)) a
      ((Words.replay (R.window i).readout).eval Ψ)
      ((Words.pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (Run.offset S i)
        (Run.addr S i).width).eval Φ) ∧
      FiberNorm 0 (mask R (i + 1)) a := by
  rw [tail_eq] at hs hn
  exact replay_sim_on h hE hi hs hn

end Shor.VE2.Native.Participant.Pulse