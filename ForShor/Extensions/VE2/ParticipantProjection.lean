import ForShor.Extensions.VE2.ParticipantRunSim

/-! # W04 · exact record projection on the executed schedule

The schedule-general form of `Inputs.pulse_fiber`: after deleting the
executed schedule's auxiliary outcomes, the raw native pulse body's record
law is the compact pulse-round law.  No fixed window count or `sched31`
appears. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Participant.Tape
open Shor.VE2.Native.Participant.Pulse

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

theorem pulse_fiber_on (hF : EraseFits R) {ws : List ℕ} (hl : R.LinkedOn S ws)
    (hE : NativeEraseBlock qs) (hw : R.PulseWindowsOn S qs) (hp : R.Prepared S qs b)
    (y : Record) :
    (∑' x : Record, if proj 0 (mask R R.sched.length) x = y then
      recordProb (R.run.pulseBody.eval (MState.init (gradState (qs := qs) R.cat b))) x else 0) =
    recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
      R.sched.length (Run.pre S false)) (MState.init (gradState R.cat b))) y := by
  obtain ⟨_, hs, hn⟩ := pulse_run_sim_on hE hw hF hl hp
  exact hs.projected_prob hn y

end Shor.VE2.Native.RunLayout