import ForShor.Extensions.VE2.ParticipantProjection
import ForShor.Extensions.VE2.LoweredRunProjection

/-! # W04 · exact-entry record projection on the executed schedule

Schedule-general forms of `Inputs.exact_frame_records`,
`Inputs.compact_exact_records` and `Inputs.exact_projection`.  The preparation
frame is removed using only `Prepared.cat`; the projection itself is the
schedule's own mask. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Participant.Tape
open Shor.VE2.Native.Participant.Pulse

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

theorem exact_frame_records_on (hp : R.Prepared S qs b) (l : List MGateX) :
    recordProb ((Run.frame (prepGrad R.cat) l).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs l (MState.init (gradState R.cat b))) := hp.frame_records l

theorem compact_exact_records_on (hp : R.Prepared S qs b) :
    recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs
        (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))
        (MState.init (gradState R.cat b))) :=
  hp.compact_records

/-- Exact native-vs-compact record law after deleting the executed
schedule's auxiliary outcomes. -/
theorem exact_projection_on (hF : EraseFits R) {ws : List ℕ} (hl : R.LinkedOn S ws)
    (hE : NativeEraseBlock qs) (hw : R.PulseWindowsOn S qs) (hp : R.Prepared S qs b) :
    Cat.push (proj 0 (mask R R.sched.length))
        (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) =
      recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) := by
  rw [exactEntry_eval R b hp.cat, compact_exact_records_on hp]
  exact funext (pulse_fiber_on hF hl hE hw hp)

end Shor.VE2.Native.RunLayout
