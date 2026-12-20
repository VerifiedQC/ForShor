import ForShor.Extensions.VE2.ParticipantScratch
import ForShor.Extensions.VE2.ParticipantExactProjection

/-! # W04 · exact projection from local window witnesses

The full-run simulation and exact record projection need only the local
`WinHyp` family, shared scratch, `NativeEraseBlock`, `EraseFits`, and the
prepared state.  `PulseWindowsOn` is assembled by `PulseWindowsOn.of_shared`. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Participant.Tape
open Shor.VE2.Native.Participant.Pulse

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

theorem exact_projection_of_windows (hw : R.FixedHardware) (hF : EraseFits R)
    {ws : List ℕ} (hl : R.LinkedOn S ws) (shared : R.SharedScratch S)
    (windows : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (mask R i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i)
    (hE : NativeEraseBlock qs) (hp : R.Prepared S qs b) :
    Cat.push (proj 0 (mask R R.sched.length))
        (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) =
      recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) :=
  exact_projection_on hF hl hE (PulseWindowsOn.of_shared hw hl shared windows) hp

end Shor.VE2.Native.RunLayout