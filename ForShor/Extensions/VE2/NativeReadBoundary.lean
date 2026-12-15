import ForShor.Extensions.VE2.LoweredWinLinked
import ForShor.Extensions.VE2.ScratchReadout

namespace Shor.VE2.Native
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

/-- Current scratch survives the *actual* compact pulse readout, including
the final window. No constraint on the next setup, data or work. -/
theorem readout_current (h : R.Linked S) (hi : i < R.sched.length) (Φ : MState qs)
    (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∀ y, R.Boundary qs S i ((Words.pulseWindow (Run.pos S R.sched.length) (Run.addr S i)
      (Run.offset S i) (Run.addr S i).width).eval Φ y) :=
  h.pulse_preserves hi _ _ Φ hb

/-- A change of private wires is a separate layout obligation. This form
matches `PulseWindows.next`; there is no obligation at i+1 = M. -/
theorem readout_transition (h : R.Linked S) (shared : R.SharedScratch S)
    (i : ℕ) (hi : i + 1 < R.sched.length) (Φ : MState qs) (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∀ y, R.Boundary qs S (i+1) ((Words.pulseWindow (Run.pos S R.sched.length) (Run.addr S i)
      (Run.offset S i) (Run.addr S i).width).eval Φ y) :=
  fun y => shared.boundary_next i hi _ (readout_current h (by omega) Φ hb y)

#print axioms readout_current
#print axioms readout_transition
end Shor.VE2.Native
