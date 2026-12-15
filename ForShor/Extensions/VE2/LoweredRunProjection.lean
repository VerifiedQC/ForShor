import ForShor.Extensions.VE2.LoweredRunSim
import ForShor.Extensions.VE2.NativeCompact
import ForShor.Extensions.VE2.LoweredRunT

/-! Q1 selected31: exact record projection and the single lifetime comparison. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Slots (pattern)

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- The fiber premise of `Inputs.projected_lifetime`, for all compact records,
including those of the wrong length. Only the projection is specialized to 157. -/
theorem Inputs.pulse_fiber (h : R.Inputs S inst qs b) (hE : NativeEraseBlock qs)
    (hw : R.PulseWindows S qs) (y : Record) :
    (∑' x : Record, if proj 0 (pattern 157) x = y then
      recordProb (R.run.pulseBody.eval (MState.init (gradState (qs := qs) R.cat b))) x else 0) =
    recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
      R.sched.length (Run.pre S false)) (MState.init (gradState R.cat b))) y := by
  obtain ⟨_, hs, hn⟩ := pulse_run_sim hE hw h.instanceFit.linked h.initial
  have hl : R.sched.length = 157 := by rw [h.instanceFit.linked.shape.sched, sched31_length]
  rw [← hl]
  exact hs.projected_prob hn y

/-- Native and compact *exact-entry* record laws agree after deleting AND slots.
The compact inverse preparation is removed only at the record-law level. -/
theorem Inputs.exact_projection (h : R.Inputs S inst qs b) (hE : NativeEraseBlock qs)
    (hw : R.PulseWindows S qs) :
    Cat.push (proj 0 (pattern 157)) (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) =
      recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) := by
  rw [exactEntry_eval R b h.initial.cat, h.compact_exact_records]
  exact funext (h.pulse_fiber hE hw)

/-- Apply VE-cat's lifetime comparison once: both feedback and preparation
are already accounted for in its two assigned charges. -/
theorem Inputs.pulse_lifetime (h : R.Inputs S inst qs b) (hE : NativeEraseBlock qs)
    (hw : R.PulseWindows S qs)
    {ε : ℕ → ℝ} (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    (∑' y, |Cat.push (proj 0 (pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) +
        (assignedPair R.run : ℝ) :=
  h.projected_lifetime (proj 0 (pattern 157)) (h.pulse_fiber hE hw) body

end Shor.VE2.Native.RunLayout
