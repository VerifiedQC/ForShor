import ForShor.Extensions.VE2.LoweredRunProjection
import ForShor.Extensions.VE2.ScratchReadout

/-! Selected31 specialization using VE-layout's shared-scratch transition. -/

namespace Shor.VE2.Native.RunLayout

open Compose Words
open Shor.VE2.Native.Slots (pattern)

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- Q1 supplies only its window witnesses. Layout supplies the transition
between adjacent in-range windows, independently of the readout simulation. -/
theorem PulseWindows.of_shared (hl : R.Linked S) (shared : R.SharedScratch S)
    (windows : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (pattern i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i) : R.PulseWindows S qs :=
  ⟨windows, shared.readout_next hl⟩

/-- The counted pulse body gives the compact record law on exact entry.
The bound for native entry then uses the assigned preparation and readout once. -/
theorem Inputs.selected_pulses (h : R.Inputs S inst qs b) (hE : NativeEraseBlock qs)
    (shared : R.SharedScratch S)
    (windows : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (pattern i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i)
    {ε : ℕ → ℝ} (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    Cat.push (proj 0 (pattern 157)) (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) =
      recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) ∧
    (∑' y, |Cat.push (proj 0 (pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) +
        (assignedPair R.run : ℝ) := by
  have hw := PulseWindows.of_shared h.instanceFit.linked shared windows
  exact ⟨h.exact_projection hE hw, h.pulse_lifetime hE hw body⟩

end Shor.VE2.Native.RunLayout
