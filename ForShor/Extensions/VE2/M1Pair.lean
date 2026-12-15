import ForShor.Extensions.VE2.M1ShortLog
import ForShor.Extensions.VE2.M1Projected
import ForShor.Extensions.VE2.M1Charges
import ForShor.Extensions.VE2.LoweredWinSelected

namespace Shor.VE2.Native.M1
open W1.Lookup TreePeak

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

/-- The same selected program and prepared witness on both sides. Live
pre-erase transport and guard safety are the two explicit obligations.
`SharedScratch` is used only in constructing `PulseWindows`. -/
theorem paired (f : R.ForInstance S inst) (init : R.Prepared S qs b)
    (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) (shared : R.SharedScratch S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i))) :
    (∀ q ∈ R.allQubits, RegEncoding.bit q (flipB (qs := qs) (qAt R.data 0) b) = false) ∧
    R.PulseWindows S qs ∧
    (∀ y : Record, Cat.push (shortProject R) (recordProb (aligned R b)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y) ∧
    (lowRun R).summary = summary runDag runRoot ∧
    (lowRun R).summary = some ⟨6237, 6237, 887083⟩ ∧
    some (lowRun R).tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
    R.dataX.tcost + (lowRun R).tcount = 7949344108 := by
  have hw := RunLayout.PulseWindows.of_shared f.linked shared (f.linked.winHyp_selected phases)
  rw [shortProject_eq f.linked]
  exact ⟨init.clean_source f.linked.shape, hw,
    aligned_projected f.linked cuts guards (proj 0 (Slots.pattern 157)), roots f.linked⟩

end Shor.VE2.Native.M1
