import ForShor.Extensions.VE2.LayoutWitness
import ForShor.Extensions.VE2.ParticipantRun

/-! # W04 · exact source-tariff prices for concrete changed schedules

These are the fixed-hardware source charges only.  They are not physical
recovery, error, or optimality claims. -/

namespace Shor.VE2.Native.Participant.Resources

open Shor.VE2.Native
open Shor.VE2.Native.LayoutNV

def shortFirst : List ℕ := 25 :: (List.replicate 15 27 ++ List.replicate 141 26)
def changedCount : List ℕ := List.replicate 256 16

set_option maxRecDepth 100000 in
theorem shortFirst_fits : FitsWindows shortFirst := by
  unfold FitsWindows shortFirst
  decide +kernel

set_option maxRecDepth 100000 in
theorem changedCount_fits : FitsWindows changedCount := by
  unfold FitsWindows changedCount
  decide +kernel

set_option maxRecDepth 100000 in
theorem shortFirst_tcount (R : RunLayout) (hw : R.FixedHardware) :
    (Participant.select R shortFirst).run.tcount = 7950409068 := by
  have h := (Participant.resources R hw shortFirst shortFirst_fits).2.2.2.1
  rwa [show scheduleT shortFirst = 7950409068 by decide +kernel] at h

theorem shortFirst_peak (R : RunLayout) (hw : R.FixedHardware) :
    (Participant.select R shortFirst).run.summary = some ⟨6237, 6237, 887083⟩ :=
  (Participant.resources R hw shortFirst shortFirst_fits).2.2.2.2

set_option maxRecDepth 100000 in
theorem changedCount_tcount (R : RunLayout) (hw : R.FixedHardware) :
    (Participant.select R changedCount).run.tcount = 12353119284 := by
  have h := (Participant.resources R hw changedCount changedCount_fits).2.2.2.1
  rwa [show scheduleT changedCount = 12353119284 by decide +kernel] at h

theorem changedCount_peak (R : RunLayout) (hw : R.FixedHardware) :
    (Participant.select R changedCount).run.summary = some ⟨6237, 6237, 887083⟩ :=
  (Participant.resources R hw changedCount changedCount_fits).2.2.2.2

end Shor.VE2.Native.Participant.Resources