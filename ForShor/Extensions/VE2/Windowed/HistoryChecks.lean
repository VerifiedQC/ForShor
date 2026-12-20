import ForShor.Extensions.VE2.Windowed.MaskRead
import ForShor.Extensions.VE2.Windowed.History

namespace Shor.VE2.Native.HistoryChecks

-- One earlier public bit, two private inserts, the public pair, one private insert.
private def raw := [true, true, false, false, true, false]
private def visible := proj 0 [false, true, true, false, false, true] raw

theorem block_transport :
    slotBlock 3 2 raw = slotBlock 1 2 visible ∧
    slotBlock 1 2 visible = [false, true] := by
  constructor
  · exact Installed.shared_block [false, true, true] [true] raw 2
  · decide

theorem bit_transport :
    raw.getD 3 false = visible.getD 1 false ∧
    raw.getD 4 false = visible.getD 2 false ∧
    visible.getD 1 false = false ∧ visible.getD 2 false = true ∧
    raw.getD 1 false ≠ visible.getD 1 false ∧
    raw.getD 2 false ≠ visible.getD 2 false := by
  refine ⟨?_, ?_, ?_⟩
  · exact Installed.shared_read [false, true, true] [true] raw (j := 0) (w := 2) (by decide)
  · exact Installed.shared_read [false, true, true] [true] raw (j := 1) (w := 2) (by decide)
  · decide

#print axioms block_transport
#print axioms bit_transport
#print axioms Sim.measureLowLow
#print axioms Sim.mapHistory
#print axioms retimedFlag_getD
#print axioms Sim.retimedFlagFF

end Shor.VE2.Native.HistoryChecks
