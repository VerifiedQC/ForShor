import ForShor.Extensions.VE2.M1Entrance
import ForShor.Extensions.VE2.M1Live

namespace Shor.VE2.Native.M1
open Forward.Pulse

theorem live_from_prepared {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] [GateSemanticsFacts qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
    {b : qs.Basis} (h : R.Linked S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i < R.sched.length) :
    Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (lowWindow R i) (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (R.window i) (incoming R b i)) ∧
    Z (idle R) (beforeErase (R.window i) (incoming R b i)) := by
  obtain ⟨hl,hz⟩ := incoming_clean h phases hp i hi.le
  exact live h hi (phases i hi) hl hz

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.live_from_prepared
