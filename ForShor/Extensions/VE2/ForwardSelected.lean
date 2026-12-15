import ForShor.Extensions.VE2.NativeU4
import ForShor.Extensions.VE2.ForwardSlots

namespace Shor.VE2.Native.Forward

/-- Forward temporary-AND eligibility of the counted run, given actual clean
leases. The signed body law is instantiated by the approved native Q1e proof. -/
theorem selected {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {R : RunLayout} (h : R.Shape) (slots : R.Slots)
    (φ : qs.State) (e : ∀ i < R.sched.length,
      Entries R i (R.sched.getD i 0) (start R i (MState.init φ))) :
    run R.run (MState.init φ) :=
  routed h slots (sf_NativeU4Spec qs) φ e

end Shor.VE2.Native.Forward

#check @Shor.VE2.Native.Forward.selected
#print axioms Shor.VE2.Native.Forward.selected
