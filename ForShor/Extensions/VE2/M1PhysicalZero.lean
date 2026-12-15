import ForShor.Extensions.VE2.M1Canonical
import ForShor.Extensions.VE2.M1Physical

namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- A distribution on genuinely shortened records. The decoder consumes those
physical records, including the earlier flag bits, without access to a virtual log. -/
theorem physical_zero (h : R.Inputs S inst qs (R.dataOne qs)) :
    let u := shortState R (fromZero R qs)
    let v := R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs)))
    HasSum (recordProb u) 1 ∧
    (∀ y, Cat.push (shortDecoder R) (recordProb u) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb v) y) ∧
    lawSel (Run.logicalOutcome S 157 ∘ shortDecoder R) u =
      lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157)) v := by
  have cuts := IFLookup.at_erase h.instanceFit.linked h.phases h.initial
  obtain ⟨mass, grouped⟩ := physical_law h (fun i hi => (cuts i hi).1)
  unfold physicalRun at mass grouped
  rw [aligned_dataOne] at mass grouped
  exact ⟨mass, grouped, (native_logical_eq h mass.summable grouped).1⟩

end Shor.VE2.Native.M1
