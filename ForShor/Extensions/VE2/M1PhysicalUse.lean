import ForShor.Extensions.VE2.M1PhysicalZero

namespace Shor.VE2.Native.M1
open W1.F0

/-- Consumer test: the zero-input tape, read through the chronological
decoder, supplies both the mass and the regrouping premises of VE-readout. -/
theorem tape_consumer {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] (h : R.Inputs S inst qs (R.dataOne qs)) :
    let u : MState qs := fun y => execute R y qs
    HasSum (recordProb u) 1 ∧
    (∀ y, Cat.push (shortDecoder R) (recordProb u) y = Cat.push (proj 0 (Slots.pattern 157))
      (recordProb (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))) y) ∧
    ∀ w : ℕ → ℝ, weightedSuccess (2 ^ 4096) w (lawSel (Run.logicalOutcome S 157 ∘ shortDecoder R) u) =
      R.succNative S (R.dataOne qs) (proj 0 (Slots.pattern 157)) w := by
  have e : (fun y => execute R y qs) = shortState R (fromZero R qs) := by
    rw [← aligned_dataOne]
    exact funext fun y => execute_eq R y
  obtain ⟨mass, push, _⟩ := physical_zero h
  dsimp only
  rw [e]
  exact ⟨mass, push, (native_logical_eq h mass.summable push).2⟩

end Shor.VE2.Native.M1
