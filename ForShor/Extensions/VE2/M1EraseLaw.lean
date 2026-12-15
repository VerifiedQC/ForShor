import ForShor.Extensions.VE2.IFLookupPrefix
import ForShor.Extensions.VE2.M1ShortLog

set_option warningAsError true

namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {qs : QSemantics.{0}}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

/-- The two inputs to `paired`, on every actual synthesized prefix. -/
theorem eraseCuts (h : R.Linked S) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i)
    (hp : R.Prepared S qs b) :
    (∀ i < R.sched.length, AtErase R S qs b i) ∧
    (∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i))) :=
  ⟨fun i hi => (IFLookup.at_erase h phases hp i hi).1, fun i hi => (IFLookup.at_erase h phases hp i hi).2⟩

/-- Push forward along the two corresponding record decoders. -/
theorem eraseLaw (h : R.Linked S) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i)
    (hp : R.Prepared S qs b) (y : Record) :
    Cat.push (shortProject R) (recordProb (aligned R b)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y := by
  obtain ⟨cuts, guards⟩ := eraseCuts h phases hp
  rw [shortProject_eq h]
  exact aligned_projected h cuts guards (proj 0 (Slots.pattern 157)) y

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.eraseCuts
#print axioms Shor.VE2.Native.M1.eraseLaw
