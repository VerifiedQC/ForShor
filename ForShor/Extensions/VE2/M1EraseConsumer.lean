/- UNCOMPILED candidate. Not executed. Names taken from inputs/M1EraseLaw.lean.
   Requires M1EraseLaw.lean staged as ForShor/Extensions/VE2/M1EraseLaw.lean (hash 136d1d…).
   No new axioms; V9Physical untouched. -/
import ForShor.Extensions.VE2.M1EraseLaw
-- Add ONLY if refutation C3 in CHECKS.md shows M1EraseLaw's own imports are insufficient:
-- import ForShor.Extensions.VE2.M1Projected

set_option warningAsError true

namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {qs : QSemantics.{0}}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

/- Refutation-first sketch (check these FAIL before trusting the positive ones):
   R1. `example (h) (phases) (hp) : (∀ i < R.sched.length, AtErase R S qs b i) := eraseCuts h phases hp`
       must fail (conjunction, not component).
   R2. `eraseLaw h phases hp` without `y` must be a function, not an equation.
   R3. Passing `cuts.2` where `cuts.1` is expected must fail with a type mismatch. -/

/-- Explicit split consumer: takes the two `paired` inputs as separate hypotheses.
    Same body as `eraseLaw` after its `obtain`, reusing `shortProject_eq` and `aligned_projected`. -/
theorem eraseLaw_of_split (h : R.Linked S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)))
    (y : Record) :
    Cat.push (shortProject R) (recordProb (aligned R b)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y := by
  rw [shortProject_eq h]
  exact aligned_projected h cuts guards (proj 0 (Slots.pattern 157)) y

/-- Consumer wiring: the supplier's `eraseCuts` feeds the split consumer; result is `eraseLaw`'s statement. -/
theorem eraseLaw_via_split (h : R.Linked S) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i)
    (hp : R.Prepared S qs b) (y : Record) :
    Cat.push (shortProject R) (recordProb (aligned R b)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y :=
  eraseLaw_of_split h (eraseCuts h phases hp).1 (eraseCuts h phases hp).2 y

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.eraseLaw_of_split
#print axioms Shor.VE2.Native.M1.eraseLaw_via_split
