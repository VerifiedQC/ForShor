import ForShor.Extensions.VE2.Windowed.InstalledEntry
import ForShor.Extensions.VE2.Windowed.RunTransfer

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable (P : Installed) (R : RunLayout) (S : ℕ → Setup (referencePrecision ℓe))

noncomputable def tvInput : MState Model.qs :=
  MState.init (Model.qs.ket (R.dataOne Model.qs))

noncomputable def exactState : MState Model.qs :=
  (P.exactEntry R).eval (tvInput R)

def ExactEntrySim : Prop :=
  ∃ amp, Sim 0 (P.privateMask R) amp (P.exactState R) (R.exactEntry.eval (tvInput R)) ∧
    FiberNorm 0 (P.privateMask R) amp

noncomputable def feedbackCharge : ℝ :=
  (∑ i ∈ Finset.range R.sched.length, roundCharge S i) + (assignedReadout R.run : ℝ)

noncomputable def projectedTV : ℝ :=
  (∑' z, |Cat.push (P.compactDecoder R) (recordProb (P.runState R)) z -
    recordProb ((Run.idealRunX S R.sched.length R.cat).eval (tvInput R)) z|) / 2

structure EntryComparison : Prop where
  raw : HasSum (recordProb (P.runState R)) 1
  exactRaw : HasSum (recordProb (P.exactState R)) 1
  projection : ∀ z, Cat.push (P.compactDecoder R) (recordProb (P.exactState R)) z =
    recordProb ((R.compactExactPulses S).eval (tvInput R)) z
  single : P.projectedTV R S ≤ feedbackCharge R S + prepError
  compact : P.projectedTV R S ≤ R.comparisonCharge S

end Shor.VE2.Native.Installed
