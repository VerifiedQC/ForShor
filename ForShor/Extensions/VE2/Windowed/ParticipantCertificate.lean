import ForShor.Extensions.VE2.Windowed.ComponentRun
import ForShor.Extensions.VE2.Windowed.WindowedSubmission

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1

theorem recovery_of_componentCuts (P : Installed) (ws : List ℕ)
    (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
    (fit : FitsWindows ws) (eligible : CertifiedCount ws.length)
    (syn : Words.WordAccuracy Model.qs) (inputs : RunInputs ws S R)
    (cuts : ∀ i < R.sched.length, P.ComponentCuts R i)
    (shared : ∀ i < R.sched.length, P.SharedComponents R i)
    (replay : ∀ i < R.sched.length, P.ReplayStep R i) :
    Participant.Tape.EraseFits R ∧
    P.privateMask R = P.spliceMask R R.sched.length ∧
    P.compactDecoder R = (proj 0 (Participant.Tape.mask R R.sched.length) ∘
      proj 0 (P.spliceMask R R.sched.length)) ∧
    P.RunSim R ∧
    (∀ z, Cat.push (P.compactDecoder R) (recordProb (P.runState R)) z =
      Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y Model.qs)) z) ∧
    (∑' z, |Cat.push (P.compactDecoder R) (recordProb (P.runState R)) z -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval
        (MState.init (Model.qs.ket (R.dataOne Model.qs)))) z|) / 2 ≤ R.comparisonCharge S ∧
    P.runLaw R S = physicalLaw R S Model.qs ∧ HasSum (P.runLaw R S) 1 ∧
    (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
      ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map P.insertedT).sum ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S) := by
  exact recovery_of_windowTransform P ws S R fit eligible syn inputs
    (fun i hi => windowTransform_of_components (cuts i hi) (shared i hi) (replay i hi))

end Shor.VE2.Native.Installed

#print axioms Shor.VE2.Native.Installed.recovery_of_componentCuts
