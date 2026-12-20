import ForShor.Extensions.VE2.Windowed.ExactPrefix
import ForShor.Extensions.VE2.Windowed.ExactRecovery
import ForShor.Extensions.VE2.Windowed.MaskJoin

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable {P : Installed} {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)}

theorem recovery_of_exactCuts {ws : List ℕ} (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs)
    (inputs : RunInputs ws S R)
    (cuts : ∀ i < R.sched.length, P.ExactCuts R i)
    (shared : ∀ i < R.sched.length, P.ExactShared R i)
    (replay : ∀ i < R.sched.length, P.ExactReplay R i) :
    Participant.Tape.EraseFits R ∧
    P.privateMask R = P.spliceMask R R.sched.length ∧
    RunInputs ws S R ∧ R.Slots ∧ Run.offset S R.sched.length = 4096 ∧
    P.EntryComparison R S ∧ HasSum (P.runLaw R S) 1 ∧
    (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
      ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map P.insertedT).sum ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S) := by
  have schedFit : FitsWindows R.sched := by
    rw [inputs.sched]
    exact fit
  have eraseFit := Participant.Tape.eraseFits_of_fits (R := R) inputs.hw schedFit
  have sim := exactEntrySim_of_components cuts shared replay
  exact ⟨eraseFit, P.privateMask_eq_spliceMask R eraseFit,
    recovery_of_exactEntrySim fit eligible syn inputs sim⟩

#print axioms recovery_of_exactCuts

end Shor.VE2.Native.Installed
