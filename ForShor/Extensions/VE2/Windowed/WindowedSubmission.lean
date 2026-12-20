import ForShor.Extensions.VE2.Windowed.RunTransfer
import ForShor.Extensions.VE2.Windowed.FoldRun
import ForShor.Extensions.VE2.Windowed.MaskJoin

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1

/-- Conditional certificate for the same retimed execution at every stage. -/
theorem recovery_of_windowTransform (P : Installed) (ws : List ℕ)
    (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
    (fit : FitsWindows ws) (eligible : CertifiedCount ws.length)
    (syn : Words.WordAccuracy Model.qs) (inputs : RunInputs ws S R)
    (steps : ∀ i < R.sched.length, P.WindowTransform R i) :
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
  have schedFit : FitsWindows R.sched := by
    rw [inputs.sched]
    exact fit
  have eraseFit := Participant.Tape.eraseFits_of_fits (R := R) inputs.hw schedFit
  have maskEq := P.privateMask_eq_spliceMask R eraseFit
  have sim := P.runSim_of_windowTransform R steps
  obtain ⟨_, _, _, _, comparison, compact, rest⟩ :=
    P.installed_recovery ws S R fit eligible syn inputs (fun _ => sim)
  refine ⟨eraseFit, maskEq, ?_, sim, compact, ?_, rest⟩
  · unfold compactDecoder
    rw [maskEq]
  · rw [funext compact]
    exact comparison.compact

end Shor.VE2.Native.Installed

#print axioms Shor.VE2.Native.Installed.recovery_of_windowTransform
