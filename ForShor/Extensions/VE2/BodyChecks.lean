import ForShor.Extensions.VE2.SameRun
import ForShor.Extensions.VE2.WordLift
import ForShor.Extensions.VE2.NativeBody

open Shor Shor.W1 Shor.VE2 Shor.VE2.GradQFT Shor.Model Shor.Model.QuantumLib
namespace Shor.VE2.Native.LayoutNV
open W1.F0 RunLayout M1 Shor.Reference W1.RunENV Words

/-- Numerical evidence is still an explicit input. The measured law and the
source-model accounting refer to exactly the same installed layout. -/
theorem run_of_word_bounds (ws : List ℕ) (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length)
    (hnum : ∀ k : ℕ, 4 ≤ k → k ≤ 33 →
      let E : CSquare 2 := sf_ex ((entry k).phasePi : ℝ) • denote 1 (actualWord 0 k) -
        phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k))
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖E i j‖ ^ 2) ≤ ((entry k).error : ℝ)) :
    ∃ (S : ℕ → VE2.Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      HasSum (physicalLaw R S Model.qs) 1 ∧
      (∑' o, |physicalLaw R S Model.qs o -
        W1.scLaw Model.qs (Run.addr S) (Run.idealG S) ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
      R.run.tcount = scheduleT ws ∧ R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
        0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (physicalLaw R S Model.qs) := by
  obtain ⟨S, R, hw, inst, sched, _, tables, _, _, _, _, _, _, _, _, mass, tv, price, peak, _, _, cf, success⟩ :=
    installed_same_run ws fit eligible (wordAccuracy_of_frobenius hnum)
  exact ⟨S, R, hw, inst, sched, tables, mass, tv, price, peak, cf, success⟩

end Shor.VE2.Native.LayoutNV
