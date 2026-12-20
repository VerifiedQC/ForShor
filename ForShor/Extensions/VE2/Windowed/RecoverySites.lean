import ForShor.Extensions.VE2.Windowed.Installed56
import ForShor.Extensions.VE2.Windowed.SharedRun
import ForShor.Extensions.VE2.Windowed.FeedbackReplay
import ForShor.Extensions.VE2.M1InstalledMass

namespace Shor.VE2.Native.Installed
open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose
open GeneralLeaf.Rec56.Dynamic.Lease

def Recovery56Result (ws : List ℕ) (S : ℕ → Setup (referencePrecision ℓe))
    (R : RunLayout) (d : Parts56) : Prop :=
    let P := d.install R
    Participant.Tape.EraseFits R ∧
    P.privateMask R = P.spliceMask R R.sched.length ∧
    RunInputs ws S R ∧ R.Slots ∧ Run.offset S R.sched.length = 4096 ∧
    P.EntryComparison R S ∧ HasSum (P.runLaw R S) 1 ∧
    (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
      ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map fun i =>
        (d.u1 i).tcost + ((d.before i).tcost + (physical56 R (d.extras i)).tcost +
          (d.after i).tcost) + (d.u5 i).tcost).sum ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S)

theorem recovery56_of_sites (d : Parts56) {R : RunLayout}
    {S : ℕ → Setup (referencePrecision ℓe)} {ws : List ℕ} (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs)
    (inputs : RunInputs ws S R)
    (first : ∀ i < R.sched.length, CutTerms (d.u1 i) (R.site1 i) (exactRefAt R i 1))
    (legs : ∀ i < R.sched.length, ∀ r, Context56 d R S i r)
    (fifth : ∀ i < R.sched.length, CutTerms (d.u5 i) (R.site5 i) (exactRefAt R i 9)) :
    Recovery56Result ws S R d := by
  have schedFit : FitsWindows R.sched := by rw [inputs.sched]; exact fit
  have eraseFit := Participant.Tape.eraseFits_of_fits (R := R) inputs.hw schedFit
  have slots := inputs.inst.linked.slots
  exact recovery56 d fit eligible syn inputs first legs fifth
    (fun i hi => exactShared (d.install R) R i eraseFit slots hi)
    (fun _ hi => exactReplay_of_slots (d.install R) inputs.hw slots schedFit hi)

#print axioms recovery56_of_sites

theorem exists_recovery56_of_sites {ws : List ℕ} (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      RunInputs ws S R ∧ ∀ d : Parts56,
      (∀ i < R.sched.length, CutTerms (d.u1 i) (R.site1 i) (exactRefAt R i 1)) →
      (∀ i < R.sched.length, ∀ r, Context56 d R S i r) →
      (∀ i < R.sched.length, CutTerms (d.u5 i) (R.site5 i) (exactRefAt R i 9)) →
      Recovery56Result ws S R d := by
  obtain ⟨S, R, hw, fin, hs, table, sites, prep, shared, cap⟩ := installed_shared_on ws fit
  have inputs : RunInputs ws S R := ⟨hw, fin, hs, table, sites, prep, shared, cap⟩
  exact ⟨S, R, inputs, fun d => recovery56_of_sites d fit eligible syn inputs⟩

#print axioms exists_recovery56_of_sites

end Shor.VE2.Native.Installed
