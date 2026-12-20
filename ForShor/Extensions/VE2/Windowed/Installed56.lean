import ForShor.Extensions.VE2.Windowed.InstallDefs

namespace Shor.VE2.Native.Installed
open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose
open GeneralLeaf.Rec56.Dynamic.Lease

variable (d : Parts56) {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)}

theorem exactCuts56 {i : ℕ} (hw : R.FixedHardware) (hm : R.MatchWindow i (S i))
    (first : CutTerms (d.u1 i) (R.site1 i) (exactRefAt R i 1))
    (legs : ∀ r, Context56 d R S i r)
    (fifth : CutTerms (d.u5 i) (R.site5 i) (exactRefAt R i 9)) :
    (d.install R).ExactCuts R i := by
  intro j p g cut
  cases cut with
  | first => exact first
  | fifth => exact fifth
  | second =>
    refine physical56_context_cut (P := d.install R) (i := i) (before := d.before i)
      (extras := d.extras i) (after := d.after i) hw rfl ?_
    intro r
    let c := legs r
    let v := fun t => RunLayout.read2 (S i) (c.b t)
    let x := fun t => GeneralLeaf.Rec56.Dynamic.padded (v t).1
    let z := fun t => GeneralLeaf.Rec56.Dynamic.padded (v t).2
    let k := fun t => RegEncoding.toNat R.cat (c.b t)
    refine ⟨c.n, c.a, fun t => phase56 (x t) (z t) (k t), c.b,
      fun t => output56 (x t) (z t) (k t), c.positive, c.enter, c.clean, ?_, c.leave⟩
    intro t ht
    have hz := c.clean t ht
    dsimp only [k]
    rw [← gathered56_cat hw hm hz]
    exact middle56_actual hw hm hz

theorem recovery56 {ws : List ℕ} (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs)
    (inputs : RunInputs ws S R)
    (first : ∀ i < R.sched.length, CutTerms (d.u1 i) (R.site1 i) (exactRefAt R i 1))
    (legs : ∀ i < R.sched.length, ∀ r, Context56 d R S i r)
    (fifth : ∀ i < R.sched.length, CutTerms (d.u5 i) (R.site5 i) (exactRefAt R i 9))
    (shared : ∀ i < R.sched.length, (d.install R).ExactShared R i)
    (replay : ∀ i < R.sched.length, (d.install R).ExactReplay R i) :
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
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S) := by
  have cuts : ∀ i < R.sched.length, (d.install R).ExactCuts R i := fun i hi =>
    exactCuts56 d (S := S) inputs.hw (inputs.inst.linked.window i hi)
      (first i hi) (legs i hi) (fifth i hi)
  have price : (d.install R).insertedT = fun i =>
      (d.u1 i).tcost + ((d.before i).tcost + (physical56 R (d.extras i)).tcost +
        (d.after i).tcost) + (d.u5 i).tcost := by
    funext i
    have ledger := physical56_context_ledger (P := d.install R) (R := R) (i := i)
      (before := d.before i) (extras := d.extras i) (after := d.after i) rfl
    unfold insertedT
    rw [ledger.1]
    rfl
  have result := recovery_of_exactCuts fit eligible syn inputs cuts shared replay
  rw [price] at result
  exact result

#print axioms exactCuts56
#print axioms recovery56

end Shor.VE2.Native.Installed
