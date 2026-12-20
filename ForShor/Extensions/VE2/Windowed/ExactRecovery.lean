import ForShor.Extensions.VE2.Windowed.ProjectedTV

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable {P : Installed} {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)}

theorem installed_logical (h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs))
    (c : P.EntryComparison R S) :
    let ideal := W1.scLaw Model.qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne Model.qs)
    HasSum (P.runLaw R S) 1 ∧ HasSum ideal 1 ∧
    (∑' o, |P.runLaw R S o - ideal o|) / 2 ≤ comparisonCap R.sched.length ∧
    ∀ w : ℕ → ℝ, (∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) →
      |weightedSuccess (2 ^ 4096) w (P.runLaw R S) - weightedSuccess (2 ^ 4096) w ideal| ≤
        comparisonCap R.sched.length := by
  have hv : HasSum (recordProb ((Run.idealRunX S R.sched.length R.cat).eval
      (MState.init (Model.qs.ket (R.dataOne Model.qs))))) 1 := by
    rw [← Run.retained_full h.initial]
    exact Run.retained_mass h.initial _
  have cap := c.compact.trans (h.route.comparison_charge.trans (countLedger_le _))
  have hQ : 2 ^ Run.offset S R.sched.length = (2 ^ 4096 : ℕ) := by
    rw [h.route.link.offset_sum, h.route.fit.1]
  dsimp only
  rw [← Run.idealRunX_scLaw_on h.route h.initial]
  let sel := Run.logicalOutcome S R.sched.length
  refine ⟨Cat.pushTo_sum (sel ∘ P.compactDecoder R) c.raw, Cat.pushTo_sum sel hv,
    (M1.decoded_tv_le (P.compactDecoder R) sel c.raw hv).trans cap, ?_⟩
  intro w hw
  exact (logical_success_push_le (S := S) (M := R.sched.length) hQ
    (P.compactDecoder R) w hw c.raw hv).trans cap

#print axioms installed_logical

theorem recovery_of_exactEntrySim {ws : List ℕ} (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs)
    (inputs : RunInputs ws S R) (sim : P.ExactEntrySim R) :
    RunInputs ws S R ∧ R.Slots ∧ Run.offset S R.sched.length = 4096 ∧
    P.EntryComparison R S ∧ HasSum (P.runLaw R S) 1 ∧
    (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
      ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map P.insertedT).sum ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S) := by
  have h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs) :=
    ⟨inputs.inst.linked.pulseLink inputs.hw fit, inputs.prep, fun i hi => (inputs.sites i hi).1, syn⟩
  have c := installed_tv h inputs.shared sim
  obtain ⟨mass, _, tv, weighted⟩ := installed_logical h c
  have gates : CertifiedCount R.sched.length := by
    rw [inputs.sched]
    exact eligible
  refine ⟨inputs, inputs.inst.linked.slots, ?_, c, mass, ?_, ?_, W1.RunNV.exists_cf, ?_⟩
  · rw [h.route.link.offset_sum, h.route.fit.1]
  · rw [← inputs.sched]
    exact tv.trans gates.1
  · have cost := P.retimed_run_tcount R
    rw [R.schedule_tcount inputs.hw h.route.fit, inputs.sched] at cost
    exact cost
  · intro T complete
    have f := inputs.inst.slices inputs.hw fit inputs.capacity
    have floor := (cf_ideal_floor f.log2_N).trans (f.ideal_cf inputs.prep T complete)
    change 0.01328 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T)
      (W1.scLaw Model.qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne Model.qs)) at floor
    have gap := weighted (cfWeight fixture T) (fun o _ => hitWeight_mem _ _ o)
    apply gates.2.trans
    linarith only [floor, (abs_le.mp gap).1]

#print axioms recovery_of_exactEntrySim

end Shor.VE2.Native.Installed
