import ForShor.Extensions.VE2.Windowed.RunDefs
namespace Shor.VE2.Native.Installed
open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1
variable {P : Installed} {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)}

theorem transfer_run (sim : P.RunSim R) (agree : PulseAgreement R S Model.qs) :
    (∀ z, Cat.push (P.compactDecoder R) (recordProb (P.runState R)) z =
      Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y Model.qs)) z) ∧
    P.runLaw R S = physicalLaw R S Model.qs := by
  obtain ⟨amp, hs, hn⟩ := sim
  constructor
  · intro z
    refine Eq.trans ?_ (agree.compact z).symm
    have h := hs.projected_weight hn (fun y =>
      if proj 0 (Participant.Tape.mask R R.sched.length) y = z then 1 else 0)
    refine Eq.trans (Eq.trans ?_ h) ?_
    · simp only [Cat.push, compactDecoder, Function.comp_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : proj 0 (Participant.Tape.mask R R.sched.length) (proj 0 (P.privateMask R) x) = z
      · refine Eq.trans (if_pos hx) ?_
        rw [if_pos hx, one_mul]
      · refine Eq.trans (if_neg hx) ?_
        rw [if_neg hx, zero_mul]
    · simp only [Cat.push]
      refine tsum_congr fun y => ?_
      by_cases hy : proj 0 (Participant.Tape.mask R R.sched.length) y = z
      · refine Eq.trans ?_ (Eq.symm (if_pos hy))
        rw [if_pos hy, one_mul]
      · refine Eq.trans ?_ (Eq.symm (if_neg hy))
        rw [if_neg hy, zero_mul]
  · exact (hs.projected_law hn (Run.logicalOutcome S R.sched.length ∘
      proj 0 (Participant.Tape.mask R R.sched.length))).trans agree.logical.symm

theorem installed_recovery (P : Installed) (ws : List ℕ)
    (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
    (fit : FitsWindows ws) (eligible : CertifiedCount ws.length)
    (syn : Words.WordAccuracy Model.qs) (inputs : RunInputs ws S R)
    (supply : RunInputs ws S R → P.RunSim R) :
    RunInputs ws S R ∧ R.Slots ∧ Run.offset S R.sched.length = 4096 ∧
    P.RunSim R ∧ DistributionComparison R S Model.qs ∧
    (∀ z, Cat.push (P.compactDecoder R) (recordProb (P.runState R)) z =
      Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y Model.qs)) z) ∧
    P.runLaw R S = physicalLaw R S Model.qs ∧ HasSum (P.runLaw R S) 1 ∧
    (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
      ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map P.insertedT).sum ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (P.runLaw R S) := by
  have h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs) :=
    ⟨inputs.inst.linked.pulseLink inputs.hw fit, inputs.prep, fun i hi => (inputs.sites i hi).1, syn⟩
  have comparison := compare_physical h inputs.shared
  have sim := supply inputs
  obtain ⟨compact, law⟩ := transfer_run sim comparison.agreement
  have gates : CertifiedCount R.sched.length := by
    rw [inputs.sched]
    exact eligible
  refine ⟨inputs, inputs.inst.linked.slots, ?_, sim, comparison, compact, law, ?_, ?_, ?_,
    W1.RunNV.exists_cf, ?_⟩
  · rw [h.route.link.offset_sum, h.route.fit.1]
  · rw [law]; exact comparison.physical_mass
  · rw [law, ← inputs.sched]; exact comparison.tv.trans gates.1
  · have cost := P.retimed_run_tcount R
    rw [R.schedule_tcount inputs.hw h.route.fit, inputs.sched] at cost
    exact cost
  · intro T complete
    rw [law]
    exact gates.2.trans ((inputs.inst.slices inputs.hw fit inputs.capacity).physical_cf inputs.prep comparison T complete)
#print axioms Shor.VE2.Native.Installed.transfer_run
#print axioms Shor.VE2.Native.Installed.installed_recovery
end Shor.VE2.Native.Installed
