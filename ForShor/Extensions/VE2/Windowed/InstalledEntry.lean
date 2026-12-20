import ForShor.Extensions.VE2.Windowed.EntryDefs

namespace Shor.VE2.Native.Installed

open Words GradQFT Compose

variable (P : Installed) (R : RunLayout)
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- All components after splicing are native programs. Readout uses replay_iso. -/
theorem pulseBody_iso : Cat.Iso qs (P.run (P.retime R)).pulseBody := by
  apply Cat.fold_iso NWindow.pulseX (P.run (P.retime R)).windows
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  refine ⟨⟨Cat.program_iso _, Cat.fold_iso NComp.toX (P.window (P.retime R) i).comps ?_,
    Cat.program_iso _⟩, RunLayout.replay_iso _⟩
  intro c hc
  change c ∈ [_, _, _, _, _, _, _, _, _, _, _] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Cat.program_iso _

variable [GateSemanticsFacts qs] [MeasureClass qs]

/-- Inverse preparation preserves the law on the full raw record. -/
theorem native_cleanup (ψ : MState qs) :
    recordProb ((P.runPulses R).eval ψ) =
      recordProb ((P.run (P.retime R)).pulseBody.eval
        ((Catalyst.step (substitutePrep R.run.prep)).eval ψ)) := by
  exact Catalyst.cleanup_records (RunLayout.pulses_iso R) _

/-- Compare the two entrances through the same installed pulse body. -/
theorem native_transfer {L : PhaseProductLowerer} (hL : L.policy.Admissible)
    (H_syn : WordAccuracy qs) (hw : R.cat.width = 33) (b : qs.Basis)
    (hc : RegEncoding.toNat R.cat b = 0) :
    lawDist qs ((P.runPulses R).eval (MState.init (qs.ket b)))
      ((P.exactEntry R).eval (MState.init (qs.ket b))) / 2 ≤ prepError := by
  obtain ⟨z, hz, he⟩ := native_aligned H_syn R hw b hc
  let B := (P.run (P.retime R)).pulseBody
  let u := (Catalyst.step (substitutePrep R.run.prep)).eval (MState.init (qs.ket b))
  let v := MState.init (qs := qs) (Grad.gradState R.cat b)
  have hentry : (P.exactEntry R).eval (MState.init (qs.ket b)) = B.eval v := by
    apply congrArg B.eval
    funext r
    rw [prep_measured]
    by_cases hr : r = [] <;> simp [v, MState.init, hr, Reference.ve_p8_prep qs R.cat b hc]
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hu : HasSum (recordProb u) 1 :=
    hasSum_recordProb_eval _ (RunLayout.pulses_iso R) h0
  have hv : HasSum (recordProb v) 1 := by
    rw [show v = _ from (Catalyst.prep_init R.cat b hc).symm]
    exact hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) h0
  have iso : ∀ g ∈ [Cat.asMeasured B], g.Isom qs := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact pulseBody_iso P R
  have bound := Catalyst.aligned_runSteps iso iso hu hv hz
  simp only [runSteps, Cat.eval_asMeasured hL, sub_self, sf_mnorm_zero, zero_add] at bound
  have hd : u - z • v = MState.init (LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) -
      z • Grad.gradState R.cat b) := by
    funext r
    by_cases hr : r = [] <;> simp [u, v, Catalyst.step, MState.init, hr]
  have hm := (MGate.hasSum_recordProb_init (qs := qs)
    (LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) - z • Grad.gradState R.cat b)).tsum_eq
  unfold recordProb at hm
  rw [hd, mnorm, hm, Real.sqrt_sq (norm_nonneg _)] at bound
  rw [hentry]
  unfold lawDist
  rw [native_cleanup]
  exact bound.trans he

#print axioms pulseBody_iso
#print axioms native_cleanup
#print axioms native_transfer

end Shor.VE2.Native.Installed
