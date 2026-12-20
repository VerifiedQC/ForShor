import ForShor.Extensions.VE2.Windowed.TVDefs

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable {P : Installed} {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)}

theorem installed_mass (P : Installed)
    (h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs)) :
    HasSum (recordProb (P.runState R)) 1 ∧ HasSum (recordProb (P.exactState R)) 1 := by
  have h0 : HasSum (recordProb (tvInput R)) 1 := by
    rw [tvInput]
    have hinit := MGate.hasSum_recordProb_init (qs := Model.qs) (Model.qs.ket (R.dataOne Model.qs))
    rw [ket_norm_one Model.qs (R.dataOne Model.qs), one_pow] at hinit
    exact hinit
  let B := (P.run (P.retime R)).pulseBody
  have keep {ψ : MState Model.qs} (hm : HasSum (recordProb ψ) 1) :
      HasSum (recordProb (B.eval ψ)) 1 := by
    rw [← Cat.eval_asMeasured (S 0).L_adm]
    exact hasSum_recordProb_eval _ (P.pulseBody_iso R) hm
  constructor
  · unfold runState
    rw [P.native_cleanup R]
    exact keep (hasSum_recordProb_eval _ (RunLayout.pulses_iso R) h0)
  · change HasSum (recordProb (B.eval (R.run.prep.toX.eval (tvInput R)))) 1
    have prep : R.run.prep.toX.eval (tvInput R) =
        (Catalyst.step (Grad.prepGrad R.cat)).eval (tvInput R) :=
      funext (Words.prep_measured R (tvInput R))
    rw [prep]
    exact keep (hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) h0)

theorem installed_projection (h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs))
    (shared : R.SharedScratch S) (sim : P.ExactEntrySim R) :
    ∀ z, Cat.push (P.compactDecoder R) (recordProb (P.exactState R)) z =
      recordProb ((R.compactExactPulses S).eval (tvInput R)) z := by
  obtain ⟨amp, hs, hn⟩ := sim
  have windows := LinkedOn.pulseWindowsOn_proved h.route.fixed h.route.link h.route.fit
    shared h.phases
  have erase := Participant.Tape.eraseFits_of_fits h.route.fixed h.route.fit
  have projection := exact_projection_on erase h.route.link (nativeEraseBlock_proof Model.qs)
    windows h.initial
  intro z
  refine Eq.trans ?_ (congrFun projection z)
  have hw := hs.projected_weight hn (fun y =>
    if proj 0 (Participant.Tape.mask R R.sched.length) y = z then 1 else 0)
  refine Eq.trans (Eq.trans ?_ hw) ?_
  · simp only [Cat.push, compactDecoder, Function.comp_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : proj 0 (Participant.Tape.mask R R.sched.length) (proj 0 (P.privateMask R) x) = z
    · refine Eq.trans (ite_eq_left hx) ?_
      rw [ite_eq_left hx, one_mul]
    · refine Eq.trans (ite_eq_right hx) ?_
      rw [ite_eq_right hx, zero_mul]
  · simp only [Cat.push, tvInput]
    refine tsum_congr fun y => ?_
    by_cases hy : proj 0 (Participant.Tape.mask R R.sched.length) y = z
    · refine Eq.trans ?_ (Eq.symm (ite_eq_left hy))
      rw [ite_eq_left hy, one_mul]
    · refine Eq.trans ?_ (Eq.symm (ite_eq_right hy))
      rw [ite_eq_right hy, zero_mul]

theorem feedback_tv (h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs)) :
    lawDist Model.qs ((R.compactExactPulses S).eval (tvInput R))
      ((Run.idealRunX S R.sched.length R.cat).eval (tvInput R)) / 2 ≤ feedbackCharge R S := by
  have steps : ∀ i < R.sched.length, (S i).WinStepClaim Model.qs := by
    intro i hi
    obtain ⟨u⟩ := (h.route.link.window i hi).signed
    exact (S i).winStepCertified Model.qs u
  simpa only [tvInput, feedbackCharge, sum_roundEps] using
    h.compact_exact_lifetime (h.body steps)

/-- Cat.push_triangle with Installed.native_transfer and feedback_tv. -/
theorem installed_tv (h : R.ComparisonInputs S Model.qs (R.dataOne Model.qs))
    (shared : R.SharedScratch S) (sim : P.ExactEntrySim R) : P.EntryComparison R S := by
  obtain ⟨hu, hv⟩ := installed_mass P h
  have projection := installed_projection h shared sim
  have hd : HasSum (recordProb ((Run.idealRunX S R.sched.length R.cat).eval
      (tvInput R))) 1 := by
    rw [tvInput, ← Run.retained_full h.initial]
    exact Run.retained_mass h.initial _
  have transfer := P.native_transfer R (S 0).L_adm h.synthesis h.route.fixed.cat
    (R.dataOne Model.qs) h.initial.cat
  have single : P.projectedTV R S ≤ feedbackCharge R S + prepError :=
    (Cat.push_triangle (P.compactDecoder R) hu hv h.compact_exact_mass
      (funext projection) hd).trans (add_le_add (feedback_tv h) transfer)
  have pair : prepError ≤ (assignedPair R.run : ℝ) := by
    rw [R.assignedPair_eq h.route.fixed.cat]
    have hp := (Rat.cast_lt (K := ℝ)).mpr intrinsic_pair_bounds.1
    exact prepError_le.trans (le_trans (by norm_num) hp.le)
  exact ⟨hu, hv, projection, single, single.trans (add_le_add le_rfl pair)⟩

#print axioms installed_mass
#print axioms installed_projection
#print axioms feedback_tv
#print axioms installed_tv

end Shor.VE2.Native.Installed
