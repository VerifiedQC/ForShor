import ForShor.Extensions.VE2.CompactFeedback

/-! Compact target for projection of Q1's **exact-catalyst** simulation.
The pulses in the readouts are still the assigned IF words. The comparison
starts at the exact gradient on both sides. No catalyst error is charged here. -/

namespace Shor.VE2.Native.RunLayout

open Words Compose Grad

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)

/-- Compact outcomes only: `Run.pos` skips flag and bank slots, with no AND slots. -/
def compactExactPulses : MGateX :=
  Run.frame (prepGrad R.cat)
    (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))

theorem compact_exact_writes : Run.writes (R.compactExactPulses S) = Run.writes (R.compactPulses S) :=
  rfl

variable {R S} {inst : ShorOrderFindingInstance} {qs : QSemantics}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

/-- Full record law before the terminal inverse, on the actual exact gradient.
This also applies to the reference body. There is no final cleanliness claim. -/
theorem Prepared.frame_records (h : R.Prepared S qs b) (l : List MGateX) :
    recordProb ((Run.frame (prepGrad R.cat) l).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs l (MState.init (gradState R.cat b))) := by
  rw [Run.eval_frame, Catalyst.lifetime, Catalyst.cleanup_records (Catalyst.prep_isom R.cat),
    runSteps, Catalyst.prep_init R.cat b h.cat]

/-- The projection target, without either boundary gate in the body. -/
theorem Prepared.compact_records (h : R.Prepared S qs b) :
    recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs
        (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))
        (MState.init (gradState R.cat b))) := h.frame_records _

theorem Inputs.exact_frame_records (h : R.Inputs S inst qs b) (l : List MGateX) :
    recordProb ((Run.frame (prepGrad R.cat) l).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs l (MState.init (gradState R.cat b))) := h.initial.frame_records l

theorem Inputs.compact_exact_records (h : R.Inputs S inst qs b) :
    recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))) =
      recordProb (runSteps qs
        (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))
        (MState.init (gradState R.cat b))) := h.initial.compact_records

private theorem ComparisonInputs.gradient_mass (h : R.ComparisonInputs S qs b) :
    HasSum (recordProb (MState.init (gradState R.cat b))) 1 := by
  have hk : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  rw [← Catalyst.prep_init R.cat b h.initial.cat]
  exact hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) hk

theorem ComparisonInputs.compact_exact_mass (h : R.ComparisonInputs S qs b) :
    HasSum (recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b)))) 1 := by
  rw [h.initial.compact_records]
  refine sf_hasSum_runSteps qs _ ?_ h.gradient_mass
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact ⟨h.pre_isom i (List.mem_range.mp hi),
    (window_estimate h.synthesis (Run.pos S R.sched.length) (Run.addr S i)
      (Run.offset S i) (Run.addr S i).width).actual⟩

/-- Only the retained pulses change, from the same exact-gradient input. -/
theorem ComparisonInputs.exact_feedback_only (h : R.ComparisonInputs S qs b) :
    lawDist qs ((R.compactExactPulses S).eval (MState.init (qs.ket b)))
      ((Run.runX S R.sched.length (prepGrad R.cat)).eval (MState.init (qs.ket b))) / 2 ≤
      (assignedReadout R.run : ℝ) := by
  have bound := feedback_tv h.synthesis (Run.pos S R.sched.length) (Run.addr S) R.sched.length
    (h.route.link.length_eq h.route.fit.1) (Run.pre S false) h.pre_isom [] (by simp) h.gradient_mass
  rw [Run.pos, cutoff_compact] at bound
  rw [lawDist, h.initial.compact_records, Run.runX, h.initial.frame_records,
    R.assignedReadout_of_sum h.route.fit.1]
  exact bound

/-- After Q1 projection: body error (including omission) + readout synthesis.
The native preparation comparison is separate and must be applied only once. -/
theorem ComparisonInputs.compact_exact_lifetime (h : R.ComparisonInputs S qs b) {ε : ℕ → ℝ}
    (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    lawDist qs ((R.compactExactPulses S).eval (MState.init (qs.ket b)))
      ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) := by
  let ψ := MState.init (gradState (qs := qs) R.cat b)
  let actual := runSteps qs (Run.actualBody S R.sched.length) ψ
  let ideal := runSteps qs (Run.idealBody S R.sched.length) ψ
  let pulses := (R.compactExactPulses S).eval (MState.init (qs.ket b))
  have ha : HasSum (recordProb actual) 1 := sf_hasSum_runSteps qs _ body.actual_isom h.gradient_mass
  have hi : HasSum (recordProb ideal) 1 := sf_hasSum_runSteps qs _ body.ideal_isom h.gradient_mass
  have hp : HasSum (recordProb pulses) 1 := h.compact_exact_mass
  have hb := Reference.ve_p12_telescope qs _ _ ε ψ body.length_eq h.gradient_mass.summable
    body.ideal_isom body.actual_isom body.error
  rw [Run.idealBody, Run.length_body] at hb
  have hd : lawDist qs actual ideal ≤ 2 * ∑ i ∈ Finset.range R.sched.length, ε i :=
    (sf_lawDist qs actual ideal ha hi).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hf : lawDist qs pulses actual / 2 ≤ (assignedReadout R.run : ℝ) := by
    have hr := h.exact_feedback_only
    rw [lawDist, Run.runX, h.initial.frame_records] at hr
    exact hr
  have ht : lawDist qs pulses ideal ≤ lawDist qs pulses actual + lawDist qs actual ideal := by
    have hpa := (hp.summable.sub ha.summable).abs
    have hai := (ha.summable.sub hi.summable).abs
    have step := (hp.summable.sub hi.summable).abs.tsum_le_tsum
      (fun r => abs_sub_le (recordProb pulses r) (recordProb actual r) (recordProb ideal r))
      (hpa.add hai)
    rw [hpa.tsum_add hai] at step
    exact step
  rw [lawDist, Run.idealRunX, h.initial.frame_records]
  change lawDist qs pulses ideal / 2 ≤ _
  linarith only [hd, hf, ht]

theorem Inputs.compact_exact_mass (h : R.Inputs S inst qs b) :
    HasSum (recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b)))) 1 :=
  h.comparison.compact_exact_mass

theorem Inputs.exact_feedback_only (h : R.Inputs S inst qs b) :
    lawDist qs ((R.compactExactPulses S).eval (MState.init (qs.ket b)))
      ((Run.runX S R.sched.length (prepGrad R.cat)).eval (MState.init (qs.ket b))) / 2 ≤
      (assignedReadout R.run : ℝ) := h.comparison.exact_feedback_only

theorem Inputs.compact_exact_lifetime (h : R.Inputs S inst qs b) {ε : ℕ → ℝ}
    (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    lawDist qs ((R.compactExactPulses S).eval (MState.init (qs.ket b)))
      ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) :=
  h.comparison.compact_exact_lifetime body

end Shor.VE2.Native.RunLayout

#print axioms Shor.VE2.Native.RunLayout.compact_exact_writes
#print axioms Shor.VE2.Native.RunLayout.Inputs.compact_exact_records
#print axioms Shor.VE2.Native.RunLayout.Inputs.compact_exact_mass
#print axioms Shor.VE2.Native.RunLayout.Inputs.exact_feedback_only
#print axioms Shor.VE2.Native.RunLayout.Inputs.compact_exact_lifetime
