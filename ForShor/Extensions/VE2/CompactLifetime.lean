import ForShor.Extensions.VE2.CompactFeedback

/-! Join the compact synthesis-only estimate to VE-layout's lifetime bound.
The shared middle program is exactly `Run.runX S M (substitutePrep R.run.prep)`. -/

namespace Shor.VE2.Native.RunLayout

open Words Compose

variable {qs : QSemantics}

private theorem tv_triangle {u v w : MState qs} (hu : HasSum (recordProb u) 1)
    (hv : HasSum (recordProb v) 1) (hw : HasSum (recordProb w) 1) :
    lawDist qs u w / 2 ≤ lawDist qs u v / 2 + lawDist qs v w / 2 := by
  have huv := (hu.summable.sub hv.summable).abs
  have hvw := (hv.summable.sub hw.summable).abs
  have huw := (hu.summable.sub hw.summable).abs
  have ht := huw.tsum_le_tsum (fun r => abs_sub_le (recordProb u r) (recordProb v r) (recordProb w r))
    (huv.add hvw)
  rw [huv.tsum_add hvw] at ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right ht (by norm_num)

variable [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {b : qs.Basis} {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {inst : ShorOrderFindingInstance}

private theorem frame_mass {L : LowGate} {l : List MGateX} (hL : (Catalyst.step L).Isom qs)
    (hl : ∀ g ∈ l, g.Isom qs) (b : qs.Basis) :
    HasSum (recordProb ((Run.frame L l).eval (MState.init (qs.ket b)))) 1 := by
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  rw [Run.eval_frame, Catalyst.lifetime, Catalyst.cleanup_records hL]
  exact sf_hasSum_runSteps qs _ (List.forall_mem_cons.mpr ⟨hL, hl⟩) h0

/-- `body` includes cutoff omission and arithmetic, but neither synthesized
readout nor the catalyst. The two assigned charges each occur once. -/
theorem Inputs.compact_lifetime (h : R.Inputs S inst qs b) {ε : ℕ → ℝ}
    (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    lawDist qs ((R.compactPulses S).eval (MState.init (qs.ket b)))
      ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) +
        (assignedPair R.run : ℝ) := by
  have hL : (Catalyst.step (substitutePrep R.run.prep)).Isom qs := by
    intro _ φ
    change ‖LowerGateClass.evalL (substitutePrep R.run.prep) φ‖ = ‖φ‖
    rw [native_assignment, actualPrep_isom (qs := qs) R.cat φ]
  have hp : ∀ g ∈ pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length
      (Run.pre S false), g.Isom qs := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ⟨h.pre_isom i (List.mem_range.mp hi),
      (window_estimate h.synthesis (Run.pos S R.sched.length) (Run.addr S i)
        (Run.offset S i) (Run.addr S i).width).actual⟩
  have ht := tv_triangle (frame_mass hL hp b) (frame_mass hL body.actual_isom b)
    (frame_mass (Catalyst.prep_isom R.cat) body.ideal_isom b)
  refine ht.trans ((add_le_add h.feedback_only (h.lifetime body)).trans ?_)
  rw [← add_assoc, add_comm (assignedReadout R.run : ℝ)]

end Shor.VE2.Native.RunLayout

#print axioms Shor.VE2.Native.RunLayout.Inputs.compact_lifetime
