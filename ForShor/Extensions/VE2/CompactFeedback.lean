import ForShor.Extensions.VE2.LoweredInputs
import ForShor.Extensions.VE2.WordFeedback
import ForShor.Extensions.VE2.Proofs.QFTLayers

/-! D5 on the compact VE-run record. Both sides of `Inputs.feedback_only`
execute the same synthesized preparation, `Run.pre S false i` and terminal
inverse. Only the retained readout rotations differ. `R.slot` addresses a
different (raw native) record and does not occur in this comparison. -/

namespace Shor.VE2.Native.RunLayout

open Words Compose GradQFT

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)

/-- Zero-based compact slots: flag, all bank outcomes, then descending
address wires at each window. No native temporary-AND measurements. -/
def compactPulses : MGateX :=
  Run.frame (substitutePrep R.run.prep)
    (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))

private theorem writes_block (slot : ℕ → ℕ) (q t : ℕ) (ds : List ℕ) :
    Run.writes (rotBlock true slot q t ds) = [] := by
  induction ds <;> simp_all [rotBlock, conditional, Run.writes]

private theorem writes_pulses (slot : ℕ → ℕ) (A : Reg) (P n : ℕ) :
    Run.writes (pulseWindow slot A P n) =
      Run.writes (Readout.windowBitsAt slot (fun _ => 25) A P n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pulseWindow, Readout.windowBitsAt, Run.writes, ih, pulseBit, Readout.readBit,
      Readout.phaseAt, writes_block]

theorem compact_writes : Run.writes (R.compactPulses S) =
    Run.writes (Run.runX S R.sched.length (substitutePrep R.run.prep)) := by
  simp only [compactPulses, Run.runX, Run.frame, Run.writes, Run.writes_chain, pulseRounds,
    Run.actualBody, Run.body, List.flatMap_map, Run.round, Readout.readout,
    Run.look, Bool.false_eq_true, ↓reduceIte, writes_pulses, Run.pos]

variable {R S} {inst : ShorOrderFindingInstance}
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {b : qs.Basis}

theorem Inputs.compact_slots (h : R.Inputs S inst qs b) :
    (R.compactPulses S).numMeas = 82317469 ∧
    ∀ i < R.sched.length, ∀ j < (Run.addr S i).width,
      (Run.writes (R.compactPulses S))[Run.pos S R.sched.length (Run.offset S i + j)]? =
        some (Run.wire S i j) := by
  rw [← Run.length_writes, compact_writes, Run.length_writes]
  have link := h.instanceFit.linked
  exact ⟨(Run.selected31 link.aligned link.shape (fun _ => 25) (substitutePrep R.run.prep) false).2,
    fun _ hi _ hj => Run.writes_at_pos S _ false hi hj⟩

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem adj_isom {g : LowGate} (hg : sf_Iso qs g) : sf_Iso qs (LowGate.adj g) := by
  intro ψ
  have h := hg (LowerGateClass.evalL (LowGate.adj g) ψ)
  rw [Shor.Readout.evalL_apply_adj] at h
  exact h.symm

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem measure_isom (l : List ℕ) : (measureList l).Isom qs := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem flag_isom (s : Setup η) :
    (u4X s.L s.w.flag s.sU4 s.sU4_classical).Isom qs := by
  refine ⟨trivial, trivial, ?_⟩
  intro r ψ
  dsimp only
  split
  · have hx (φ : qs.State) : ‖LowerGateClass.evalL (lowC s.L (Gate.X s.w.flag) trivial) φ‖ = ‖φ‖ :=
      Shor.Readout.norm_evalL_X s.w.flag φ
    simp only [LowerGateClass.evalL_seq, evalL_lowC s.L_adm, hx, norm_eval_gate, sf_norm_evalL_H]
  · rw [LowerGateClass.evalL_id]

/-- Window isometry follows from the actual D4 diagonal witnesses, even off
the valid prefix. No window error or catalyst preparation estimate is needed. -/
theorem ComparisonInputs.pre_isom (h : R.ComparisonInputs S qs b) (i : ℕ) (hi : i < R.sched.length) :
    (Run.pre S false i).Isom qs := by
  obtain ⟨d1, d2, d5, e1, e2, e5, _⟩ := (h.phases i hi).diagonal
  have w := h.route.link.window i hi
  rw [w.site1] at e1
  rw [w.site2] at e2
  rw [w.site5] at e5
  have site {g : LowGate} {D : Leaf.DiagPhase qs} (e : ∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) :
      (lowX g).Isom qs := fun _ ψ => by rw [e, QFTLayers.sf_diag_isometry]
  have work := sf_Iso_Frag (qs := qs) (sf_Frag_pgQFT (S i).workQ (S i).p)
  have dc := sf_Iso_Frag (qs := qs) (sf_Frag_pgQFT (S i).dcQ (S i).p)
  have erase : (eraseX (S i).L (S i).bank (S i).fix (classical_fixGate _ _ _ _)).Isom qs := by
    refine ⟨trivial, measure_isom _, ?_⟩
    intro r ψ
    dsimp only
    rw [evalL_lowC (S i).L_adm, norm_eval_gate]
  exact ⟨trivial, trivial, trivial, site e1, (fun _ => adj_isom work), (fun _ => dc),
    site e2, (fun _ => adj_isom dc), trivial, flag_isom (S i), (fun _ => work), site e5,
    erase, trivial⟩

theorem Inputs.pre_isom (h : R.Inputs S inst qs b) (i : ℕ) (hi : i < R.sched.length) :
    (Run.pre S false i).Isom qs := h.comparison.pre_isom i hi

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem prep_isom (R : RunLayout) : sf_Iso qs (substitutePrep R.run.prep) := by
  intro ψ
  rw [native_assignment, actualPrep_isom (qs := qs) R.cat ψ]

/-- Synthesis-only hybrid. The right side is literally the first output of
`Inputs.lifetime`, including its preparation and cleanup on this input ket. -/
theorem Inputs.feedback_only (h : R.Inputs S inst qs b) :
    lawDist qs ((R.compactPulses S).eval (MState.init (qs.ket b)))
      ((Run.runX S R.sched.length (substitutePrep R.run.prep)).eval (MState.init (qs.ket b))) / 2 ≤
      (assignedReadout R.run : ℝ) := by
  let L := substitutePrep R.run.prep
  have hL : sf_Iso qs L := prep_isom R
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hp := hasSum_recordProb_eval (Catalyst.step L) (fun _ => hL) h0
  have hs : ∀ g ∈ [Catalyst.step (LowGate.adj L)], g.Isom qs := by
    intro g hg
    rw [List.mem_singleton] at hg
    subst g
    exact fun _ => adj_isom hL
  have bound := feedback_tv h.synthesis (Run.pos S R.sched.length) (Run.addr S) R.sched.length
    h.instanceFit.linked.length_eq (Run.pre S false) h.pre_isom _ hs hp
  rw [Run.pos, cutoff_compact] at bound
  rw [compactPulses, Run.eval_frame, Run.eval_runX, R.assignedReadout_eq h.instanceFit.linked.shape.sched]
  exact bound

end Shor.VE2.Native.RunLayout

#print axioms Shor.VE2.Native.RunLayout.Inputs.compact_slots
#print axioms Shor.VE2.Native.RunLayout.Inputs.pre_isom
#print axioms Shor.VE2.Native.RunLayout.Inputs.feedback_only
