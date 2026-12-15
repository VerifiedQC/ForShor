import ForShor.Extensions.VE2.RecordPhase
import ForShor.Extensions.VE2.FeedbackSum
import ForShor.Extensions.VE2.WordReadout
import ForShor.Extensions.VE2.ReadoutCutoff

/-! D5. Compare the pulsed and exact-angle cutoff-26 readouts, including the
Hadamards, resets and intervening measured programs. Use physical record slots
for the controls and global *logical* bit indices for the denominator exponents. -/

namespace Shor.VE2.Native.Words

open Shor W1 Compose

def conditional (pulsed : Bool) (f : Record → Bool) (q k : ℕ) : MGateX :=
  .ffLow fun r => if f r then (if pulsed then actualWord q k else dyadic q k) else LowGate.id

def rotBlock (pulsed : Bool) (slot : ℕ → ℕ) (q t : ℕ) : List ℕ → MGateX
  | [] => .ffLow fun _ => LowGate.id
  | d :: ds => .seq (conditional pulsed (control slot t d) q (d + 2)) (rotBlock pulsed slot q t ds)

def pulseBit (slot : ℕ → ℕ) (A : Reg) (P j : ℕ) : MGateX :=
  let q := Lookup.qAt A (A.width - 1 - j)
  .seq (rotBlock true slot q (P + j) (List.range (min 25 (P + j))).reverse)
    (.seq (.unitary (Gate.H q)) (.measureReset q))

def pulseWindow (slot : ℕ → ℕ) (A : Reg) (P : ℕ) : ℕ → MGateX
  | 0 => .unitary Gate.id
  | n + 1 => .seq (pulseWindow slot A P n) (pulseBit slot A P n)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
  [LowerGateClass qs] [MeasureClass qs]

private theorem single (H_syn : WordAccuracy qs) (f : Record → Bool) (q d : ℕ) (hd : d < 25) :
    StepEstimate qs (conditional true f q (d + 2)) (conditional false f q (d + 2))
      (wordError (d + 2) : ℝ) := by
  have hn : (0 : ℝ) ≤ (wordError (d + 2) : ℝ) := by exact_mod_cast word_nonneg d hd
  apply StepEstimate.feedback hn
  · intro r ψ
    dsimp only
    cases f r
    · exact congrArg norm (LowerGateClass.evalL_id ψ)
    · exact word_isom q (d + 2) ψ
  · intro r ψ
    dsimp only
    cases f r
    · exact congrArg norm (LowerGateClass.evalL_id ψ)
    · exact sf_norm_evalL_Phase _ _ ψ
  · intro r
    obtain ⟨z, hz, he⟩ := classical_word H_syn q (d + 2) (by omega) (by omega) f r
    refine ⟨z, hz, fun ψ => (he ψ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by split <;> simp [hn]) (norm_nonneg _)

private theorem block (H_syn : WordAccuracy qs) (slot : ℕ → ℕ) (q t : ℕ) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 25) :
    StepEstimate qs (rotBlock true slot q t ds) (rotBlock false slot q t ds)
      (((ds.map fun d => wordError (d + 2)).sum : ℚ) : ℝ) := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Rat.cast_zero, rotBlock]
    exact StepEstimate.same _ (fun _ ψ => congrArg norm (LowerGateClass.evalL_id ψ))
  | cons d ds ih =>
    rw [List.map_cons, List.sum_cons, Rat.cast_add, rotBlock, rotBlock]
    exact (single H_syn (control slot t d) q d (hd d List.mem_cons_self)).seq
      (ih fun x hx => hd x (List.mem_cons_of_mem _ hx))

/-- The ideal side evaluates the very `ffrot` list in `readout_blocks`. -/
private theorem exact_block (slot : ℕ → ℕ) (q t : ℕ) (ds : List ℕ) (ψ : MState qs) :
    (rotBlock false slot q t ds).eval ψ =
      (NProg.toX (ds.map fun d => NOp.ffrot (control slot t d) q (d + 2) true)).eval ψ := by
  induction ds generalizing ψ with
  | nil => rfl
  | cons d ds ih =>
    rw [rotBlock, eval_seq, ih, List.map_cons, NProg.toX, MLowGateX.eval]
    rfl

theorem feedback_estimate (H_syn : WordAccuracy qs) (slot : ℕ → ℕ) (q t : ℕ) :
    StepEstimate qs (rotBlock true slot q t (List.range (min 25 t)).reverse)
      (Readout.phaseAt slot 25 q t) (feedbackCost t : ℝ) := by
  -- Telescope the actual words in IF order. Only the scalar error sum is reordered.
  have h := block H_syn slot q t (List.range (min 25 t)).reverse (fun d hd =>
    lt_of_lt_of_le (List.mem_range.mp (List.mem_reverse.mp hd)) (min_le_left _ _))
  rw [List.map_reverse, List.sum_reverse, Leaf.sf_rows_list_sum] at h
  refine ⟨h.actual, isom_phase q (ffAngleAt slot 25 t), ?_⟩
  intro ψ hψ
  have he : (Readout.phaseAt slot 25 q t).eval ψ =
      (rotBlock false slot q t (List.range (min 25 t)).reverse).eval ψ := by
    rw [exact_block]
    funext r
    rw [Readout.phaseAt, eval_ffLow, Readout.ffAngleAt_view]
    exact (readout_phase slot q t ψ r).symm
  rw [he]
  exact h.close ψ hψ

theorem window_estimate (H_syn : WordAccuracy qs) (slot : ℕ → ℕ) (A : Reg) (P n : ℕ) :
    StepEstimate qs (pulseWindow slot A P n) (Readout.windowBitsAt slot (fun _ => 25) A P n)
      (windowCost P n : ℝ) := by
  induction n with
  | zero =>
    simp only [windowCost, Finset.range_zero, Finset.sum_empty, Rat.cast_zero]
    exact StepEstimate.same (.unitary Gate.id) trivial
  | succ j ih =>
    let q := Lookup.qAt A (A.width - 1 - j)
    have tail := StepEstimate.same (qs := qs) (.seq (.unitary (Gate.H q)) (.measureReset q))
      ⟨trivial, trivial⟩
    have bit := (feedback_estimate H_syn slot q (P + j)).seq tail
    rw [add_zero] at bit
    rw [windowCost, Finset.sum_range_succ, Rat.cast_add]
    exact ih.seq bit

def pulseRounds (slot : ℕ → ℕ) (A : ℕ → Reg) (M : ℕ) (pre : ℕ → MGateX) : List MGateX :=
  (List.range M).map fun i => .seq (pre i) (pulseWindow slot (A i) (windowOffset A i) (A i).width)

def cutoffRounds (slot : ℕ → ℕ) (A : ℕ → Reg) (M : ℕ) (pre : ℕ → MGateX) : List MGateX :=
  (List.range M).map fun i => .seq (pre i)
    (Readout.windowBitsAt slot (fun _ => 25) (A i) (windowOffset A i) (A i).width)

private def pack (l : List MGateX) : MGateX := l.foldr MGateX.seq (.unitary Gate.id)

private theorem eval_pack (l : List MGateX) (ψ : MState qs) : (pack l).eval ψ = runSteps qs l ψ := by
  induction l generalizing ψ with
  | nil => exact funext fun r => GateSemanticsCore.eval_id (ψ r)
  | cons g l ih => exact ih (g.eval ψ)

private theorem pack_estimate (a i : ℕ → MGateX) (cost : ℕ → ℚ) (l : List ℕ)
    (h : ∀ j ∈ l, StepEstimate qs (a j) (i j) (cost j : ℝ)) :
    StepEstimate qs (pack (l.map a)) (pack (l.map i)) (((l.map cost).sum : ℚ) : ℝ) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Rat.cast_zero]
    exact StepEstimate.same (.unitary Gate.id) trivial
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    exact (h j List.mem_cons_self).seq (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Synthesis only: arbitrary common measured preludes and a common isometric
suffix. The slot map can be the compact `Readout.slots` or the native routing.
The sum includes k=2 and 3. Cutoff omission is a separate comparison. -/
theorem feedback_tv (H_syn : WordAccuracy qs) (slot : ℕ → ℕ) (A : ℕ → Reg) (M : ℕ)
    (hL : windowOffset A M = 4096) (pre : ℕ → MGateX) (hp : ∀ i < M, (pre i).Isom qs)
    (suffix : List MGateX) (hs : ∀ g ∈ suffix, g.Isom qs)
    {ψ : MState qs} (hψ : HasSum (recordProb ψ) 1) :
    lawDist qs (runSteps qs suffix (runSteps qs (pulseRounds slot A M pre) ψ))
      (runSteps qs suffix (runSteps qs (cutoffRounds slot A M pre) ψ)) / 2 ≤ (readoutWordSum : ℝ) := by
  have h : StepEstimate qs (pack (pulseRounds slot A M pre)) (pack (cutoffRounds slot A M pre))
      (readoutWordSum : ℝ) := by
    rw [← window_total A M hL, ← Leaf.sf_rows_list_sum]
    apply pack_estimate
    intro i hi
    have h := (StepEstimate.same (pre i) (hp i (List.mem_range.mp hi))).seq
      (window_estimate H_syn slot (A i) (windowOffset A i) (A i).width)
    rw [zero_add] at h
    exact h
  simpa only [eval_pack] using h.tv suffix hs hψ

theorem cutoff_compact (A bank : ℕ → Reg) (M : ℕ) (pre : ℕ → MGateX) :
    cutoffRounds (Readout.slots A bank M) A M pre = Readout.interleave A bank M pre (fun _ => 25) := rfl

/-- Change only negative record-controlled rotations to the assigned IF pulses. -/
def replayOp : NOp → MLowGateX
  | .ffrot f q k true => .ffLow fun r => if f r then actualWord q k else LowGate.id
  | op => op.toX

def replay (p : NProg) : MLowGateX := p.foldr (fun o acc => .seq (replayOp o) acc) (.unitary LowGate.id)

section Native
omit [GateSemanticsCore qs] in
private theorem replay_append (p p' : NProg) (ψ : MState qs) :
    (replay (p ++ p')).eval ψ = (replay p').eval ((replay p).eval ψ) := by
  induction p generalizing ψ with
  | nil =>
    have h : (replay []).eval ψ = ψ := funext fun r => LowerGateClass.evalL_id (ψ r)
    rw [h, List.nil_append]
  | cons o p ih => exact ih ((replayOp o).eval ψ)

private theorem replay_rot (slot : ℕ → ℕ) (q t : ℕ) (ds : List ℕ) (ψ : MState qs) :
    (replay (ds.map fun d => NOp.ffrot (control slot t d) q (d + 2) true)).eval ψ =
      (rotBlock true slot q t ds).eval ψ := by
  induction ds generalizing ψ with
  | nil => rfl
  | cons d ds ih => exact ih ((conditional true (control slot t d) q (d + 2)).eval ψ)

end Native

section Lowered
variable {qsem : QSemantics} [RegEncoding qsem.Basis] [GateSemanticsFacts qsem]
  [LowerGateClass qsem] [MeasureClass qsem]

private theorem replay_tail {L : PhaseProductLowerer} (hL : L.policy.Admissible)
    (q : ℕ) (ψ : MState qsem) :
    (replay [NOp.h q, NOp.meas q]).eval ψ =
      (MGateX.seq (.unitary (Gate.H q)) (.measureReset q)).eval ψ := by
  have hH (φ : qsem.State) : LowerGateClass.evalL (LowGate.H q) φ = qsem.eval (Gate.H q) φ :=
    PhaseProductLowerer.lowerGate_correct qsem L hL (Gate.H q) trivial φ trivial
  funext r
  simp only [replay, List.foldr_cons, List.foldr_nil, replayOp, NOp.toX, MLowGateX.eval,
    MGateX.eval, LowerGateClass.evalL_id, hH, PhaseProductLowerer.measureResetBranchL_eq hL]

/-- Direct native substitution check. The lowerer is used only for exact H and
reset agreement, as in `lowerMX_eval`. The physical slot function is `R.slot`. -/
theorem native_readout {L : PhaseProductLowerer} (hL : L.policy.Admissible)
    (R : RunLayout) (c P : ℕ) (hc : (R.A c).width = c) (ψ : MState qsem) :
    (replay (R.readoutP c P)).eval ψ = (pulseWindow R.slot (R.A c) P c).eval ψ := by
  rw [readout_blocks]
  have aux (n : ℕ) :
      (replay ((List.range n).flatMap fun j =>
        let q := Lookup.qAt (R.A c) (c - 1 - j)
        rotations R.slot q (P + j) ++ [NOp.h q, NOp.meas q])).eval ψ =
      (pulseWindow R.slot (R.A c) P n).eval ψ := by
    induction n with
    | zero =>
      funext r
      exact (LowerGateClass.evalL_id (ψ r)).trans (GateSemanticsCore.eval_id (ψ r)).symm
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, replay_append, ih, pulseWindow, eval_seq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, replay_append, rotations,
        replay_rot, replay_tail hL, pulseBit, hc, eval_seq]
  exact aux c

end Lowered

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.feedback_estimate
#print axioms Shor.VE2.Native.Words.window_estimate
#print axioms Shor.VE2.Native.Words.feedback_tv
#print axioms Shor.VE2.Native.Words.native_readout
