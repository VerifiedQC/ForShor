import ForShor.Extensions.VE2.NativeCausal
import ForShor.Extensions.VE2.LoweredFibers
import ForShor.Extensions.VE2.WordFeedback

namespace Shor.VE2.Native
open Words

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
  {i j : ℕ} {Ψ Φ : MState qs} {amp : Record → ℂ}

/-- Record-controlled low gates agree only on the actual physical prefix length.
The low branch may be a native `.ffLow` or a pulsed `MGateX.ffLow`: their eval
clauses are definitionally identical. -/
theorem Sim.ffLow_proj {K : ℕ} {π : List Bool} (hs : Sim K π amp Ψ Φ)
    (f g : Record → LowGate) (e : ∀ x : Record, x.length = K + π.length → f x = g (proj K π x)) :
    Sim K π amp ((MLowGateX.ffLow f).eval Ψ) ((MGateX.ffLow g).eval Φ) := by
  refine ⟨fun x hx => ?_,fun y hy => ?_,fun x hx => ?_⟩
  · simp only [MLowGateX.eval,hs.low x hx,MGate.lowGate_evalL_zero_state]
  · simp only [MGateX.eval,hs.main y hy,MGate.lowGate_evalL_zero_state]
  · simp only [MLowGateX.eval,MGateX.eval,hs.rel x hx,e x hx,LowerGateClass.evalL_smul]

namespace Slots

theorem rotations_sim (h : R.Linked S) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (q : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, d < min 25 (R.offset i+j))
    (hs : Sim 0 (live i j) amp Ψ Φ) :
    Sim 0 (live i j) amp ((rotBlock true R.slot q (R.offset i+j) ds).eval Ψ)
      ((rotBlock true (Run.pos S R.sched.length) q (R.offset i+j) ds).eval Φ) := by
  induction ds generalizing Ψ Φ with
  | nil => exact hs.ffLow_proj (fun _ => .id) (fun _ => .id) (fun _ _ => rfl)
  | cons d ds ih =>
    rw [rotBlock,rotBlock,eval_seq,eval_seq]
    apply ih (fun k hk => hd k (List.mem_cons_of_mem d hk))
    unfold conditional
    apply Sim.ffLow_proj hs
    intro x hx
    rw [zero_add] at hx
    have e := (live_word h hi hj (hd d List.mem_cons_self) x hx).2
    simp only [Words.control,e]

theorem live_succ (i j : ℕ) : live i (j+1) = live i j ++ [false] := by
  rw [live,live,List.replicate_add,List.append_assoc]; rfl

theorem bit_sim (h : R.Linked S) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hs : Sim 0 (live i j) amp Ψ Φ) (hn : FiberNorm 0 (live i j) amp) :
    Sim 0 (live i (j+1)) (fun x => amp x.dropLast)
      ((pulseBit R.slot (Run.addr S i) (R.offset i) j).eval Ψ)
      ((pulseBit (Run.pos S R.sched.length) (Run.addr S i) (R.offset i) j).eval Φ) ∧
    FiberNorm 0 (live i (j+1)) (fun x => amp x.dropLast) := by
  let q := W1.Lookup.qAt (Run.addr S i) ((Run.addr S i).width-1-j)
  -- Both sides consume the same ordered list; membership is only the causality bound.
  have rot := rotations_sim h hi hj q (List.range (min 25 (R.offset i+j))).reverse
    (fun _ hd => List.mem_range.mp (List.mem_reverse.mp hd)) hs
  have had := rot.map (qs.eval (Gate.H q)) (qs.eval (Gate.H q))
    (MGate.gate_eval_zero_state _) (MGate.gate_eval_zero_state _) (GateSemanticsCore.eval_smul _) (fun _ => rfl)
  have meas := had.measure (S i).L_adm q
  have e : ∀ ψ : MState qs, (MLowGateX.measureReset q).eval ψ = (MGateX.measureReset q).eval ψ := by
    intro ψ; funext x
    simp only [MLowGateX.eval,MGateX.eval,PhaseProductLowerer.measureResetBranchL_eq (S i).L_adm]
  rw [e] at meas
  rw [live_succ]
  exact ⟨meas,hn.measure⟩

theorem pulse_prefix (h : R.Linked S) (hi : i < R.sched.length)
    (hs : Sim 0 (back i) amp Ψ Φ) (hn : FiberNorm 0 (back i) amp)
    (n : ℕ) (hl : n ≤ R.sched.getD i 0) :
    ∃ a : Record → ℂ, Sim 0 (live i n) a
      ((pulseWindow R.slot (Run.addr S i) (R.offset i) n).eval Ψ)
      ((pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (R.offset i) n).eval Φ) ∧
      FiberNorm 0 (live i n) a := by
  induction n with
  | zero =>
    have e (ψ : MState qs) : (MGateX.unitary Gate.id).eval ψ = ψ := funext fun r => GateSemanticsCore.eval_id (ψ r)
    simp only [pulseWindow,e,live,List.replicate_zero,List.append_nil]
    exact ⟨amp,hs,hn⟩
  | succ j ih =>
    obtain ⟨a,s,t⟩ := ih (by omega)
    rw [pulseWindow,pulseWindow,eval_seq,eval_seq]
    exact ⟨_,bit_sim h hi hl s t⟩

theorem replay_sim (h : R.Linked S) (hi : i < R.sched.length)
    (hs : Sim 0 (back i) amp Ψ Φ) (hn : FiberNorm 0 (back i) amp) :
    ∃ a : Record → ℂ, Sim 0 (pattern (i+1)) a
      ((replay (R.window i).readout).eval Ψ)
      ((pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (Run.offset S i) (Run.addr S i).width).eval Φ) ∧
      FiberNorm 0 (pattern (i+1)) a := by
  have hw := Run.width_eq h.aligned hi
  have wa : (R.A (R.sched.getD i 0)).width = R.sched.getD i 0 := by rw [← h.aligned.addr_eq i hi,hw]
  have pat : live i (R.sched.getD i 0) = pattern (i+1) := by
    rw [live,width_at h.shape hi,pattern_succ]
    simp only [back,middle,front,block,List.append_assoc]
  have step := pulse_prefix h hi hs hn (R.sched.getD i 0) le_rfl
  rw [pat] at step
  change ∃ a : Record → ℂ, Sim 0 (pattern (i+1)) a
    ((replay (R.readoutP (R.sched.getD i 0) (R.offset i))).eval Ψ) _ ∧ _
  rw [native_readout (S i).L_adm _ _ _ wa,← h.aligned.addr_eq i hi,Run.offset_eq h.aligned hi.le,hw]
  exact step

end Slots
#print axioms Sim.ffLow_proj
#print axioms Slots.bit_sim
#print axioms Slots.replay_sim
end Shor.VE2.Native
