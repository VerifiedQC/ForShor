import ForShor.Extensions.VE2.Windowed.FeedbackHistory

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable (P : Installed) {R : RunLayout} {i j t : ℕ}
variable {Ψ Φ : MState Model.qs}

private theorem feedback_nil (X : MState Model.qs) : (Words.replay []).eval X = X :=
  funext fun r => LowerGateClass.evalL_id (X r)

theorem feedback_append (a b : NProg) (X : MState Model.qs) :
    (Words.replay (a ++ b)).eval X = (Words.replay b).eval ((Words.replay a).eval X) := by
  induction a generalizing X with
  | nil => rw [feedback_nil, List.nil_append]
  | cons o a ih => exact ih ((Words.replayOp o).eval X)

#print axioms feedback_append

theorem feedback_tail {π : List Bool} (q : ℕ) (hs : NormalizedSim π Ψ Φ) :
    NormalizedSim (π ++ [false]) ((Words.replay [NOp.h q, NOp.meas q]).eval Ψ)
      ((Words.replay [NOp.h q, NOp.meas q]).eval Φ) := by
  obtain ⟨amp, sim, norm⟩ := hs
  obtain ⟨sh, nh⟩ := sim.mapHistory norm (fun _ => ()) (fun _ => ())
    (fun _ => LowGate.H q) (fun _ _ _ => rfl)
  change NormalizedSim _ ((Words.replay []).eval ((MLowGateX.measureReset q).eval
    ((MLowGateX.unitary (LowGate.H q)).eval Ψ)))
    ((Words.replay []).eval ((MLowGateX.measureReset q).eval
    ((MLowGateX.unitary (LowGate.H q)).eval Φ)))
  rw [feedback_nil, feedback_nil]
  exact ⟨fun x => amp x.dropLast, sh.measureLowLow nh q⟩

#print axioms feedback_tail

theorem feedback_rotations (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length)
    (hj : j < R.sched.getD i 0) (q : ℕ) (hs : NormalizedSim (P.feedbackMask R i j) Ψ Φ) :
    NormalizedSim (P.feedbackMask R i j)
      ((Words.replay (Words.rotations (P.retime R).slot q (R.offset i + j))).eval Ψ)
      ((Words.replay (Words.rotations R.slot q (R.offset i + j))).eval Φ) := by
  unfold Words.rotations
  have bound : ∀ d ∈ (List.range (min 25 (R.offset i + j))).reverse, d < R.offset i + j := by
    intro d hd
    rw [List.mem_reverse, List.mem_range] at hd
    omega
  generalize (List.range (min 25 (R.offset i + j))).reverse = ds at bound ⊢
  induction ds generalizing Ψ Φ with
  | nil => simpa only [List.map_nil, feedback_nil] using hs
  | cons d ds ih =>
    have hd := bound d (by simp)
    obtain ⟨amp, sim, norm⟩ := hs
    have step := sim.mapHistory norm
      (Words.control (P.retime R).slot (R.offset i + j) d)
      (Words.control R.slot (R.offset i + j) d)
      (fun b => if b then Words.actualWord q (d + 2) else LowGate.id)
      (fun x _ _ => P.feedback_history h s hi hj.le
        (t := R.offset i + j - (d + 1)) (by omega) x)
    exact ih ⟨amp, step⟩ (fun k hk => bound k (List.mem_cons_of_mem _ hk))

#print axioms feedback_rotations

theorem feedback_bits (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length)
    (hj : j ≤ R.sched.getD i 0) (hs : NormalizedSim (P.feedbackBase R i) Ψ Φ) :
    NormalizedSim (P.feedbackMask R i j)
      ((Words.replay (feedbackOps (P.retime R) i j)).eval Ψ)
      ((Words.replay (feedbackOps R i j)).eval Φ) := by
  induction j with
  | zero => simp [feedbackMask, feedbackOps, feedback_nil, hs]
  | succ j ih =>
    let c := R.sched.getD i 0
    let q := Lookup.qAt (R.A c) (c - 1 - j)
    have step := feedback_tail q (P.feedback_rotations h s hi hj q (ih (by omega)))
    simp only [feedbackOps, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Slots.bitOps, feedback_append]
    rw [feedbackMask, List.replicate_add, ← List.append_assoc]
    exact step

#print axioms feedback_bits

theorem exactReplay_of_slots (hw : R.FixedHardware) (s : R.Slots)
    (fit : FitsWindows R.sched) (hi : i < R.sched.length) : P.ExactReplay R i := by
  have h := eraseFits_of_fits hw fit
  unfold ExactReplay
  dsimp only
  rw [P.feedback_entry h hi, (P.replay_width R i).2]
  intro hs
  exact P.feedback_bits h s hi (le_refl (R.sched.getD i 0)) hs

#print axioms exactReplay_of_slots

end Shor.VE2.Native.Installed
