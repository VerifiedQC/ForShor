import ForShor.Extensions.VE2.Windowed.FeedbackDefs

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable (P : Installed) {R : RunLayout} {i j t : ℕ}

theorem feedback_splice (R : RunLayout) (i : ℕ) :
    P.spliceMask R (i + 1) = P.feedbackMask R i (R.sched.getD i 0) := by
  rw [spliceMask]
  simp only [feedbackMask, feedbackBase, readMask, List.replicate_zero, List.append_nil]

#print axioms feedback_splice

theorem feedback_prefix (h : EraseFits R) (hi : i ≤ R.sched.length) :
    P.prefixMask R i = P.spliceMask R i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prefixMask_succ, ih (Nat.le_of_succ_le hi), spliceMask]
    exact P.window_mask R h hi (P.spliceMask R i)

#print axioms feedback_prefix

theorem feedback_entry (h : EraseFits R) (hi : i < R.sched.length) :
    P.componentMask R i (P.window (P.retime R) i).comps.length = P.feedbackBase R i := by
  have masks := P.feedback_prefix h (i := i + 1) hi
  rw [prefixMask_succ, ← componentMask_readout P R i, (P.replay_width R i).2,
    feedback_splice, feedbackMask] at masks
  exact List.append_cancel_right masks

#print axioms feedback_entry

theorem feedback_positions (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length)
    (hj : j < R.sched.getD i 0) :
    (P.retime R).slot (R.offset i + j) = (P.feedbackBase R i).length + j ∧
    R.slot (R.offset i + j) = nMain (P.feedbackBase R i) + j := by
  have counts := P.splice_counts R h (m := i + 1) hi
  simp only [feedback_splice, feedbackMask, R.rawStart_succ, nMain_append,
    nMain_replicate_false, List.length_append, List.length_replicate] at counts
  rw [P.bit_index R i j hi hj, s.bit i hi j hj]
  omega

#print axioms feedback_positions

end Shor.VE2.Native.Installed
