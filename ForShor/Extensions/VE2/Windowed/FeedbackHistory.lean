import ForShor.Extensions.VE2.Windowed.FeedbackPositions

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable (P : Installed) {R : RunLayout} {i j t : ℕ}

theorem feedback_current (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length)
    (hj : j ≤ R.sched.getD i 0) (lo : R.offset i ≤ t) (ht : t < R.offset i + j)
    (tail x : Record) :
    x.getD ((P.retime R).slot t) false =
      (proj 0 (P.feedbackMask R i j ++ tail) x).getD (R.slot t) false := by
  have hb : t - R.offset i < j := by omega
  obtain ⟨hp, hr⟩ := P.feedback_positions h s hi (lt_of_lt_of_le hb hj)
  rw [Nat.add_sub_of_le lo] at hp hr
  rw [hp, hr]
  exact shared_read (P.feedbackBase R i) tail x hb

#print axioms feedback_current

theorem feedback_past (h : EraseFits R) (s : R.Slots) (hi : i ≤ R.sched.length)
    (ht : t < R.offset i) (tail x : Record) :
    x.getD ((P.retime R).slot t) false =
      (proj 0 (P.spliceMask R i ++ tail) x).getD (R.slot t) false := by
  induction i generalizing tail with
  | zero => simp [RunLayout.offset] at ht
  | succ i ih =>
    have hw : i < R.sched.length := hi
    rw [R.offset_next hw] at ht
    rw [P.feedback_splice R i]
    by_cases lo : R.offset i ≤ t
    · exact P.feedback_current h s hw le_rfl lo ht tail x
    · simp only [feedbackMask, feedbackBase, readMask, beforeEraseMask, beforeU4Mask,
        List.append_assoc]
      exact ih hw.le (lt_of_not_ge lo) _

#print axioms feedback_past

theorem feedback_history (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length)
    (hj : j ≤ R.sched.getD i 0) (ht : t < R.offset i + j) (x : Record) :
    x.getD ((P.retime R).slot t) false =
      (proj 0 (P.feedbackMask R i j) x).getD (R.slot t) false := by
  by_cases lo : R.offset i ≤ t
  · simpa only [List.append_nil] using P.feedback_current h s hi hj lo ht [] x
  · simp only [feedbackMask, feedbackBase, readMask, beforeEraseMask, beforeU4Mask,
      List.append_assoc]
    exact P.feedback_past h s hi.le (lt_of_not_ge lo) _ x

#print axioms feedback_history

end Shor.VE2.Native.Installed
