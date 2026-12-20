import ForShor.Extensions.VE2.Windowed.MaskDefs

namespace Shor.VE2.Native.Installed

theorem shared_read (a b : List Bool) (x : Record) {j w : ℕ} (hj : j < w) :
    x.getD (a.length + j) false =
      (proj 0 (a ++ List.replicate w false ++ b) x).getD (nMain a + j) false := by
  simpa only [proj, List.take_zero, List.drop_zero, List.nil_append] using
    (Slots.inside a b x hj).symm

theorem shared_block (a b : List Bool) (x : Record) (w : ℕ) :
    slotBlock a.length w x =
      slotBlock (nMain a) w (proj 0 (a ++ List.replicate w false ++ b) x) := by
  simp only [slotBlock, proj, List.take_zero, List.drop_zero, List.nil_append]
  induction a generalizing x with
  | nil =>
    simp only [List.nil_append, List.length_nil, nMain_nil, List.drop_zero]
    induction w generalizing x with
    | zero => simp
    | succ w ih =>
      cases x with
      | nil => simp [List.replicate_succ, keepMain]
      | cons y x =>
        simp only [List.replicate_succ, List.cons_append, keepMain, Bool.false_eq_true,
          if_false, List.take_succ_cons, ih x]
  | cons t a ih =>
    cases x with
    | nil => simp [keepMain]
    | cons y x =>
      cases t <;> simp only [List.length_cons, List.cons_append, keepMain,
        nMain_cons_true, nMain_cons_false, Bool.false_eq_true, if_false, if_true,
        List.drop_succ_cons, ih x]

open Participant.Tape

theorem splice_counts (P : Installed) (R : RunLayout) (h : EraseFits R)
    {m : ℕ} (hm : m ≤ R.sched.length) :
    nMain (P.spliceMask R m) = R.rawStart m ∧
    (P.spliceMask R m).length = R.rawStart m + P.privatePrefix m := by
  induction m with
  | zero => simp [spliceMask, nMain_nil, RunLayout.rawStart, privatePrefix]
  | succ i ih =>
    obtain ⟨main, len⟩ := ih (Nat.le_of_succ_le hm)
    rw [spliceMask, R.rawStart_succ, RunLayout.rawBits, RunLayout.beforeBits,
      RunLayout.beforeErase, Participant.Tape.u4_count, Participant.Tape.erase_count h hm]
    simp only [readMask, beforeEraseMask, beforeU4Mask, nMain_append,
      nMain_single_false, nMain_replicate_true, nMain_replicate_false,
      List.length_append, List.length_singleton, List.length_replicate, main, len,
      privatePrefix, privateWidth, beforeFlag, RunLayout.beforeFlag]
    constructor <;> omega

#print axioms shared_read
#print axioms shared_block
#print axioms splice_counts

end Shor.VE2.Native.Installed
