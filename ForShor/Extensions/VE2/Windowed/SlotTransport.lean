import ForShor.Extensions.VE2.Windowed.SlotDefs

namespace Shor.VE2.Native.Installed

variable (P : Installed) (R : RunLayout)

/- 1. Window ownership and all three public addresses. -/
theorem completed_take (ws : List ℕ) (i j : ℕ) (hi : i < ws.length)
    (hj : j < ws.getD i 0) : completed ws ((ws.take i).sum + j) = i := by
  induction i generalizing ws with
  | zero =>
    cases ws with
    | nil => simp at hi
    | cons w ws =>
      have h : j < w := by simpa [List.getD] using hj
      simp [completed, h]
  | succ i ih =>
    cases ws with
    | nil => simp at hi
    | cons w ws =>
      have hi' : i < ws.length := by simpa using hi
      have hj' : j < ws.getD i 0 := by simpa [List.getD] using hj
      rw [List.take_succ_cons, List.sum_cons, completed]
      split
      · omega
      · rw [show w + (ws.take i).sum + j - w = (ws.take i).sum + j by omega,
          ih ws hi' hj']

theorem flag_index (i : ℕ) :
    (P.retime R).oFlag i = R.oFlag i + (P.privatePrefix i + P.beforeFlag i) := by
  rfl

theorem erase_index (i : ℕ) :
    (P.retime R).oErase i = R.oErase i + (P.privatePrefix i + P.privateWidth i) := by
  simp [retime, privatePrefix]

theorem bit_index (i j : ℕ) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0) :
    (P.retime R).slot (R.offset i + j) =
      R.slot (R.offset i + j) + P.privatePrefix (i + 1) := by
  simp only [retime, RunLayout.offset, completed_take R.sched i j hi hj]

/- 2. Record transport, instantiated by rewriting the three indices above. -/
theorem InsertBefore.length_eq {n : ℕ} {a b : Record} (h : InsertBefore n a b) :
    b.length = a.length + n := by
  induction h with
  | start => rfl
  | step h pub extra ih =>
    simp only [List.length_append]
    omega

theorem inserted_getD {n o : ℕ} {a b : Record} (h : InsertBefore n a b)
    (ho : a.length = o) (tail : Record) (d : Bool) :
    (b ++ tail).getD (o + n) d = (a ++ tail).getD o d := by
  have at_cut (xs : List Bool) : (xs ++ tail).getD xs.length d = tail.getD 0 d := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [List.getD] using ih
  rw [← ho, ← h.length_eq, at_cut b, at_cut a]

theorem inserted_block {n o : ℕ} {a b : Record} (h : InsertBefore n a b)
    (ho : a.length = o) (tail : Record) (len : ℕ) :
    slotBlock (o + n) len (b ++ tail) = slotBlock o len (a ++ tail) := by
  rw [← ho, ← h.length_eq]
  simp [slotBlock, List.drop_left]

#print axioms completed_take
#print axioms bit_index
#print axioms inserted_getD
#print axioms inserted_block

end Shor.VE2.Native.Installed
