import ForShor.Extensions.VE2.NativeCausal
import ForShor.Extensions.VE2.LoweredWinSim
import ForShor.Extensions.VE2.ParticipantTape
import ForShor.Extensions.VE2.M1FlagBlock

/-! Serialize the dynamic execution's virtual records in chronological order,
dropping the unused guard addresses from both the log and the projection mask. -/
namespace Shor.VE2.Native.M1

def skipped (R : RunLayout) (x : Record) (j : ℕ) : Bool :=
  (List.range R.sched.length).any fun i =>
    !(x.getD (R.oFlag i) false) && decide (R.oFlag i + 1 ≤ j ∧ j < R.oFlag i + 1 + R.u4B.numMeas)

open Participant.Tape

/-- Locate the retained flag and its auxiliary block on the executed tape. -/
theorem flag_block_on {R : RunLayout} (fit : EraseFits R) (slots : R.Slots)
    {i : ℕ} (hi : i < R.sched.length) :
    R.oFlag i = (front R i).length ∧ ∃ tail,
      mask R R.sched.length = front R i ++ false ::
        (List.replicate R.u4B.numMeas true ++ tail) := by
  refine ⟨(slots.flag i hi).trans (front_size fit hi).1.symm, ?_⟩
  obtain ⟨t, ht⟩ := split_mask R hi
  rw [mask_succ, tail_eq] at ht
  refine ⟨List.replicate (R.qftP R.workQ).numMeas true ++
    List.replicate R.bank.width false ++
    List.replicate (eraseAndSlots (R.A (R.sched.getD i 0)).width) true ++
    List.replicate (R.sched.getD i 0) false ++ t, ?_⟩
  simp only [ht, back, middle, List.replicate_add, List.append_assoc,
    List.cons_append, List.nil_append]

theorem skipped_aux_on {R : RunLayout} (fit : EraseFits R) (slots : R.Slots)
    {x : Record} {j : ℕ} (hj : skipped R x j = true) :
    (mask R R.sched.length)[j]? = some true := by
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp hj
  obtain ⟨flag, t, block⟩ := flag_block_on fit slots (List.mem_range.mp hi)
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
  exact (flag_block_bits flag block).2 j bounds.1 bounds.2

/-- A skipped address is in the first part of the post-flag auxiliary block,
not in the subsequent 60,696 work-QFT slots, the bank or the readout. -/
theorem skipped_aux {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} (h : R.Linked S)
    {x : Record} {j : ℕ} (hj : skipped R x j = true) : (Slots.pattern 157)[j]? = some true := by
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp hj
  have hi' := List.mem_range.mp hi
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
  have route := (Slots.route_iff h.shape).mp h.slots
  have hn : R.u4B.numMeas = 1437149 := Slots.correction_count h.shape
  rw [route.oFlag i hi', hn] at bound
  have len : R.sched.length = 157 := by rw [h.shape.sched, sched31_length]
  obtain ⟨tail, ht⟩ := Slots.split_pattern (show i < 157 by omega)
  let a := Slots.front i ++ [false]
  have ha : a.length = Slots.flag i + 1 := by
    unfold a
    rw [List.length_append, (Slots.front_size i).1, List.length_singleton]
  have block : Slots.pattern 157 = a ++ (List.replicate 1497845 true ++
      (List.replicate 524288 false ++ List.replicate (Slots.after i) true ++
        List.replicate (Slots.width i) false ++ tail)) := by
    simp only [ht, a, Slots.front, Slots.block, List.append_assoc]
  rw [block, List.getElem?_append_right (by omega), List.getElem?_append_left (by
    rw [List.length_replicate]; omega)]
  rw [List.getElem?_replicate, ite_eq_left (by omega)]

/-- Consume the virtual mask and the measured outcomes together. `dropAt` is
computed from the unmodified histories so every guard reads its own flag. -/
def pack (dropAt : ℕ → Bool) : ℕ → List Bool → Record → List Bool × Record
  | _, [], _ => ([], [])
  | _, _ :: _, [] => ([], [])
  | j, aux :: rest, v :: xs =>
    let p := pack dropAt (j + 1) rest xs
    if dropAt j then p else (aux :: p.1, v :: p.2)

theorem pack_keeps (dropAt : ℕ → Bool) (j : ℕ) (mask : List Bool) (x : Record)
    (safe : ∀ k, dropAt (j + k) = true → mask[k]? = some true) :
    keepMain (pack dropAt j mask x).1 (pack dropAt j mask x).2 = keepMain mask x := by
  induction mask generalizing j x with
  | nil => rfl
  | cons aux rest ih =>
    cases x with
    | nil => rfl
    | cons v xs =>
      have tail := ih (j+1) xs (fun k hk => by
        simpa only [List.getElem?_cons_succ] using safe (k+1) (by rwa [show j + (k+1) = j+1+k by omega]))
      cases hd : dropAt j with
      | false => simp only [pack, hd, Bool.false_eq_true, ite_false, keepMain, tail]
      | true =>
        have ha : aux = true := Option.some.inj (safe 0 hd)
        simpa only [pack, hd, ha, ite_true, keepMain] using tail

def shortProject (R : RunLayout) (x : Record) : Record :=
  let p := pack (skipped R x) 0 (Slots.pattern 157) x
  keepMain p.1 p.2

theorem shortProject_eq {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} (h : R.Linked S) :
    shortProject R = proj 0 (Slots.pattern 157) := by
  funext x
  simpa only [shortProject, proj, List.take_zero, List.drop_zero, List.nil_append] using
    pack_keeps (skipped R x) 0 (Slots.pattern 157) x (fun k hk => skipped_aux h (x := x) (by simpa using hk))

end Shor.VE2.Native.M1
