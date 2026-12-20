import ForShor.Extensions.VE2.LoweredWinSim
import ForShor.Extensions.VE2.NativeProject
import ForShor.Extensions.VE2.NativeRaw
import ForShor.Extensions.VE2.ParticipantSchedule

/-! Raw and retained record positions for the schedule carried by the executed layout.
`true` deletes an auxiliary outcome. The flag, bank and readout survive in that order. -/

namespace Shor.VE2.Native.Participant.Tape

variable (R : RunLayout)

def mask (m : ℕ) : List Bool :=
  (List.range m).flatMap fun i => winTail R i ++ List.replicate (R.sched.getD i 0) false

def compact (m : ℕ) : ℕ := R.offset m + m * (1 + R.bank.width)

theorem mask_succ (i : ℕ) :
    mask R (i + 1) = mask R i ++ winTail R i ++ List.replicate (R.sched.getD i 0) false := by
  simp [mask, List.range_succ, List.append_assoc]

theorem tail_kept (i : ℕ) : nMain (winTail R i) = 1 + R.bank.width := by
  simp only [winTail, nMain_append, nMain_replicate_true, nMain_replicate_false,
    nMain_single_false, Nat.zero_add, Nat.add_zero]

variable {R} {i m : ℕ}

theorem mask_kept (hm : m ≤ R.sched.length) : nMain (mask R m) = compact R m := by
  induction m with
  | zero => simp [mask, nMain_nil, compact, RunLayout.offset]
  | succ m ih =>
    rw [mask_succ, nMain_append, nMain_append, tail_kept, nMain_replicate_false,
      ih (Nat.le_of_succ_le hm), compact, compact, R.offset_next hm, Nat.succ_mul]
    omega

theorem total_kept (R : RunLayout) :
    nMain (mask R R.sched.length) = R.sched.sum + R.sched.length * (1 + R.bank.width) := by
  rw [mask_kept le_rfl, compact, RunLayout.offset, List.take_length]

/-- Only the erase count requires a width and a helper bound. -/
def EraseFits (R : RunLayout) : Prop :=
  ∀ i < R.sched.length,
    let c := R.sched.getD i 0
    2 ≤ (R.A c).width ∧ (R.A c).width - (R.A c).width / 2 ≤ (R.eAnc c).width + 1

theorem eraseFits_of_fits (hw : R.FixedHardware) (fit : FitsWindows R.sched) : EraseFits R := by
  intro i hi
  have mem : R.sched.getD i 0 ∈ R.sched := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨lo, high⟩ := fit.2 _ mem
  have pool : R.pool.width = 27 := hw.pool
  have hp : 16395 ≤ R.hp.width := hw.hp
  have limit : 2 ^ (R.sched.getD i 0 / 2 + 1) ≤ (16384 : ℕ) :=
    Nat.pow_le_pow_right (by decide) (show R.sched.getD i 0 / 2 + 1 ≤ 14 by omega)
  simp only [RunLayout.A, RunLayout.eAnc, RunLayout.width_take, RunLayout.width_drop,
    pool, min_eq_left high]
  constructor <;> omega

theorem u4_count (R : RunLayout) (i : ℕ) : (R.u4P i).numMeas = 1 + R.u4B.numMeas := by
  change (R.u4P i).numMeas = 1 + (Slots.correction R).numMeas
  rw [← Slots.wire_count, Slots.u4_wires, List.length_append, List.length_singleton,
    Slots.wire_count]

theorem erase_count (h : EraseFits R) (hi : i < R.sched.length) :
    (R.eraseP i (R.sched.getD i 0)).numMeas =
      R.bank.width + eraseAndSlots (R.A (R.sched.getD i 0)).width := by
  rw [← Slots.wire_count, Slots.erase_stream, List.length_append, Slots.wire_count,
    ← Reg.width, Slots.recovery]
  let c := R.sched.getD i 0
  exact congrArg (R.bank.width + ·) (Slots.fix_count (R.A c) R.bank (R.eOh c) (R.eAnc c)
    (R.B i) (R.oErase i) (h i hi).1 (h i hi).2).1

theorem readout_count (R : RunLayout) (c p : ℕ) : (R.readoutP c p).numMeas = c := by
  rw [← Slots.wire_count]
  change (Slots.wires (NProg.toX ((List.range c).flatMap (Slots.bitOps R c p)))).length = c
  rw [Slots.readout_wires, List.length_map, List.length_range]

theorem tail_length (h : EraseFits R) (hi : i < R.sched.length) :
    (winTail R i).length = R.beforeBits i := by
  rw [RunLayout.beforeBits, RunLayout.beforeErase, u4_count, erase_count h hi]
  simp only [winTail, RunLayout.beforeFlag, RunLayout.u4B, List.length_append,
    List.length_replicate, List.length_singleton, Nat.add_assoc]

theorem mask_length (h : EraseFits R) (hm : m ≤ R.sched.length) :
    (mask R m).length = R.rawStart m := by
  induction m with
  | zero => simp [mask, RunLayout.rawStart]
  | succ m ih =>
    rw [mask_succ, List.length_append, List.length_append, List.length_replicate,
      ih (Nat.le_of_succ_le hm), tail_length h hm, R.rawStart_succ, RunLayout.rawBits]

theorem proj_length (h : EraseFits R) (hm : m ≤ R.sched.length) {x : Record}
    (hx : x.length = R.rawStart m) : (proj 0 (mask R m) x).length = compact R m := by
  rw [length_proj (by rw [Nat.zero_add, mask_length h hm, hx]), Nat.zero_add, mask_kept hm]

/-- Compare the mask to actual raw and compact prefix programs. -/
theorem prefix_counts {η : ℝ} {S : ℕ → Setup η} (h : EraseFits R) (a : Run.Aligned S R)
    (hm : m ≤ R.sched.length) (ideal : Bool) :
    ((List.range m).flatMap fun i => RunLayout.writes (R.window i).toX).length = (mask R m).length ∧
    (Run.chain ((Run.body S R.sched.length ideal).take m)).numMeas = nMain (mask R m) := by
  rw [R.prefix_length, mask_length h hm, Run.prefix_count S ideal hm, mask_kept hm]
  exact ⟨rfl, Run.flag_eq a hm⟩

theorem win_offsets (h : EraseFits R) (s : R.Slots) (hi : i < R.sched.length) :
    R.oFlag i = 0 + (mask R i).length + R.beforeFlag i ∧
    R.oErase i = 0 + (mask R i).length + (R.beforeFlag i + 1 + R.u4B.numMeas +
      (R.qftP R.workQ).numMeas) := by
  rw [s.flag i hi, s.erase i hi, mask_length h hi.le, Nat.zero_add,
    RunLayout.rawFlag, RunLayout.rawErase, RunLayout.beforeErase, u4_count,
    Nat.add_assoc (R.beforeFlag i) 1 R.u4B.numMeas]
  exact ⟨rfl, rfl⟩

/-! The three cuts immediately before a retained group. -/

def front (R : RunLayout) (i : ℕ) := mask R i ++ List.replicate (R.beforeFlag i) true

def middle (R : RunLayout) (i : ℕ) :=
  front R i ++ [false] ++ List.replicate (R.u4B.numMeas + (R.qftP R.workQ).numMeas) true

def back (R : RunLayout) (i : ℕ) :=
  middle R i ++ List.replicate R.bank.width false ++
    List.replicate (eraseAndSlots (R.A (R.sched.getD i 0)).width) true

theorem tail_eq (R : RunLayout) (i : ℕ) : mask R i ++ winTail R i = back R i := by
  simp only [winTail, back, middle, front, RunLayout.beforeFlag, RunLayout.u4B,
    List.replicate_add, List.append_assoc]

theorem front_size (h : EraseFits R) (hi : i < R.sched.length) :
    (front R i).length = R.rawFlag i ∧ nMain (front R i) = compact R i := by
  simp only [front, List.length_append, List.length_replicate, nMain_append,
    nMain_replicate_true, Nat.add_zero, mask_length h hi.le, mask_kept hi.le,
    RunLayout.rawFlag, and_self]

theorem middle_size (h : EraseFits R) (hi : i < R.sched.length) :
    (middle R i).length = R.rawErase i ∧ nMain (middle R i) = compact R i + 1 := by
  simp only [middle, List.length_append, List.length_replicate, List.length_singleton,
    nMain_append, nMain_single_false, nMain_replicate_true, Nat.add_zero,
    (front_size h hi).1, (front_size h hi).2, RunLayout.rawFlag, RunLayout.rawErase,
    RunLayout.beforeErase, u4_count, Nat.add_assoc, and_self]

theorem back_size (h : EraseFits R) (hi : i < R.sched.length) :
    (back R i).length = R.rawBits i ∧ nMain (back R i) = compact R i + 1 + R.bank.width := by
  rw [← tail_eq, List.length_append, mask_length h hi.le, tail_length h hi, RunLayout.rawBits,
    nMain_append, mask_kept hi.le, tail_kept, Nat.add_assoc (compact R i) 1]
  exact ⟨rfl, rfl⟩

theorem split_mask (R : RunLayout) (hi : i < m) : ∃ t, mask R m = mask R (i + 1) ++ t := by
  have e : List.range m = List.range (i + 1) ++ (List.range m).drop (i + 1) := by
    simpa only [List.take_range, min_eq_left (show i + 1 ≤ m from hi)] using
      (List.take_append_drop (i + 1) (List.range m)).symm
  unfold mask
  rw [e, List.flatMap_append]
  exact ⟨_, rfl⟩

/-- Tape while readout is in progress, including both endpoints. -/
def live (R : RunLayout) (i j : ℕ) := back R i ++ List.replicate j false

theorem live_at (h : EraseFits R) (hi : i < R.sched.length) {j : ℕ}
    (hj : j ≤ R.sched.getD i 0) :
    (live R i j).length = R.rawBits i + j ∧
    nMain (live R i j) = compact R i + 1 + R.bank.width + j ∧
    ∃ t, mask R R.sched.length = live R i j ++ t := by
  obtain ⟨t, ht⟩ := split_mask R hi
  rw [mask_succ, tail_eq] at ht
  unfold live
  rw [List.length_append, List.length_replicate, nMain_append, nMain_replicate_false,
    (back_size h hi).1, (back_size h hi).2]
  refine ⟨rfl, rfl, List.replicate (R.sched.getD i 0 - j) false ++ t, ?_⟩
  rw [ht, List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate j false),
    ← List.replicate_add, Nat.add_sub_of_le hj]

/-- Projection at any completed window of a prefix, even on a short input record. -/
theorem project_at (h : EraseFits R) (hm : m ≤ R.sched.length) (hi : i < m) (x : Record) :
    let y := proj 0 (mask R m) x
    y.getD (compact R i) false = x.getD (R.rawFlag i) false ∧
    (∀ j < R.bank.width, y.getD (compact R i + 1 + j) false = x.getD (R.rawErase i + j) false) ∧
    (∀ j < R.sched.getD i 0, y.getD (compact R i + 1 + R.bank.width + j) false =
      x.getD (R.rawBits i + j) false) := by
  obtain ⟨t, ht⟩ := split_mask R hi
  have hr := lt_of_lt_of_le hi hm
  rw [mask_succ, tail_eq] at ht
  simp only [proj, List.take_zero, List.drop_zero, List.nil_append, ht]
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [back, middle]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← (front_size h hr).2, ← (front_size h hr).1, Slots.retained]
  · rw [back, List.append_assoc (middle R i ++ _), List.append_assoc (middle R i ++ _),
      ← (middle_size h hr).2, ← (middle_size h hr).1, Slots.inside _ _ _ hj]
  · rw [← (back_size h hr).2, ← (back_size h hr).1, Slots.inside _ _ _ hj]

theorem with_run {η : ℝ} {S : ℕ → Setup η} (h : EraseFits R) (a : Run.Aligned S R)
    (s : R.Slots) (hi : i < R.sched.length) (x : Record) :
    let y := proj 0 (mask R R.sched.length) x
    y.getD (Run.flag S i) false = x.getD (R.oFlag i) false ∧
    (∀ j < (Run.bank S i).width, y.getD (Run.erase S i + j) false = x.getD (R.oErase i + j) false) ∧
    (∀ j < (Run.addr S i).width, y.getD (Run.pos S R.sched.length (Run.offset S i + j)) false =
      x.getD (R.slot (Run.offset S i + j)) false) := by
  dsimp only
  have hf : Run.flag S i = compact R i := Run.flag_eq a hi.le
  have e := project_at h le_rfl hi x
  rw [Run.erase, hf, a.bank_eq i hi, Run.width_eq a hi, s.flag i hi, s.erase i hi]
  refine ⟨e.1, e.2.1, fun j hj => ?_⟩
  rw [Run.pos_at S hi (by rwa [Run.width_eq a hi]), Run.erase, hf, a.bank_eq i hi,
    Run.offset_eq a hi.le, s.bit i hi j hj]
  exact e.2.2 j hj

end Shor.VE2.Native.Participant.Tape
