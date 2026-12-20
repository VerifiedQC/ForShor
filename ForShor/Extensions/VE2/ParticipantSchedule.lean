import ForShor.Extensions.VE2.LoweredRunT

/-! Source-model T for a participant's ordered schedule. The layout uses the existing
IF arithmetic and fixed address pool. No recovery, error or peak claim is made here. -/

namespace Shor.VE2.Native

/-- The seven-bit swap network borrows the first unary-iteration helper. At width
eight the high address exists, but the helper register has length zero. -/
def FitsWindows (widths : List ℕ) : Prop :=
  widths.sum = 4096 ∧ ∀ c ∈ widths, 9 ≤ c ∧ c ≤ 27

/-- The low bit of a window's lookup address counts bits in later windows, while
the feedback offset counts bits already processed. This is the index used in `ForInstance`. -/
theorem RunLayout.provider_suffix (R : RunLayout) (i : ℕ) (hi : i < R.sched.length) :
    R.sched.sum - R.offset i - R.sched.getD i 0 = (R.sched.drop (i + 1)).sum := by
  have split := congrArg List.sum (List.take_append_drop (i + 1) R.sched)
  rw [List.sum_append, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton] at split
  rw [RunLayout.offset, List.getD_eq_getElem _ _ hi]
  omega

/-- Joining adjacent windows does not reset the history used by the feedback rotations. -/
theorem rdTF_append (p c : ℕ) : rdTF (p + c) 0 = rdTF p 0 + rdTF c p := by
  simp only [rdTF, List.range_add, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, Nat.zero_add]

theorem readout_prefix (ws : List ℕ) (n : ℕ) (hn : n ≤ ws.length) :
    ((List.range n).map fun i => rdTF (ws.getD i 0) ((ws.take i).sum)).sum =
      rdTF (ws.take n).sum 0 := by
  induction n with
  | zero => simp [rdTF]
  | succ i ih =>
    have hi : i < ws.length := hn
    rw [List.range_succ, List.map_append, List.sum_append, ih hi.le, List.map_singleton,
      List.take_succ_eq_append_getElem hi, List.sum_append, List.getD_eq_getElem _ _ hi]
    simp only [List.sum_singleton, rdTF_append]

/-- Sum over the same 4096 chronological bits regardless of how they were grouped. -/
theorem readout_schedule (ws : List ℕ) (h : ws.sum = 4096) :
    ((List.range ws.length).map fun i => rdTF (ws.getD i 0) ((ws.take i).sum)).sum = 12119450 := by
  rw [readout_prefix ws _ le_rfl, List.take_length, h]
  have fixed := readout_prefix sched31 157 (by rw [sched31_length])
  rw [readout_total, TCount.sf_readout, List.take_of_length_le sched31_length.le,
    show sched31.sum = 4096 by decide +kernel] at fixed
  exact fixed.symm

/-- A small kernel evaluator. Only unary lookup and measured erase vary with the address. -/
def compactWindowT (c : ℕ) : ℕ :=
  48202928 + 4 * (2 ^ (c - 7) - 2) + 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4)

theorem winTF_compact : winTF = compactWindowT := by
  funext c
  have fixed := winTF_26
  unfold winTF TCount.lookupT TCount.eraseT at fixed ⊢
  unfold compactWindowT
  norm_num at fixed
  omega

/-- Execution cost, including the catalyst and its inverse exactly once. -/
def scheduleT (ws : List ℕ) : ℕ := 3917 + ((ws.map compactWindowT).sum + 12119450) + 3917

/-- A bound schedule is priced on its own lowered windows. `FixedHardware` constrains
only the hardware; the schedule need not be the one in the reference proof. -/
theorem RunLayout.schedule_tcount (R : RunLayout) (hw : R.FixedHardware) (fits : FitsWindows R.sched) :
    R.run.tcount = scheduleT R.sched := by
  have hcat : R.cat.width = 33 := hw.cat
  have cost : ∀ i ∈ List.range R.sched.length,
      ((fun w : NWindow => w.bodyT + w.readout.tcost) ∘ R.window) i =
        winTF (R.sched.getD i 0) + rdTF (R.sched.getD i 0) ((R.sched.take i).sum) := by
    intro i hi
    have mem : R.sched.getD i 0 ∈ R.sched := by
      rw [List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
      exact List.getElem_mem _
    obtain ⟨lo, high⟩ := fits.2 _ mem
    rw [Function.comp_apply, RunLayout.window_bodyT_for_width hw i (by omega) high]
    simp only [RunLayout.window, tcost_readoutP, RunLayout.offset]
  unfold NRun.tcount RunLayout.run
  dsimp only
  rw [(tcost_prepP R).1, (tcost_prepP R).2, hcat, List.map_map, List.map_congr_left cost,
    List.sum_map_add, map_range_getD R.sched 0 winTF, readout_schedule _ fits.1, prep_total, TCount.sf_cat,
    winTF_compact]
  rfl

end Shor.VE2.Native
