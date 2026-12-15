import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.LoweredWrites
import ForShor.Extensions.VE2.RunLayoutX

/-! Structural correspondence to the assembled measured program. The `Run.pos`
slot is in the compact trace; `R.slot` is in the raw trace. No claim about the
probability of the records is required to verify where each write lands. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout}

theorem Linked.aligned (h : R.Linked S) : Run.Aligned S R := by
  refine ⟨?_, fun i hi => (h.window i hi).addr.symm, fun i hi => (h.window i hi).work.symm,
    fun i hi => (h.window i hi).flag.symm, fun i hi => (h.window i hi).bank.symm⟩
  intro i hi
  have w := h.window i hi
  have he := w.width
  rw [← w.addr, A, Reg.width, Reg.take, List.length_take] at he
  exact he.trans_le (min_le_right _ _)

theorem Linked.same_bit (h : R.Linked S) (L : LowGate) {t : ℕ} (ht : t < 4096) :
    ∃ q, (writes R.run.toX)[R.slot t]? = some q ∧
      (Run.writes (Run.runX S R.sched.length L))[Run.pos S R.sched.length t]? = some q := by
  have hl : Run.offset S R.sched.length = 4096 := h.length_eq
  obtain ⟨i, hi, j, hj, rfl⟩ := Run.locate S (ht.trans_eq hl.symm)
  refine ⟨Run.wire S i j, ?_, Run.writes_at_pos S L false hi hj⟩
  rw [Run.width_eq h.aligned hi] at hj
  rw [Run.offset_eq h.aligned hi.le, h.slots.readout hi hj, (Run.wire_eq h.aligned hi hj).2]
  rfl

theorem Linked.same_aux (h : R.Linked S) (L : LowGate) {i : ℕ} (hi : i < R.sched.length) :
    (writes R.run.toX)[R.oFlag i]? = some R.flag ∧
    ((writes R.run.toX).drop (R.oErase i)).take R.bank.width = R.bank.qubits ∧
    ∃ tail, (Run.writes (Run.runX S R.sched.length L)).drop (Run.flag S i) =
      R.flag :: (R.bank.qubits ++ tail) := by
  obtain ⟨tail, he⟩ := Run.writes_from_flag S L false hi
  rw [h.aligned.flag_eq i hi, h.aligned.bank_eq i hi] at he
  exact ⟨h.slots.flag_write hi, h.slots.bank_writes hi, _, he⟩

/-- Feed-forward on earlier logical indices is causal in the raw program too. -/
theorem Linked.prior (h : R.Linked S) {u t : ℕ} (hu : u < t) (ht : t < 4096) :
    R.slot u < R.slot t := by
  have hl : Run.offset S R.sched.length = 4096 := h.length_eq
  obtain ⟨i, hi, j, hj, rfl⟩ := Run.locate S (ht.trans_eq hl.symm)
  obtain ⟨k, hk, l, hl', rfl⟩ := Run.locate S ((hu.trans ht).trans_eq hl.symm)
  rw [Run.width_eq h.aligned hi] at hj
  rw [Run.width_eq h.aligned hk] at hl'
  rw [Run.offset_eq h.aligned hi.le, Run.offset_eq h.aligned hk.le] at hu ⊢
  rw [h.slots.bit i hi j hj, h.slots.bit k hk l hl']
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hm : Monotone R.rawStart := monotone_nat_of_le_succ fun n => by
      rw [rawStart_succ, rawBits]; omega
    have hx := hm (show k + 1 ≤ i from hki)
    rw [rawStart_succ] at hx
    unfold rawBits at *
    omega
  · omega
  · have hx := R.offset_le (show i + 1 ≤ k from hik)
    rw [R.offset_next hi] at hx
    omega

/-- A compact-slot substitution fails even for the very first flag. -/
theorem Linked.not_compact (h : R.Linked S) : R.oFlag 0 ≠ Run.flag S 0 := by
  have hi : 0 < R.sched.length := by rw [h.shape.sched]; simp [sched31]
  rw [h.slots.flag 0 hi, rawFlag, beforeFlag, lookupP, lookupN, NProg.numMeas_append,
    Run.first_select h.shape, Run.flag_eq h.aligned hi.le]
  have ho : R.offset 0 = 0 := rfl
  omega

#print axioms Linked.same_bit
#print axioms Linked.same_aux
#print axioms Linked.prior
#print axioms Linked.not_compact
end Shor.VE2.Native.RunLayout
