import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.LoweredWrites
import ForShor.Extensions.VE2.RunLayoutX
import ForShor.Extensions.VE2.ParticipantSchedule

/-! Link the ordered schedule of the executed native layout to the measured windows.
The write correspondence is structural; it does not compare branch probabilities. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout)

/-- Hardware and width admissibility are separate from correspondence. -/
structure LinkedOn (S : ℕ → Setup η) (ws : List ℕ) : Prop where
  sched : R.sched = ws
  slots : R.Slots
  window : ∀ i < R.sched.length, R.MatchWindow i (S i)

/-- Use the same suffix-indexed powers as `ForInstance`, on the actual run. -/
structure ForInstanceOn (S : ℕ → Setup η) (ws : List ℕ) (inst : ShorOrderFindingInstance) : Prop where
  linked : R.LinkedOn S ws
  modulus : R.N = inst.N
  powers : ∀ i < R.sched.length, ∀ j < R.sched.getD i 0,
    (S i).w.k j = inst.a ^ (2 ^ (R.sched.sum - R.offset i - R.sched.getD i 0 + j)) % inst.N

variable {R} {S : ℕ → Setup η} {ws : List ℕ}

theorem aligned_of_match (w : ∀ i < R.sched.length, R.MatchWindow i (S i)) :
    Run.Aligned S R := by
  refine ⟨?_, fun i hi => (w i hi).addr.symm, fun i hi => (w i hi).work.symm,
    fun i hi => (w i hi).flag.symm, fun i hi => (w i hi).bank.symm⟩
  intro i hi
  have hw := w i hi
  have he := hw.width
  rw [← hw.addr, A, Reg.width, Reg.take, List.length_take] at he
  exact he.trans_le (min_le_right _ _)

theorem LinkedOn.aligned (h : R.LinkedOn S ws) : Run.Aligned S R :=
  aligned_of_match h.window

theorem LinkedOn.offset_sum (h : R.LinkedOn S ws) : Run.offset S R.sched.length = ws.sum := by
  rw [Run.offset_eq h.aligned le_rfl, offset, List.take_length, h.sched]

theorem LinkedOn.length_eq (h : R.LinkedOn S ws) (total : ws.sum = 4096) :
    (∑ j ∈ Finset.range R.sched.length, (S j).w.A.width) = 4096 :=
  h.offset_sum.trans total

/-- The raw and compact slots write the same wire, even when their indices differ. -/
theorem LinkedOn.same_bit (h : R.LinkedOn S ws) (L : LowGate) {t : ℕ} (ht : t < ws.sum) :
    ∃ q, (writes R.run.toX)[R.slot t]? = some q ∧
      (Run.writes (Run.runX S R.sched.length L))[Run.pos S R.sched.length t]? = some q := by
  obtain ⟨i, hi, j, hj, rfl⟩ := Run.locate S (ht.trans_eq h.offset_sum.symm)
  refine ⟨Run.wire S i j, ?_, Run.writes_at_pos S L false hi hj⟩
  rw [Run.width_eq h.aligned hi] at hj
  rw [Run.offset_eq h.aligned hi.le, h.slots.readout hi hj, (Run.wire_eq h.aligned hi hj).2]
  rfl

theorem LinkedOn.same_aux (h : R.LinkedOn S ws) (L : LowGate) {i : ℕ} (hi : i < R.sched.length) :
    (writes R.run.toX)[R.oFlag i]? = some R.flag ∧
    ((writes R.run.toX).drop (R.oErase i)).take R.bank.width = R.bank.qubits ∧
    ∃ tail, (Run.writes (Run.runX S R.sched.length L)).drop (Run.flag S i) =
      R.flag :: (R.bank.qubits ++ tail) := by
  obtain ⟨tail, he⟩ := Run.writes_from_flag S L false hi
  rw [h.aligned.flag_eq i hi, h.aligned.bank_eq i hi] at he
  exact ⟨h.slots.flag_write hi, h.slots.bank_writes hi, _, he⟩

/-- Earlier logical bits have strictly earlier raw slots, also across windows. -/
theorem LinkedOn.prior (h : R.LinkedOn S ws) {u t : ℕ} (hu : u < t) (ht : t < ws.sum) :
    R.slot u < R.slot t := by
  obtain ⟨i, hi, j, hj, rfl⟩ := Run.locate S (ht.trans_eq h.offset_sum.symm)
  obtain ⟨k, hk, l, hl, rfl⟩ := Run.locate S ((hu.trans ht).trans_eq h.offset_sum.symm)
  rw [Run.width_eq h.aligned hi] at hj
  rw [Run.width_eq h.aligned hk] at hl
  rw [Run.offset_eq h.aligned hi.le, Run.offset_eq h.aligned hk.le] at hu ⊢
  rw [h.slots.bit i hi j hj, h.slots.bit k hk l hl]
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hm : Monotone R.rawStart := monotone_nat_of_le_succ fun n => by
      rw [rawStart_succ, rawBits]
      omega
    have hx := hm (show k + 1 ≤ i from hki)
    rw [rawStart_succ] at hx
    unfold rawBits at *
    omega
  · omega
  · have hx := R.offset_le (show i + 1 ≤ k from hik)
    rw [R.offset_next hi] at hx
    omega

/-- The old instance contract is exactly the fixed-hardware selected31 case. -/
theorem selected_iff {inst : ShorOrderFindingInstance} :
    R.ForInstance S inst ↔ R.FixedHardware ∧ R.ForInstanceOn S sched31 inst := by
  constructor
  · intro h
    have hs := h.linked.shape
    refine ⟨?_, ⟨⟨hs.sched, h.linked.slots, h.linked.window⟩, h.modulus, h.powers⟩⟩
    unfold FixedHardware
    rw [← hs.sched]
    exact hs
  · rintro ⟨hw, h⟩
    unfold FixedHardware at hw
    rw [← h.linked.sched] at hw
    exact ⟨⟨hw, h.linked.slots, h.linked.window⟩, h.modulus, h.powers⟩

end Shor.VE2.Native.RunLayout
