/- VE-2 V7', by hand. Slot numbering for the record order of Setup.idealX / winX:
one flag outcome and the whole measured bank precede each window's readout. -/
import ForShor.Extensions.VE2.MGateXLaws

namespace Shor.VE2.Readout

/-- Shift only physical indices at or after the insertion point. -/
def shift (k ℓ i : ℕ) : ℕ := if i < k then i else i + ℓ

theorem getD_shift {k ℓ : ℕ} {r z : Record} (hz : z.length = ℓ) (hr : k ≤ r.length) (i : ℕ) :
    (ins k z r).getD (shift k ℓ i) false = r.getD i false := by
  unfold shift
  split_ifs with hi
  · exact getD_ins hr z hi false
  · have hlen : (r.take k ++ z).length = k + ℓ := by
      rw [List.length_append, List.length_take_of_le hr, hz]
    unfold ins
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_drop, hlen,
      show k + (i + ℓ - (k + ℓ)) = i by omega]

variable (A bank : ℕ → Reg)

/-- Physical position of window `i`'s flag. -/
def flagSlot (i : ℕ) : ℕ := W1.windowOffset A i + ∑ u ∈ Finset.range i, (1 + (bank u).width)

/-- Logical-to-physical map after inserting the first `M` auxiliary blocks. -/
def slots : ℕ → ℕ → ℕ
  | 0 => id
  | i + 1 => shift (flagSlot A bank i) (1 + (bank i).width) ∘ slots i

private theorem offset_succ (i : ℕ) :
    W1.windowOffset A (i + 1) = W1.windowOffset A i + (A i).width :=
  Finset.sum_range_succ _ _

private theorem flagSlot_succ (i : ℕ) :
    flagSlot A bank (i + 1) = flagSlot A bank i + (1 + (bank i).width) + (A i).width := by
  unfold flagSlot
  rw [offset_succ, Finset.sum_range_succ]
  omega

private theorem slots_tail (i t : ℕ) :
    slots A bank i (W1.windowOffset A i + t) = flagSlot A bank i + t := by
  induction i generalizing t with
  | zero => simp [slots, W1.windowOffset, flagSlot]
  | succ i ih =>
    rw [offset_succ, Nat.add_assoc, slots, Function.comp_apply, ih, flagSlot_succ]
    unfold shift
    split <;> omega

/-- For every actual readout bit, even with varying bank and window widths, the
map skips precisely the flag and bank slots. Later insertions cannot move it. -/
theorem slots_at {M i t : ℕ} (hi : i < M) (ht : t < (A i).width) :
    slots A bank M (W1.windowOffset A i + t) = flagSlot A bank i + (1 + (bank i).width) + t := by
  have h : i + 1 ≤ M := hi
  clear hi
  induction M, h using Nat.le_induction with
  | base =>
    rw [slots, Function.comp_apply, slots_tail]
    unfold shift
    split <;> omega
  | succ M h ih =>
    have hmono : Monotone (flagSlot A bank) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [flagSlot_succ]
      omega
    have hm := hmono h
    rw [flagSlot_succ] at hm
    rw [slots, Function.comp_apply, ih, shift]
    split <;> omega

end Shor.VE2.Readout

/-- info: 'Shor.VE2.Readout.slots_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.slots_at
