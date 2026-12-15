/- VE-2 V7', by hand against VE2l. NX:52–65 and OB:50–56. The dropped-distance
sum in Cutoff and the denominator-exponent sum in Budget count the same pairs. -/
import ForShor.Extensions.VE2.Cutoff
import ForShor.Extensions.VE2.BudgetTotal

namespace Shor.VE2.Readout

open Cutoff Budget

private theorem eom_succ {c L : ℕ} (h : c ≤ L) :
    eomSum (L + 1) c = eomSum L c + (1 / 2 ^ c - 1 / 2 ^ (L + 1)) := by
  rw [← sum_Icc_inv_pow (Nat.le_succ_of_le h)]
  unfold eomSum
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    rw [show L + 1 + 1 - k = L + 1 - k + 1 by omega, Nat.cast_add, Nat.cast_one, add_div]
  · simp

/-- `d = j − i` in the phase angle corresponds to `k = d + 1` in IF's turn budget. -/
theorem dropW_eq_eom (c L : ℕ) :
    ∑ j ∈ Finset.range L, dropW c j = 2 * eomSum L (c + 1) := by
  induction L with
  | zero => simp [eomSum]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : c + 1 ≤ L
    · rw [eom_succ h, dropW_eq (show c ≤ L by omega), pow_succ, pow_succ]
      ring
    · rw [dropW_of_le (by omega), add_zero]
      unfold eomSum
      rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
      simp

/-- Global bit indices continue across windows, even when the physical register is reused. -/
theorem sum_window_charge (A : ℕ → Reg) (M c : ℕ) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (A i).width,
      Real.pi * (dropW c (W1.windowOffset A i + j) : ℝ) =
    ∑ j ∈ Finset.range (W1.windowOffset A M), Real.pi * (dropW c j : ℝ) := by
  induction M with
  | zero => simp [W1.windowOffset]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, show W1.windowOffset A (i + 1) =
      W1.windowOffset A i + (A i).width from Finset.sum_range_succ _ _, Finset.sum_range_add]

/-- Exact link to `total_e_Hsyn`'s Eom term, with no rounding or slack. -/
theorem sum_window_charge_e (A : ℕ → Reg) (M : ℕ) (h : W1.windowOffset A M = 4096) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (A i).width,
      Real.pi * (dropW 25 (W1.windowOffset A i + j) : ℝ) = eomReal := by
  rw [sum_window_charge, h, ← Finset.mul_sum, ← Rat.cast_sum, dropW_eq_eom, Rat.cast_mul,
    Rat.cast_ofNat, eomReal, ← mul_assoc, mul_comm Real.pi]

end Shor.VE2.Readout

/-- info: 'Shor.VE2.Readout.sum_window_charge_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.sum_window_charge_e
