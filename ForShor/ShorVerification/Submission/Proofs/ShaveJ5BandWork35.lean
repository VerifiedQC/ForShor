import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ApproxQFT.Proofs.PhaseResidual

/-! The PP-19bk work-family allowance at the resolved cut, without computing
large recursive rationals in the kernel or assuming the result of the printer. -/

namespace Hybrid.J5Aqft.BandMerge

open ArithmeticAQFT QftBand

private theorem rem_scale (w t x : ℕ) : x % 2 ^ (w - min w t) * 2 ^ t ≤ 2 ^ w := by
  by_cases h : w ≤ t
  · rw [min_eq_left h, Nat.sub_self, pow_zero, Nat.mod_one, zero_mul]
    exact Nat.zero_le _
  rw [min_eq_right (le_of_not_ge h)]
  refine (Nat.mul_le_mul_right _ (Nat.mod_lt x (show 0 < 2 ^ (w-t) by positivity)).le).trans ?_
  rw [← pow_add, Nat.sub_add_cancel (le_of_not_ge h)]

private theorem omitted_turns (a b t : ℕ) :
    phaseResidual a b (min a t) (min b t) ≤ 2 / 2 ^ t := by
  unfold phaseResidual
  rw [div_le_div_iff₀ (by positivity) (by positivity), residual_expansion]
  let x := 2 ^ a - 1
  let y := 2 ^ b - 1
  let u := highPart a (min a t) x
  have hu : u ≤ 2 ^ a := (highPart_le _ _ _).trans (Nat.sub_le _ _)
  have hy : y ≤ 2 ^ b := Nat.sub_le _ _
  have hn : (u * (y % 2 ^ (b - min b t)) + (x % 2 ^ (a - min a t)) * y) * 2 ^ t ≤ 2 * 2 ^ (a + b) := by
    rw [add_mul, mul_assoc, mul_right_comm (x % _), two_mul, pow_add]
    exact Nat.add_le_add (Nat.mul_le_mul hu (rem_scale b t y)) (Nat.mul_le_mul (rem_scale a t x) hy)
  exact_mod_cast hn

/-- A split contributes at most `2 / 2^t` turns, and below the first `d` levels
all node widths are at most `2*t`, so their residuals vanish. -/
theorem tail_le (t d n : ℕ) (h : n ≤ 2 ^ d * (2 * t)) :
    ctTail n t ≤ ((2 : ℚ) ^ d - 1) * (2 / 2 ^ t) := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero, one_mul] at h
    rw [ctTail_full n t (by omega)]
    simp
  | succ d ih =>
    rw [pow_succ, mul_right_comm] at h
    rw [ctTail]
    split
    · refine (add_le_add (add_le_add (ih (n-n/2) (by omega)) (omitted_turns _ _ t))
        (ih (n/2) (by omega))).trans_eq ?_
      rw [pow_succ]
      ring
    · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)

/-- For the measured work census, even the coarser six-level bound fits 1/4000.
This certifies sufficiency of 35; the resolver's minimality is a separate check. -/
theorem work35 {width rounds : ℕ} (hw : width ≤ 2347) (hr : rounds ≤ 4096) :
    0 < (35 : ℕ) ∧ familyBound [(width, 2 * rounds)] 35 ≤ 1 / 4000 := by
  refine ⟨by decide, ?_⟩
  have ht := tail_le 35 6 width (hw.trans (by decide))
  have hb := (min_le_right 2 ((44 : ℚ) / 7 * ctTail width 35)).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hc : ((2 * rounds : ℕ) : ℚ) ≤ 8192 := by exact_mod_cast (show 2 * rounds ≤ 8192 by omega)
  simp only [familyBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (mul_le_mul hc hb (ctBound_nonneg width 35) (by norm_num)).trans ?_
  norm_num

end Hybrid.J5Aqft.BandMerge
