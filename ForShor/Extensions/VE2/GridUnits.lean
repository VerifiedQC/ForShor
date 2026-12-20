import ForShor.Extensions.VE2.GridSlice

namespace Shor.VE2.Native.Borrowed

open Shor.VE2.Leaf

/-- GRID: an absent bit contributes zero, including when A = 0. -/
theorem grid_qbit (A Y j : ℕ) :
    qbit A Y j = if j < A then (Y.testBit (A - 1 - j)).toNat else 0 := by
  by_cases hj : j < A
  · rw [ite_eq_left hj]
    let k := Y % 2 ^ (A - j) / 2 ^ (A - 1 - j)
    have hs : fpart A Y j * 2 = (k : ℚ) + fpart A Y (j + 1) := by
      simpa only [k, show 1 - (A - j) = 0 by omega, pow_zero, mul_one, pow_one,
        show A - j - 1 = A - 1 - j by omega] using (grid_slice A Y j 1).2
    have hq : qbit A Y j = k := by
      have hc : (qbit A Y j : ℚ) = (k : ℚ) := by
        linarith only [hs, sf_rows_fpart_succ A Y j]
      exact_mod_cast hc
    have ht : k.testBit 0 = Y.testBit (A - 1 - j) := by
      unfold k
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      simp [Nat.testBit_mod_two_pow, show A - 1 - j < A - j by omega]
    rw [← ht, ← hq]
    rcases (sf_N5 A Y j).2.2.2.1 with h | h <;> rw [h] <;> rfl
  · simp [ite_eq_right hj, qbit, sf_rows_fpart_of_le (Nat.le_of_not_lt hj)]

/-- GRID: half-up units before reduction, including the possible carry into bit b. -/
theorem grid_units (A Y i b : ℕ) :
    let d := A - i
    let kept := (Y % 2 ^ d / 2 ^ (d - b)) * 2 ^ (b - d)
    let units := kept + qbit A Y (i + b)
    rowRound A b i (fpart A Y i) * 2 ^ b = (units : ℚ) ∧ units ≤ 2 ^ b := by
  intro d kept units
  have hs : fpart A Y i * 2 ^ b = (kept : ℚ) + fpart A Y (i + b) :=
    (grid_slice A Y i b).2
  have hbit := (sf_N5 A Y (i + b)).2.2.2.1
  constructor
  · unfold rowRound
    split
    · have hf : ⌊fpart A Y i * 2 ^ b + 1 / 2⌋ = (units : ℤ) := by
        apply Int.floor_eq_iff.mpr
        unfold units
        rw [hs, Int.cast_natCast, Nat.cast_add]
        -- Twice the residual is the guard plus a new residual in [0, 1).
        have hx := sf_rows_fpart_succ A Y (i + b)
        have h0 := sf_rows_fpart_nonneg A Y (i + b + 1)
        have h1 := sf_rows_fpart_lt_one A Y (i + b + 1)
        rcases hbit with h | h <;> rw [h] at hx ⊢ <;> push_cast at hx ⊢ <;>
          constructor <;> linarith only [hx, h0, h1]
      rw [div_mul_cancel₀ _ (by positivity), hf, Int.cast_natCast]
    · have hle : A ≤ i + b := by omega
      rw [hs]
      simp [units, qbit, sf_rows_fpart_of_le hle]
  · have hk : kept < 2 ^ b := (grid_slice A Y i b).1
    unfold units
    omega

/-- GRID: unsigned half-weight contribution at the selected precision. -/
theorem grid_word33 (A Y i : ℕ) :
    let d := A - i
    let kept := (Y % 2 ^ d / 2 ^ (d - 32)) * 2 ^ (32 - d)
    let guardBit := if i + 32 < A then (Y.testBit (A - 1 - (i + 32))).toNat else 0
    word 33 (1 / 2 * rowRound A 32 i (fpart A Y i)) = ((kept + guardBit : ℕ) : ℤ) ∧
      kept + guardBit ≤ 2 ^ 32 := by
  intro d kept guardBit
  have hu := grid_units A Y i 32
  dsimp only at hu
  rw [grid_qbit] at hu
  refine ⟨?_, hu.2⟩
  have scale (t : ℚ) : 1 / 2 * t * 2 ^ 33 = t * 2 ^ 32 := by ring
  rw [word, scale, hu.1, ← Int.cast_natCast, Int.floor_intCast]

/-- The same all-ones slice with the low guard clear. -/
theorem grid_word33_no_carry :
    word 33 (1 / 2 * rowRound 33 32 0 (fpart 33 8589934590 0)) = 4294967295 := by
  exact (grid_word33 33 8589934590 0).1

/-- Setting just the guard carries into bit 32 of the unsigned word. -/
theorem grid_word33_carry :
    word 33 (1 / 2 * rowRound 33 32 0 (fpart 33 8589934591 0)) = 4294967296 := by
  exact (grid_word33 33 8589934591 0).1

end Shor.VE2.Native.Borrowed
