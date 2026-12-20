import ForShor.Extensions.VE2.BorrowedGrid

namespace Shor.VE2.Native.Borrowed

open Leaf Grad

/-- Highest bit of the low `A - i` bits, zero for an empty slice. -/
def parityDigit (A Y i : ℕ) : ℕ :=
  let d := 2 ^ (A - i)
  2 * (Y % d) / d

/-- Unsigned row in units of `2⁻ᵇ`. Keep a possible carry into bit b. -/
def rowUnits (A b Y i : ℕ) : ℕ :=
  let k := A - i
  let d := 2 ^ k
  let r := Y % d
  if b < k then (2 * r * 2 ^ b + d) / (2 * d) else r * 2 ^ (b - k)

/-- Apply the two signs only after rounding the unsigned operand. -/
def signedUnits (wx A b Y : ℕ) (x : ℕ → Bool) (i : ℕ) : ℤ :=
  (if i + 1 = wx then (-1 : ℤ) else 1) * (if x i then (1 : ℤ) else -1) *
    (rowUnits A b Y i : ℤ)

/-- Executable signed addend from the encoder output, before modular reduction. -/
def leafWord (wx A b Y : ℕ) (x : ℕ → Bool) : ℤ :=
  let parity := ((List.range (wx - 1)).map (parityDigit A Y)).sum % 2
  ((List.range (min wx A)).map (signedUnits wx A b Y x)).sum -
    (rowUnits A b Y 0 : ℤ) + (parity : ℤ) * 2 ^ b

private theorem fpart_ratio (A Y i : ℕ) :
    fpart A Y i = ((Y % 2 ^ (A - i) : ℕ) : ℚ) / ((2 ^ (A - i) : ℕ) : ℚ) := by
  by_cases hi : i < A
  · have hpow : (2 : ℚ) ^ A = 2 ^ i * 2 ^ (A - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hdiv : (2 : ℚ) ^ i * Y / 2 ^ A = (Y : ℚ) / ((2 ^ (A - i) : ℕ) : ℚ) := by
      push_cast
      rw [hpow]
      field_simp
    rw [fpart, ite_eq_left hi, hdiv, Int.fract_div_natCast_eq_div_natCast_mod]
  · have h : A ≤ i := Nat.le_of_not_lt hi
    simp [sf_rows_fpart_of_le h, Nat.sub_eq_zero_of_le h, Nat.mod_one]

private theorem floor_ratio (n d : ℕ) : ⌊(n : ℚ) / d⌋ = ((n / d : ℕ) : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

theorem qbit_eq_parityDigit (A Y i : ℕ) : qbit A Y i = parityDigit A Y i := by
  have h (r d : ℕ) : 2 * ((r : ℚ) / d) = ((2 * r : ℕ) : ℚ) / d := by
    push_cast
    rw [mul_div_assoc]
  rw [qbit, parityDigit, fpart_ratio, h, floor_ratio, Int.toNat_natCast]

private theorem half_up_ratio (r d b : ℕ) (hd : 0 < d) :
    ⌊(r : ℚ) / d * 2 ^ b + 1 / 2⌋ = (((2 * r * 2 ^ b + d) / (2 * d) : ℕ) : ℤ) := by
  rw [← floor_ratio]
  have he : (r : ℚ) / d * 2 ^ b + 1 / 2 =
      ((2 * r * 2 ^ b + d : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [he]

theorem rowUnits_spec (A b Y i : ℕ) :
    rowRound A b i (fpart A Y i) * 2 ^ b = (rowUnits A b Y i : ℚ) := by
  by_cases h : b < A - i
  · simp only [rowRound, rowUnits, ite_eq_left h, fpart_ratio]
    rw [div_mul_cancel₀ _ (by positivity), half_up_ratio _ _ _ (by positivity), Int.cast_natCast]
  · simp only [rowRound, rowUnits, ite_eq_right h, fpart_ratio]
    have hpow : (2 : ℚ) ^ b = 2 ^ (A - i) * 2 ^ (b - (A - i)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt h)]
    push_cast
    rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem signedUnits_spec (wx A b Y : ℕ) (x : ℕ → Bool) (i : ℕ) :
    1 / 2 * rowSign wx i * (2 * (if x i then 1 else 0) - 1) *
      rowRound A b i (fpart A Y i) * 2 ^ (b + 1) = (signedUnits wx A b Y x i : ℚ) := by
  rw [signedUnits, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← rowUnits_spec, pow_succ]
  unfold rowSign
  split_ifs <;> norm_num <;> ring

theorem leafWord_scaled (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) :
    leafTurn τ wx wz A b x z * 2 ^ (b + 1) = (leafWord wx A b (encY τ wz A z) x : ℚ) := by
  simp only [leafTurn, leafWord, qbit_eq_parityDigit, sf_rows_list_sum]
  rw [add_mul, sub_mul, Finset.sum_mul, Int.cast_add, Int.cast_sub, Int.cast_sum]
  simp only [signedUnits_spec]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [← rowUnits_spec, pow_succ]
  ring

theorem leafWord_eq_word (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) :
    leafWord wx A b (encY τ wz A z) x = word (b + 1) (leafTurn τ wx wz A b x z) := by
  rw [word, leafWord_scaled, Int.floor_intCast]

theorem leafWord_kick (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) :
    kick (b + 1) (leafWord wx A b (encY τ wz A z) x) =
      Complex.exp (2 * Real.pi * Complex.I * ((leafTurn τ wx wz A b x z : ℝ) : ℂ)) := by
  rw [leafWord_eq_word]
  exact kick_word (leaf_grid τ wx wz A b x z) (Int.ModEq.refl _)

end Shor.VE2.Native.Borrowed
