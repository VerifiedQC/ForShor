import ForShor.Extensions.VE2.BorrowedGrid

namespace Shor.VE2.Native.Borrowed

open Shor.VE2.Leaf

/-- GRID: the retained bits, right-padded with zeros if necessary, and the residual. -/
theorem grid_slice (A Y i b : ℕ) :
    let d := A - i
    let kept := (Y % 2 ^ d / 2 ^ (d - b)) * 2 ^ (b - d)
    kept < 2 ^ b ∧
      fpart A Y i * 2 ^ b = (kept : ℚ) + fpart A Y (i + b) := by
  intro d kept
  -- Keep the Euclidean quotient in ℕ until after division.
  have splitDiv (n e : ℕ) : (n : ℚ) / 2 ^ e =
      ((n / 2 ^ e : ℕ) : ℚ) + ((n % 2 ^ e : ℕ) : ℚ) / 2 ^ e := by
    have h : ((n % 2 ^ e : ℕ) : ℚ) + 2 ^ e * ((n / 2 ^ e : ℕ) : ℚ) = n := by
      exact_mod_cast Nat.mod_add_div n (2 ^ e)
    rw [div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith only [h]
  have frac (j : ℕ) : fpart A Y j =
      ((Y % 2 ^ (A - j) : ℕ) : ℚ) / 2 ^ (A - j) := by
    by_cases hj : j < A
    · have scale : (2 : ℚ) ^ A = 2 ^ j * 2 ^ (A - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj.le]
      have cancel : (2 ^ j * Y : ℚ) / 2 ^ A = (Y : ℚ) / 2 ^ (A - j) := by
        rw [scale]
        field_simp
      rw [fpart, ite_eq_left hj, cancel, splitDiv Y (A - j)]
      let q := Y / 2 ^ (A - j)
      let r := Y % 2 ^ (A - j)
      have hr : (r : ℚ) < 2 ^ (A - j) := by
        exact_mod_cast (Nat.mod_lt Y (by positivity : 0 < 2 ^ (A - j)))
      have hlo : 0 ≤ (r : ℚ) / 2 ^ (A - j) := by positivity
      have hhi : (r : ℚ) / 2 ^ (A - j) < 1 := by
        rw [div_lt_iff₀ (by positivity), one_mul]
        exact hr
      have floor : ⌊(q : ℚ) + (r : ℚ) / 2 ^ (A - j)⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        constructor <;> linarith only [hlo, hhi]
      change Int.fract ((q : ℚ) + (r : ℚ) / 2 ^ (A - j)) = (r : ℚ) / 2 ^ (A - j)
      rw [Int.fract, floor, Int.cast_natCast]
      ring
    · have h := Nat.le_of_not_lt hj
      rw [sf_rows_fpart_of_le h, Nat.sub_eq_zero_of_le h]
      simp [Nat.mod_one]
  have decomp : fpart A Y i * 2 ^ b = (kept : ℚ) + fpart A Y (i + b) := by
    rw [frac i]
    change ((Y % 2 ^ d : ℕ) : ℚ) / 2 ^ d * 2 ^ b = (kept : ℚ) + fpart A Y (i + b)
    by_cases hb : b ≤ d
    · have scale : (2 : ℚ) ^ d = 2 ^ (d - b) * 2 ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hb]
      have rem : Y % 2 ^ d % 2 ^ (d - b) = Y % 2 ^ (d - b) := by
        apply Nat.mod_mod_of_dvd
        exact ⟨2 ^ b, by rw [← pow_add, Nat.sub_add_cancel hb]⟩
      calc
        _ = ((Y % 2 ^ d : ℕ) : ℚ) / 2 ^ (d - b) := by
          rw [scale]
          field_simp
        _ = _ := by
          rw [splitDiv (Y % 2 ^ d) (d - b), rem, frac (i + b), ← Nat.sub_sub]
          simp only [kept, Nat.sub_eq_zero_of_le hb, pow_zero, mul_one, d]
    · have hd : d ≤ b := by omega
      have absent : A ≤ i + b := by omega
      have scale : (2 : ℚ) ^ b = 2 ^ d * 2 ^ (b - d) := by
        rw [← pow_add, Nat.add_sub_of_le hd]
      rw [sf_rows_fpart_of_le absent, add_zero, scale]
      simp only [kept, Nat.sub_eq_zero_of_le hd, pow_zero, Nat.div_one, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
  refine ⟨?_, decomp⟩
  have upper := mul_lt_mul_of_pos_right (sf_rows_fpart_lt_one A Y i)
    (by positivity : 0 < (2 : ℚ) ^ b)
  have bound : (kept : ℚ) < 2 ^ b := by
    linarith only [upper, decomp, sf_rows_fpart_nonneg A Y (i + b)]
  exact_mod_cast bound

end Shor.VE2.Native.Borrowed
