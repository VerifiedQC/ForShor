import ForShor.Lowering.Tree.Width

/-!
# Width and precision: concrete witnesses

`width_geometry_universal`, `width_geometry_universal_299`, `precision_universal` and
`geometryLevel_precision_universal` instantiated at the two ends of the supported window
(`n = 128` with `N = 2¹²⁷ + 1`, `n = 16384` with `N = 2¹⁶³⁸³ + 1`) and at `n = 2048`
(`N = 2²⁰⁴⁷ + 1`), with the numbers they give, and one negative witness: `16385` is outside
`inRange`, so the theorems say nothing there although `2¹⁶³⁸⁴ + 1` is a `16385`-bit modulus.
-/

namespace ForShor.Lowering.Tree.WidthWitness

open Shor ForShor.Lowering.Tree

/-- `2^(n-1) + 1` is an `n`-bit number for `n ≥ 2`. -/
theorem isNBit_pow_succ {n : ℕ} (hn : 2 ≤ n) : IsNBit n (2 ^ (n - 1) + 1) := by
  refine ⟨Nat.le_succ _, ?_⟩
  have h2 : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- `2^m + 1` is an `(m+1)`-bit number for `m ≥ 1` (stated without `n - 1`, so concrete
widths need no subtraction under a power). -/
theorem isNBit_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) : IsNBit (m + 1) (2 ^ m + 1) := by
  have h := isNBit_pow_succ (n := m + 1) (by omega)
  rwa [Nat.add_sub_cancel] at h

/-- An instance with base `2` and modulus `2^(n-1) + 1` (odd, so coprime to `2`). -/
def inst (n : ℕ) (hn : 2 ≤ n) : ShorOrderFindingInstance where
  a := 2
  N := 2 ^ (n - 1) + 1
  range := by
    have h2 : 2 ≤ 2 ^ (n - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  coprime := by
    have hodd : Odd (2 ^ (n - 1) + 1) := by
      have : Even (2 ^ (n - 1)) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
      exact this.add_one
    exact Nat.Coprime.symm ((Nat.coprime_two_right).2 hodd)

/-- A top-range instance with base `2` and modulus `2^n - 1` (odd, so coprime to `2`). -/
def instTop (n : ℕ) (hn : 2 ≤ n) : ShorOrderFindingInstance where
  a := 2
  N := 2 ^ n - 1
  range := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  coprime := by
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hev : Even (2 ^ n) := Nat.even_pow.2 ⟨even_two, by omega⟩
    have hodd : Odd (2 ^ n - 1) := Nat.Even.sub_odd hp hev odd_one
    exact Nat.Coprime.symm ((Nat.coprime_two_right).2 hodd)

/-- `instTop n hn` has an `n`-bit modulus in the top quarter (`3 · 2^(n-2) ≤ N`) for `n ≥ 2`. -/
theorem isNBit_instTop {n : ℕ} (hn : 2 ≤ n) :
    IsNBit n (instTop n hn).N ∧ 3 * 2 ^ (n - 2) ≤ (instTop n hn).N := by
  show IsNBit n (2 ^ n - 1) ∧ 3 * 2 ^ (n - 2) ≤ 2 ^ n - 1
  have h4 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem inRange_2048 : inRange 2048 := by decide

theorem precisionExp_128 : precisionExp 128 = 45 := by
  rw [precisionExp, show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.clog_pow _ _ (by norm_num)]

theorem precisionExp_16384 : precisionExp 16384 = 59 := by
  rw [precisionExp, show (16384 : ℕ) = 2 ^ 14 by norm_num, Nat.clog_pow _ _ (by norm_num)]

/-! ## `n = 128`, `N = 2¹²⁷ + 1` -/

theorem widths_128 :
    Reference.referenceDataWidth (inst 128 (by norm_num)) = 128 ∧
    Reference.referenceWorkWidth (inst 128 (by norm_num)) (geometryLevel 128) = 427 ∧
    Reference.referenceScratchWidth (inst 128 (by norm_num)) (geometryLevel 128) = 558 ∧
    (Reference.referenceXWidth (inst 128 (by norm_num)) = 255 ∨
      Reference.referenceXWidth (inst 128 (by norm_num)) = 256) :=
  width_geometry_universal_299 inRange_min (isNBit_pow_succ (by norm_num))

theorem precision_128 :
    (1 : ℝ) / 2 ^ 45 ≤
      shorPrecisionRounds (2 ^ 127 + 1) (Nat.log2 (2 * (2 ^ 127 + 1) ^ 2)) := by
  have := precision_universal inRange_min (isNBit_two_pow_add_one (m := 127) (by norm_num))
  rw [precisionExp_128] at this
  exact this

theorem level_128 :
    Reference.referencePrecision (geometryLevel 128) ≤
      shorPrecisionRounds (2 ^ 127 + 1) (Nat.log2 (2 * (2 ^ 127 + 1) ^ 2)) :=
  geometryLevel_precision_universal inRange_min (isNBit_two_pow_add_one (m := 127) (by norm_num))

/-! ## `n = 2048`, `N = 2²⁰⁴⁸ - 1`: top-range modulus gives `referenceXWidth = 4096` -/

theorem widths_2048 :
    Reference.referenceDataWidth (instTop 2048 (by norm_num)) = 2048 ∧
    Reference.referenceWorkWidth (instTop 2048 (by norm_num)) (geometryLevel 2048) = 2347 ∧
    Reference.referenceScratchWidth (instTop 2048 (by norm_num)) (geometryLevel 2048) = 4398 ∧
    Reference.referenceXWidth (instTop 2048 (by norm_num)) = 4096 := by
  have ⟨hN, htop⟩ := isNBit_instTop (n := 2048) (by norm_num)
  obtain ⟨hd, hw, hs, _⟩ := width_geometry_universal_299 inRange_2048 hN
  exact ⟨hd, hw, hs, (referenceXWidth_le_two_n inRange_2048 hN).2.2 htop⟩

theorem xWidth_top_128 :
    Reference.referenceXWidth (instTop 128 (by norm_num)) = 256 := by
  have ⟨hN, htop⟩ := isNBit_instTop (n := 128) (by norm_num)
  exact (referenceXWidth_le_two_n inRange_min hN).2.2 htop

theorem xWidth_top_16384 :
    Reference.referenceXWidth (instTop 16384 (by norm_num)) = 32768 := by
  have ⟨hN, htop⟩ := isNBit_instTop (n := 16384) (by norm_num)
  exact (referenceXWidth_le_two_n inRange_max hN).2.2 htop

/-! ## `n = 16384`, `N = 2¹⁶³⁸³ + 1` -/

theorem widths_16384 :
    Reference.referenceDataWidth (inst 16384 (by norm_num)) = 16384 ∧
    Reference.referenceWorkWidth (inst 16384 (by norm_num)) (geometryLevel 16384) = 16683 ∧
    Reference.referenceScratchWidth (inst 16384 (by norm_num)) (geometryLevel 16384) = 33070 ∧
    (Reference.referenceXWidth (inst 16384 (by norm_num)) = 32767 ∨
      Reference.referenceXWidth (inst 16384 (by norm_num)) = 32768) :=
  width_geometry_universal_299 inRange_max (isNBit_pow_succ (by norm_num))

theorem precision_16384 :
    (1 : ℝ) / 2 ^ 59 ≤
      shorPrecisionRounds (2 ^ 16383 + 1) (Nat.log2 (2 * (2 ^ 16383 + 1) ^ 2)) := by
  have := precision_universal inRange_max (isNBit_two_pow_add_one (m := 16383) (by norm_num))
  rw [precisionExp_16384] at this
  exact this

theorem level_16384 :
    Reference.referencePrecision (geometryLevel 16384) ≤
      shorPrecisionRounds (2 ^ 16383 + 1) (Nat.log2 (2 * (2 ^ 16383 + 1) ^ 2)) :=
  geometryLevel_precision_universal inRange_max (isNBit_two_pow_add_one (m := 16383) (by norm_num))

/-! ## Negative witness: `n = 16385` -/

/-- `2¹⁶³⁸⁴ + 1` is a `16385`-bit modulus, but `16385` is outside the window, so the
`inRange` hypothesis of every theorem above cannot be met there. -/
theorem outside_16385 : IsNBit 16385 (2 ^ 16384 + 1) ∧ ¬ inRange 16385 :=
  ⟨isNBit_two_pow_add_one (m := 16384) (by norm_num), by decide⟩

end ForShor.Lowering.Tree.WidthWitness
