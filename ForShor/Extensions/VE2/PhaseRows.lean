import ForShor.Extensions.VE2.LeafRecords
import ForShor.Extensions.VE2.LeafWord
import ForShor.Extensions.VE2.GridUnits

namespace Shor.VE2.Native.Borrowed.PhaseRows

open Shor.VE2.Leaf

/-- The low 32 wires of `a`, in increasing significance; wire 32 starts at zero. -/
def kept (Y i : ℕ) : ℕ :=
  let d := 117 - i
  Y % 2 ^ d / 2 ^ (d - 32)

def guardBit (Y i : ℕ) : Bool := Y.testBit (117 - i - 32 - 1)

/-- Before modular reduction: invert all 33 wires of `a` and `cin` together.
In particular the inverted zero input contributes a full modulus. -/
def addend (Y i : ℕ) (invert : Bool) : ℤ :=
  let a := if invert then 2 ^ 33 - 1 - kept Y i else kept Y i
  let cin := if invert then !(guardBit Y i) else guardBit Y i
  ((a + cin.toNat : ℕ) : ℤ)

def rowAddend (Y : ℕ) (x : ℕ → Bool) (i : ℕ) : ℤ :=
  addend Y i (if i = 76 then x i else !(x i))

def correctionAddend (Y : ℕ) : ℤ := addend Y 0 true

/-- Z on Y[116] through Y[41], each contributing a half turn when set. -/
def finalParity (Y : ℕ) : ℕ :=
  ((List.range 76).map fun j => (Y.testBit (116 - j)).toNat).sum % 2

def total (Y : ℕ) (x : ℕ → Bool) : ℤ :=
  ((List.range 77).map (rowAddend Y x)).sum + correctionAddend Y +
    (finalParity Y : ℤ) * 2 ^ 32

theorem row_geometry (i : ℕ) (hi : i < 77) :
    41 ≤ 117 - i ∧ 0 < 117 - i - 32 ∧ min (117 - i) 32 + 1 = 33 := by
  rw [min_eq_right (show 32 ≤ 117 - i by omega)]
  omega

theorem guard_units (Y i : ℕ) (hi : i < 77) :
    kept Y i + (guardBit Y i).toNat = rowUnits 117 32 Y i ∧
    kept Y i < 2 ^ 32 ∧ rowUnits 117 32 Y i ≤ 2 ^ 32 := by
  have hd := (row_geometry i hi).1
  have hpad : 32 - (117 - i) = 0 := by omega
  have hguard : qbit 117 Y (i + 32) = (guardBit Y i).toNat := by
    rw [grid_qbit, if_pos (show i + 32 < 117 by omega), guardBit,
      show 117 - 1 - (i + 32) = 117 - i - 32 - 1 by omega]
  have hu := grid_units 117 Y i 32
  simp only [hpad, pow_zero, mul_one, hguard, rowUnits_spec] at hu
  have he : kept Y i + (guardBit Y i).toNat = rowUnits 117 32 Y i := by
    unfold kept
    exact_mod_cast hu.1.symm
  refine ⟨he, ?_, ?_⟩
  · simpa only [kept, hpad, pow_zero, mul_one] using (grid_slice 117 Y i 32).1
  · rw [← he]
    exact hu.2

theorem addend_exact (Y i : ℕ) (hi : i < 77) (invert : Bool) :
    addend Y i invert =
      if invert then (2 : ℤ) ^ 33 - (rowUnits 117 32 Y i : ℤ)
      else (rowUnits 117 32 Y i : ℤ) := by
  obtain ⟨he, hk, _⟩ := guard_units Y i hi
  rw [← he]
  cases invert
  · rfl
  · change ((2 ^ 33 - 1 - kept Y i + (!(guardBit Y i)).toNat : ℕ) : ℤ) =
      (2 : ℤ) ^ 33 - ((kept Y i + (guardBit Y i).toNat : ℕ) : ℤ)
    cases guardBit Y i <;> norm_num [Bool.toNat] at hk ⊢ <;> omega

theorem row_mod (Y : ℕ) (x : ℕ → Bool) (i : ℕ) (hi : i < 77) :
    Int.ModEq (2 ^ 33) (rowAddend Y x i) (signedUnits 77 117 32 Y x i) := by
  have hinv (u : ℤ) : Int.ModEq (2 ^ 33) (2 ^ 33 - u) (-u) := by
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  rw [rowAddend, addend_exact Y i hi, signedUnits]
  by_cases h : i = 76
  all_goals
    first
    | rw [if_pos h, if_pos (show i + 1 = 77 by omega)]
    | rw [if_neg h, if_neg (show i + 1 ≠ 77 by omega)]
    cases x i <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, neg_mul, one_mul, neg_neg] <;>
      first | exact Int.ModEq.refl _ | exact hinv _

theorem correction_mod (Y : ℕ) :
    Int.ModEq (2 ^ 33) (correctionAddend Y) (-(rowUnits 117 32 Y 0 : ℤ)) := by
  rw [correctionAddend, addend_exact Y 0 (by decide), if_pos rfl]
  exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

theorem parity_eq (Y : ℕ) :
    finalParity Y = ((List.range 76).map (parityDigit 117 Y)).sum % 2 := by
  have hm : ((List.range 76).map fun j => (Y.testBit (116 - j)).toNat) =
      (List.range 76).map (parityDigit 117 Y) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [← qbit_eq_parityDigit, grid_qbit, if_pos (show j < 117 by omega)]
  rw [finalParity, hm]

theorem rows_mod (Y : ℕ) (x : ℕ → Bool) (n : ℕ) (hn : n ≤ 77) :
    Int.ModEq (2 ^ 33) ((List.range n).map (rowAddend Y x)).sum
      ((List.range n).map (signedUnits 77 117 32 Y x)).sum := by
  induction n with
  | zero => exact Int.ModEq.refl 0
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_singleton]
    exact Int.ModEq.add (ih (by omega)) (row_mod Y x n (by omega))

theorem total_mod_leafWord (Y : ℕ) (x : ℕ → Bool) :
    Int.ModEq (2 ^ 33) (total Y x) (leafWord 77 117 32 Y x) := by
  simp only [total, parity_eq, leafWord, sub_eq_add_neg]
  exact Int.ModEq.add (Int.ModEq.add (rows_mod Y x 77 (by decide)) (correction_mod Y))
    (Int.ModEq.refl _)

/-- PhaseRows: arithmetic on the actual rec60 encoder output, for every input. -/
theorem phaseRows_rec60 (x z : ℕ → Bool) :
    let Y := encY rec60.τ rec60.wz rec60.A z
    Int.ModEq (2 ^ 33) (total Y x) (leafWord rec60.wx rec60.A rec60.b Y x) ∧
    Int.ModEq (2 ^ 33) (total Y x)
      (word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)) := by
  intro Y
  have h : Int.ModEq (2 ^ 33) (total Y x)
      (leafWord rec60.wx rec60.A rec60.b (encY rec60.τ rec60.wz rec60.A z) x) :=
    total_mod_leafWord Y x
  refine ⟨h, ?_⟩
  rw [leafWord_eq_word] at h
  exact h

end Shor.VE2.Native.Borrowed.PhaseRows
