import ForShor.Extensions.VE2.PhaseChecks

namespace Shor.VE2.Native.Borrowed.PhaseFamily

open Shor.VE2.Leaf

def kept (A Y i : ℕ) : ℕ :=
  Y % 2 ^ (A - i) / 2 ^ (A - i - 32)

def guardBit (A Y i : ℕ) : Bool := Y.testBit (A - i - 32 - 1)

def operand (A Y i : ℕ) (inv : Bool) : ℕ × Bool :=
  (if inv then 2 ^ 33 - 1 - kept A Y i else kept A Y i,
   if inv then !(guardBit A Y i) else guardBit A Y i)

def dataRow (wx A Y : ℕ) (x : ℕ → Bool) (i : ℕ) : ℕ × Bool :=
  operand A Y i (if i = wx - 1 then x i else !(x i))

def inputs (wx A Y : ℕ) (x : ℕ → Bool) : List (ℕ × Bool) :=
  (List.range wx).map (dataRow wx A Y x) ++ [operand A Y 0 true]

def finalParity (wx A Y : ℕ) : ℕ :=
  ((List.range (wx - 1)).map fun j => (Y.testBit (A - 1 - j)).toNat).sum % 2

private theorem guard_units (A Y i : ℕ) (hi : i + 32 < A) :
    kept A Y i + (guardBit A Y i).toNat = rowUnits A 32 Y i ∧
    kept A Y i < 2 ^ 32 := by
  have hpad : 32 - (A - i) = 0 := by omega
  have hguard : qbit A Y (i + 32) = (guardBit A Y i).toNat := by
    rw [grid_qbit, if_pos hi, guardBit,
      show A - 1 - (i + 32) = A - i - 32 - 1 by omega]
  have hu := grid_units A Y i 32
  simp only [hpad, pow_zero, mul_one, hguard, rowUnits_spec] at hu
  constructor
  · unfold kept
    exact_mod_cast hu.1.symm
  · simpa only [kept, hpad, pow_zero, mul_one] using (grid_slice A Y i 32).1

private theorem operand_spec (A Y i : ℕ) (hi : i + 32 < A) (inv : Bool) :
    let p := operand A Y i inv
    p.1 < 2 ^ 33 ∧
      Int.ModEq (2 ^ 33) ((p.1 + p.2.toNat : ℕ) : ℤ)
        (if inv then -(rowUnits A 32 Y i : ℤ) else (rowUnits A 32 Y i : ℤ)) := by
  obtain ⟨he, hk⟩ := guard_units A Y i hi
  dsimp only
  constructor
  · cases inv <;> simp only [operand, Bool.false_eq_true, if_false, if_true] <;> omega
  · rw [← he]
    cases inv
    · exact Int.ModEq.refl _
    · have hcomp : ((2 ^ 33 - 1 - kept A Y i + (!(guardBit A Y i)).toNat : ℕ) : ℤ) =
          (2 : ℤ) ^ 33 - ((kept A Y i + (guardBit A Y i).toNat : ℕ) : ℤ) := by
        cases guardBit A Y i <;> norm_num [Bool.toNat] at hk ⊢ <;> omega
      change Int.ModEq (2 ^ 33)
        ((2 ^ 33 - 1 - kept A Y i + (!(guardBit A Y i)).toNat : ℕ) : ℤ)
        (-((kept A Y i + (guardBit A Y i).toNat : ℕ) : ℤ))
      rw [hcomp]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

private theorem rows_mod (wx A Y : ℕ) (x : ℕ → Bool) (hw : 0 < wx)
    (hA : wx + 32 ≤ A) (n : ℕ) (hn : n ≤ wx) :
    let rows := (List.range n).map (dataRow wx A Y x)
    Int.ModEq (2 ^ 33) (((rows.map fun p => p.1 + p.2.toNat).sum : ℕ) : ℤ)
      ((List.range n).map (signedUnits wx A 32 Y x)).sum := by
  induction n with
  | zero => exact Int.ModEq.refl 0
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_singleton]
    rw [Nat.cast_add]
    refine Int.ModEq.add (ih (by omega)) ?_
    have hsign : signedUnits wx A 32 Y x n =
        (if (if n = wx - 1 then x n else !(x n)) = true then
          -(rowUnits A 32 Y n : ℤ) else (rowUnits A 32 Y n : ℤ)) := by
      rw [signedUnits]
      by_cases h : n = wx - 1
      · rw [if_pos h, if_pos (show n + 1 = wx by omega)]
        cases x n <;> simp
      · rw [if_neg h, if_neg (show n + 1 ≠ wx by omega)]
        cases x n <;> simp
    rw [hsign, dataRow]
    exact (operand_spec A Y n (by omega) (if n = wx - 1 then x n else !(x n))).2

theorem input_word (wx A Y : ℕ) (x : ℕ → Bool) (hw : 0 < wx) (hA : wx + 32 ≤ A) :
    let xs := inputs wx A Y x
    let s := (xs.map fun p => p.1 + p.2.toNat).sum
    Int.ModEq (2 ^ 33) ((s : ℤ) + (finalParity wx A Y : ℤ) * 2 ^ 32)
      (leafWord wx A 32 Y x) := by
  have hm : ((List.range (wx - 1)).map fun j => (Y.testBit (A - 1 - j)).toNat) =
      (List.range (wx - 1)).map (parityDigit A Y) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [← qbit_eq_parityDigit, grid_qbit, if_pos (show j < A by omega)]
  simp only [inputs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_singleton, finalParity, hm, leafWord, min_eq_left (show wx ≤ A by omega),
    sub_eq_add_neg]
  rw [Nat.cast_add]
  exact Int.ModEq.add (Int.ModEq.add (rows_mod wx A Y x hw hA wx le_rfl)
    (operand_spec A Y 0 (by omega) true).2) (Int.ModEq.refl _)

/-- PhaseFamily: the low translation and ideal gradient amplitude for the fused list. -/
theorem all_rows (τ : ℚ) (wx wz A : ℕ) (x z : ℕ → Bool) (B : ℕ)
    (hw : 0 < wx) (hA : wx + 32 ≤ A) (hB : B < 2 ^ 30) :
    let Y := encY τ wz A z
    let xs := inputs wx A Y x
    let s := (xs.map fun p => p.1 + p.2.toNat).sum
    let out := PhaseFuse.run B xs
    let parity := (finalParity wx A Y : ℤ) * 2 ^ 32
    let target := word 33 (leafTurn τ wx wz A 32 x z)
    xs.length = wx + 1 ∧ (∀ p ∈ xs, p.1 < 2 ^ 33) ∧
      Int.ModEq (2 ^ 33) ((s : ℤ) + parity) target ∧
      out.1 = (B + s) % 2 ^ 30 ∧
      Grad.kick 33 (-(B : ℤ)) * out.2 * Grad.kick 33 parity =
        Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)) := by
  intro Y xs s out parity target
  have bounds : ∀ p ∈ xs, p.1 < 2 ^ 33 := by
    intro p hp
    change p ∈ inputs wx A Y x at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      exact (operand_spec A Y i (by omega) (if i = wx - 1 then x i else !(x i))).1
    · rw [List.mem_singleton] at h
      subst p
      exact (operand_spec A Y 0 (by omega) true).1
  have hword : Int.ModEq (2 ^ 33) ((s : ℤ) + parity)
      (leafWord wx A 32 (encY τ wz A z) x) := input_word wx A Y x hw hA
  rw [leafWord_eq_word] at hword
  obtain ⟨hlow, hphase⟩ := PhaseFuse.phaseFuse_list B xs hB bounds
  refine ⟨by simp [xs, inputs], bounds, hword, hlow, ?_⟩
  dsimp only [out]
  rw [hphase, mul_right_comm, ← PhaseFuse.kick_add]
  exact congrArg (fun k => k * Grad.kick 33 (-(out.1 : ℤ)))
    (PhaseFuse.kick_modEq (w := 33) hword)

end Shor.VE2.Native.Borrowed.PhaseFamily
