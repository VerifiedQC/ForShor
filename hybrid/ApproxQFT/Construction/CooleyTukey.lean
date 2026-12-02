import ApproxQFT.Resources
import ApproxQFT.PositiveParameter

namespace ArithmeticAQFT
open Shor

/-- Actual high-bit positions, ordered from the least to the most significant retained bit. -/
def leadingIndex (w t : ℕ) (i : Fin (min w t)) : Fin w :=
  ⟨w - min w t + i.val, by have := i.isLt; omega⟩

def leadingIndices (w t : ℕ) := (List.finRange (min w t)).map (leadingIndex w t)

def leadingPairs (r : Reg) (t : ℕ) : List (CrossPair r) :=
  (leadingIndices (leftReg r).width t).flatMap fun i =>
    (leadingIndices (rightReg r).width t).map fun j => (i, j)

theorem leadingIndices_nodup (w t : ℕ) : (leadingIndices w t).Nodup := by
  refine (List.nodup_finRange _).map (f := leadingIndex w t) ?_
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem leadingPairs_nodup (r : Reg) (t : ℕ) : (leadingPairs r t).Nodup :=
  (leadingIndices_nodup _ t).product (leadingIndices_nodup _ t)

theorem leadingPairs_length (r : Reg) (t : ℕ) :
    (leadingPairs r t).length = min (leftReg r).width t * min (rightReg r).width t := by
  simp [leadingPairs, leadingIndices, List.length_flatMap, Function.comp_def]

def leadingPlan (r : Reg) (t : ℕ) : QFTPlan r :=
  if h₀ : regSize r = 0 then .empty r h₀
  else if h₁ : regSize r = 1 then .singleton r h₁
  else .split r (by omega) (leadingPlan (rightReg r) t) (leadingPairs r t) (leadingPlan (leftReg r) t)
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem leadingIndices_full (w t : ℕ) (h : w ≤ t) : leadingIndices w t = List.finRange w := by
  apply List.ext_getElem
  · simp [leadingIndices, min_eq_left h]
  · intro j hj hj'
    apply Fin.ext
    simp [leadingIndices, leadingIndex, min_eq_left h]

theorem leadingPlan_full (r : Reg) (t : ℕ) (ht : regSize r - regSize r/2 ≤ t) : leadingPlan r t = directPlan r := by
  rw [leadingPlan, directPlan]
  split
  · rfl
  · split
    · rfl
    · have hl : (leftReg r).width ≤ t := by change regSize (leftReg r) ≤ t; rw [regSize_leftReg]; omega
      have hr : (rightReg r).width ≤ t := by change regSize (rightReg r) ≤ t; rw [regSize_rightReg]; omega
      rw [leadingPlan_full _ t ((Nat.sub_le ..).trans hr), leadingPlan_full _ t ((Nat.sub_le ..).trans hl)]
      simp [leadingPairs, leadingIndices_full _ _ hr, leadingIndices_full _ _ hl, CrossPair.all]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

/-- Zero the low, omitted bits in an unsigned width-w word. -/
def highPart (w u x : ℕ) := x / 2^(w-u) * 2^(w-u)

/-- Maximum omitted turns, attained by setting both input words to all ones. -/
def phaseResidual (a b u v : ℕ) : ℚ :=
  (((2^a-1)*(2^b-1) - highPart a u (2^a-1) * highPart b v (2^b-1) : ℕ) : ℚ) / 2^(a+b)

def ctTail (n t : ℕ) : ℚ :=
  if _h : 2 ≤ n then
    ctTail (n-n/2) t + phaseResidual (n/2) (n-n/2) (min (n/2) t) (min (n-n/2) t) + ctTail (n/2) t
  else 0
termination_by n

def ctBound (n t : ℕ) : ℚ := min 2 (44/7 * ctTail n t)

def ctAdmits (n t : ℕ) (budget : ℚ) := decide (PositiveParameter t ∧ 0 ≤ budget ∧ ctBound n t ≤ budget)

theorem phaseResidual_nonneg (a b u v : ℕ) : 0 ≤ phaseResidual a b u v := by
  unfold phaseResidual
  positivity

theorem ctTail_nonneg (n t : ℕ) : 0 ≤ ctTail n t := by
  rw [ctTail]
  split
  · exact add_nonneg (add_nonneg (ctTail_nonneg _ t) (phaseResidual_nonneg ..)) (ctTail_nonneg _ t)
  · exact le_rfl
termination_by n

theorem ctTail_full (n t : ℕ) (h : n-n/2 ≤ t) : ctTail n t = 0 := by
  rw [ctTail]
  split
  · have ha : n/2 ≤ t := by omega
    rw [ctTail_full _ _ ((Nat.sub_le ..).trans h), ctTail_full _ _ ((Nat.sub_le ..).trans ha)]
    simp [phaseResidual, highPart, min_eq_left h, min_eq_left ha]
  · rfl
termination_by n

theorem ctBound_nonneg (n t : ℕ) : 0 ≤ ctBound n t :=
  le_min (by norm_num) (mul_nonneg (by norm_num) (ctTail_nonneg n t))

/-- The capped whole-node bound respects the same three-term error composition. -/
theorem ctBound_split (n t : ℕ) (h : 2 ≤ n) :
    ctBound n t ≤ ctBound (n/2) t +
      min 2 (44/7 * phaseResidual (n/2) (n-n/2) (min (n/2) t) (min (n-n/2) t)) +
      ctBound (n-n/2) t := by
  have cap (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      min 2 (c+b+a) ≤ min 2 a + min 2 b + min 2 c := by
    simp only [min_def]
    split_ifs <;> linarith
  unfold ctBound
  conv_lhs => rw [ctTail, dite_eq_left h, mul_add, mul_add]
  exact cap _ _ _ (mul_nonneg (by norm_num) (ctTail_nonneg ..))
    (mul_nonneg (by norm_num) (phaseResidual_nonneg ..))
    (mul_nonneg (by norm_num) (ctTail_nonneg ..))

end ArithmeticAQFT
