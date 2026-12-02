import ApproxQFT.Plan
import ApproxQFT.Resources
import ApproxQFT.PositiveParameter

namespace ArithmeticAQFT
open Shor

def CrossPair.order {r : Reg} (p : CrossPair r) : ℕ := regSize r - (p.1.val + p.2.val)

def truncPairs (r : Reg) (m : ℕ) := (CrossPair.all r).filter (fun p => p.order ≤ m)

def truncPlan (r : Reg) (m : ℕ) : QFTPlan r :=
  if h₀ : regSize r = 0 then .empty r h₀
  else if h₁ : regSize r = 1 then .singleton r h₁
  else .split r (by omega) (truncPlan (rightReg r) m) (truncPairs r m) (truncPlan (leftReg r) m)
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

/-- One contribution for each pair in a textbook ladder, grouped by angle order. -/
def orderSum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) : A :=
  ∑ d ∈ Finset.range (n-1), (n-1-d) • f (d+2)

def truncTail (n m : ℕ) : ℚ :=
  orderSum n (fun k => if m < k then 1 / 2^k else 0)

def truncBound (n m : ℕ) : ℚ := min 2 (44/7 * truncTail n m)

def truncCPCount (n m : ℕ) : ℕ := orderSum n (fun k => if k ≤ m then 1 else 0)

def truncAdmits (n m : ℕ) (budget : ℚ) : Bool :=
  decide (PositiveParameter m ∧ 0 ≤ budget ∧ truncBound n m ≤ budget)

theorem truncTail_nonneg (n m : ℕ) : 0 ≤ truncTail n m := by
  unfold truncTail orderSum
  apply Finset.sum_nonneg
  intro d _
  simp only [nsmul_eq_mul]
  split_ifs <;> positivity

theorem truncBound_nonneg (n m : ℕ) : 0 ≤ truncBound n m :=
  le_min (by norm_num) (mul_nonneg (by norm_num) (truncTail_nonneg n m))

theorem truncTail_full (n m : ℕ) (hm : n ≤ m) : truncTail n m = 0 := by
  unfold truncTail orderSum
  apply Finset.sum_eq_zero
  intro d hd
  have := Finset.mem_range.mp hd
  simp [show ¬m < d + 2 by omega]

theorem trunc_exact_limit (r : Reg) (m : ℕ) (hm : regSize r ≤ m) : truncPlan r m = directPlan r := by
  rw [truncPlan, directPlan]
  split
  · rfl
  · split
    · rfl
    · rename_i h
      have hlt := child_widths_lt r (by omega)
      have keep : truncPairs r m = CrossPair.all r := by
        apply List.filter_eq_self.mpr
        intro p _
        simp [CrossPair.order]
        omega
      rw [keep, trunc_exact_limit (rightReg r) m (by omega), trunc_exact_limit (leftReg r) m (by omega)]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem truncPlan_saturates (r : Reg) (m : ℕ) :
    truncPlan r (min (regSize r) m) = truncPlan r m := by
  by_cases hn : regSize r ≤ m
  · rw [min_eq_left hn, trunc_exact_limit r _ le_rfl, trunc_exact_limit r _ hn]
  · rw [min_eq_right (by omega)]

end ArithmeticAQFT
