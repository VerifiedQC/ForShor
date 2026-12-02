import ApproxQFT.Construction.Truncated
import Mathlib.Algebra.BigOperators.Intervals
import ApproxQFT.Proofs.Resources

namespace ArithmeticAQFT
open Shor Finset

private def rows {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) : A :=
  ∑ t ∈ range n, ∑ d ∈ range t, f (d+2)

private theorem rows_eq {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    rows n f = orderSum n f := by
  induction n with
  | zero => simp [rows, orderSum]
  | succ n ih =>
    cases n with
    | zero => simp [rows, orderSum]
    | succ n =>
      rw [rows, sum_range_succ]
      change rows (n+1) f + _ = _
      rw [ih]
      simp only [orderSum, Nat.add_one_sub_one]
      rw [sum_range_succ (fun d => f (d+2)), ← add_assoc, ← sum_add_distrib, sum_range_succ]
      congr 1
      · apply sum_congr rfl
        intro d hd
        have := mem_range.mp hd
        rw [← succ_nsmul]
        congr 1
        omega
      · simp

/-- Splitting the ladder rows yields the two child spectra and the cross rectangle. -/
theorem orderSum_split {A : Type*} [AddCommMonoid A] (a b : ℕ) (f : ℕ → A) :
    orderSum (a+b) f = orderSum b f +
      (∑ i ∈ range a, ∑ j ∈ range b, f (a+b-(i+j))) + orderSum a f := by
  simp only [← rows_eq, rows]
  rw [sum_range_add, add_comm]
  apply congrArg (· + ∑ t ∈ range a, ∑ d ∈ range t, f (d+2))
  rw [sum_comm (s := range a) (t := range b)]
  rw [← sum_range_reflect (fun j => ∑ i ∈ range a, f (a+b-(i+j))) b]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.add_comm a j, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun i => f (a+b-(i+(b-1-j)))) a]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

theorem CrossPair.order_bounds {r : Reg} (p : CrossPair r) :
    2 ≤ p.order ∧ p.order ≤ regSize r := by
  have hi := p.1.isLt
  have hj := p.2.isLt
  change _ < regSize (leftReg r) at hi
  change _ < regSize (rightReg r) at hj
  simp only [regSize_leftReg, regSize_rightReg] at hi hj
  unfold CrossPair.order
  omega

theorem CrossPair.angle_order {r : Reg} (p : CrossPair r) : p.angle = 2 / 2 ^ p.order := by
  have h := p.order_bounds.1
  have hn : p.1.val + p.2.val + p.order = regSize r := by unfold CrossPair.order at *; omega
  unfold CrossPair.angle
  rw [← hn, pow_add]
  field_simp
  simp [pow_add]

theorem crossOrderSum {A : Type*} [AddCommMonoid A] (r : Reg) (f : ℕ → A) :
    ((CrossPair.all r).map (fun p => f p.order)).sum =
      ∑ i ∈ range (regSize (leftReg r)), ∑ j ∈ range (regSize (rightReg r)),
        f (regSize r-(i+j)) := by
  rw [CrossPair.all, List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [List.map_map, Function.comp_def, CrossPair.order]
  simp_rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem orderSum_reg_split {A : Type*} [AddCommMonoid A] (r : Reg) (f : ℕ → A) :
    orderSum (regSize r) f = orderSum (regSize (rightReg r)) f +
      ((CrossPair.all r).map (fun p => f p.order)).sum + orderSum (regSize (leftReg r)) f := by
  have hsum : regSize (leftReg r) + regSize (rightReg r) = regSize r := by
    rw [regSize_leftReg, regSize_rightReg]; omega
  simpa only [crossOrderSum, hsum] using orderSum_split (regSize (leftReg r)) (regSize (rightReg r)) f

private theorem kept_hist {r : Reg} (ps : List (CrossPair r)) (m : ℕ) :
    ((ps.filter (fun p => p.order ≤ m)).map CrossPair.angle : Multiset Angle) =
      (ps.map (fun p => if p.order ≤ m then ({2 / 2^p.order} : Multiset Angle) else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.order ≤ m <;> simp [h, ih, p.angle_order]
    exact congrArg (Multiset.cons _) ih

/-- Multiplicity of order k is n-k+1, precisely for retained orders 2 through min m n. -/
theorem trunc_histogram (r : Reg) (m : ℕ) :
    logicalCPHistogram (truncPlan r m) =
      orderSum (regSize r) (fun k => if k ≤ m then ({2 / 2^k} : Multiset Angle) else 0) := by
  rw [truncPlan]
  split
  · rename_i h
    simp [logicalCPHistogram, h, orderSum]
  · split
    · rename_i h
      simp [logicalCPHistogram, h, orderSum]
    · rw [logicalCPHistogram, trunc_histogram (rightReg r), trunc_histogram (leftReg r),
        orderSum_reg_split r, truncPairs, kept_hist]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem trunc_logicalCPCount (r : Reg) (m : ℕ) :
    (logicalCPHistogram (truncPlan r m)).card = truncCPCount (regSize r) m := by
  rw [trunc_histogram, truncCPCount, orderSum, orderSum]
  rw [Multiset.card_sum]
  apply sum_congr rfl
  intro d _
  rw [Multiset.card_nsmul]
  split_ifs <;> simp

/-- Scalar charge of all recursive radix permutations for the chosen convention. -/
def radixCharge (M : LowGateResourceModel) (r : Reg) : ℕ :=
  if _h : 2 ≤ regSize r then
    radixCharge M (rightReg r) + radixCharge M (leftReg r) + (M.radixReverse r (regSize r/2)).totalGates
  else 0
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r _h).1 | exact (child_widths_lt r _h).2

private theorem phaseProgram_count {r : Reg} (ps : List (CrossPair r)) (M : LowGateResourceModel) :
    LowGate.gateCount M.toCostModel (phaseProgram ps) = 5 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change LowGate.gateCount _ p.gate + LowGate.gateCount _ (phaseProgram ps) = _
    rw [← resources_total_eq_gateCount, CrossPair.gate, cphase_resources _ _ _ p.distinct, ih]
    simp only [GateResources.totalGates, List.length_cons]
    omega

theorem plan_gateCount {r : Reg} (p : QFTPlan r) (M : LowGateResourceModel) :
    LowGate.gateCount M.toCostModel (lowerPlan p) =
      regSize r + 5 * (logicalCPHistogram p).card + radixCharge M r := by
  induction p with
  | empty r h => simp [lowerPlan, QFTPlan.lowerWith, logicalCPHistogram, radixCharge, h]
  | singleton r h => simp [lowerPlan, QFTPlan.lowerWith, logicalCPHistogram, radixCharge, h]
  | split r h rt ps lt ihr ihl =>
    change LowGate.gateCount _ (lowerPlan rt) + (LowGate.gateCount _ (phaseProgram ps) +
      (LowGate.gateCount _ (lowerPlan lt) + (M.radixReverse r (regSize r/2)).totalGates)) = _
    conv_rhs => rw [radixCharge, dite_eq_left h]
    rw [ihr, ihl, phaseProgram_count, logicalCPHistogram, Multiset.card_add, Multiset.card_add]
    simp only [Multiset.coe_card, List.length_map, regSize_rightReg, regSize_leftReg]
    omega

theorem trunc_gateCount (M : LowGateResourceModel) (r : Reg) (m : ℕ) :
    LowGate.gateCount M.toCostModel (lowerPlan (truncPlan r m)) =
      regSize r + 5 * truncCPCount (regSize r) m + radixCharge M r := by
  rw [plan_gateCount, trunc_logicalCPCount]

private theorem split_bins (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (min n m - 1) + (n-min n m) = n-1 := by omega

theorem truncCPCount_closed (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    truncCPCount n m = (min n m - 1) * (2*n - min n m) / 2 := by
  let M := min n m
  let s := M-1
  have hs : s = min n m - 1 := rfl
  have low : s ≤ n-1 := by omega
  have bins : truncCPCount n m = ∑ i ∈ range s, (n-1-i) := by
    unfold truncCPCount orderSum
    conv_lhs => arg 1; rw [← split_bins n m hn hm]
    rw [sum_range_add]
    change (∑ i ∈ range s, (n-1-i) • (if i+2 ≤ m then 1 else 0 : ℕ)) +
      (∑ j ∈ range (n-M), (n-1-(s+j)) • (if s+j+2 ≤ m then 1 else 0 : ℕ)) = _
    have z : (∑ j ∈ range (n-M), (n-1-(s+j)) • (if s+j+2 ≤ m then 1 else 0 : ℕ)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      have hM : M = min n m := rfl
      simp [show ¬s+j+2 ≤ m by omega]
    rw [z, add_zero]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [show i+2 ≤ m by omega]
  have pair : (∑ i ∈ range s, (n-1-i)) * 2 = s * (2*n-M) := by
    rw [mul_two]
    conv_lhs => rhs; rw [← sum_range_reflect (fun i => n-1-i) s]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range s, (2*n-M) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        dsimp [s,M] at *
        omega
      _ = _ := by simp
  rw [bins]
  change _ = s * (2*n-M) / 2
  rw [← pair, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem truncTail_closed (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    truncTail n m = ((n:ℚ) - (min n m : ℕ) - 1) / 2^(min n m) + 1/2^n := by
  let M := min n m
  let s := M-1
  have hM : M = min n m := rfl
  have hs : s = min n m - 1 := rfl
  let F (j : ℕ) : ℚ := ((n:ℚ)-j-1)/2^j
  unfold truncTail orderSum
  conv_lhs => arg 1; rw [← split_bins n m hn hm]
  rw [sum_range_add]
  change (∑ i ∈ range s, (n-1-i) • (if m < i+2 then 1/2^(i+2) else 0 : ℚ)) +
    (∑ j ∈ range (n-M), (n-1-(s+j)) • (if m < s+j+2 then 1/2^(s+j+2) else 0 : ℚ)) = _
  have zero : (∑ i ∈ range s, (n-1-i) • (if m < i+2 then 1/2^(i+2) else 0 : ℚ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp [show ¬m < i+2 by omega]
  rw [zero, zero_add]
  calc
    _ = ∑ j ∈ range (n-M), (F (M+j) - F (M+(j+1))) := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [ite_eq_left (show m < s+j+2 by omega), show s+j+2 = M+j+1 by omega,
        show n-1-(s+j) = n-(M+j) by omega, nsmul_eq_mul, Nat.cast_sub (by omega : M+j ≤ n)]
      simp only [F, ← Nat.add_assoc, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ = _ := by
      rw [sum_range_sub' (fun t => F (M+t)), Nat.add_zero, show M+(n-M) = n by omega]
      simp [F, M]
      ring

theorem truncAdmits_zero_iff (n m : ℕ) :
    truncAdmits n m 0 = true ↔ 1 ≤ m ∧ n ≤ m := by
  simp only [truncAdmits, decide_eq_true_eq, le_refl, true_and]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm, by_contra fun hn => ?_⟩
    have lt : m < n := by omega
    have hpos : 0 < truncTail n m := by
      rw [truncTail_closed n m (by omega) hm, min_eq_right lt.le]
      have hc : (m:ℚ)+1 ≤ n := by exact_mod_cast lt
      exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (by positivity)) (by positivity)
    have hb : 0 < truncBound n m := lt_min (by norm_num) (mul_pos (by norm_num) hpos)
    exact (not_lt_of_ge h) hb
  · rintro ⟨hm,hn⟩
    exact ⟨hm, by simp [truncBound, truncTail_full n m hn]⟩

theorem truncAdmits_negative (n m : ℕ) {budget : ℚ} (hb : budget < 0) :
    truncAdmits n m budget = false := by simp [truncAdmits, not_le_of_gt hb]

/-- Signed elementary Phase leaves of each disjoint controlled-phase macro. -/
def cpPhaseAngles (θ : Angle) : Multiset Angle := {θ/2, θ/2, -(θ/2)}

private theorem phaseProgram_hist {r : Reg} (ps : List (CrossPair r)) :
    phaseHistogram (phaseProgram ps) = (↑(ps.map CrossPair.angle) : Multiset Angle).bind cpPhaseAngles := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change phaseHistogram p.gate + phaseHistogram (phaseProgram ps) =
      (p.angle ::ₘ (ps.map CrossPair.angle : Multiset Angle)).bind cpPhaseAngles
    rw [Multiset.cons_bind, ih]
    exact congrArg (· + _) (cphase_histogram p.control p.target p.distinct p.angle)

theorem plan_phaseHistogram {r : Reg} (p : QFTPlan r) :
    phaseHistogram (lowerPlan p) = (logicalCPHistogram p).bind cpPhaseAngles := by
  induction p with
  | empty | singleton => rfl
  | split r _ right ps left ihr ihl =>
    change phaseHistogram (lowerPlan right) + (phaseHistogram (phaseProgram ps) +
      (phaseHistogram (lowerPlan left) + 0)) = _
    rw [ihr, ihl, phaseProgram_hist, logicalCPHistogram, Multiset.add_bind, Multiset.add_bind, add_zero, add_assoc]

theorem trunc_phaseHistogram (r : Reg) (m : ℕ) :
    phaseHistogram (lowerPlan (truncPlan r m)) =
      (orderSum (regSize r) (fun k => if k ≤ m then ({2/2^k} : Multiset Angle) else 0)).bind cpPhaseAngles := by
  rw [plan_phaseHistogram, trunc_histogram]

theorem trunc_count_at (r : Reg) (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ regSize r) :
    (logicalCPHistogram (truncPlan r m)).count (2/2^k) = regSize r - k + 1 := by
  rw [trunc_histogram, orderSum, Multiset.count_sum']
  have inj {s t : ℕ} (h : (2:ℚ)/2^s = 2/2^t) : s = t := by
    apply pow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num : (2:ℚ) ≠ 1)
    field_simp at h
    linarith
  rw [Finset.sum_eq_single (k-2)]
  · simp only [show k-2+2 = k by omega, hm, ↓reduceIte, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    omega
  · intro j _ hj
    rw [Multiset.count_nsmul]
    by_cases hb : j+2 ≤ m
    · have hne : (2:ℚ)/2^k ≠ 2/2^(j+2) := fun h => hj (by have := inj h; omega)
      simp [hb, hne]
    · simp [hb]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

end ArithmeticAQFT
