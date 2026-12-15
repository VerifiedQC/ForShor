import ForShor.Extensions.VE2.WordBudget

/-! D5 readout: charge every retained classically controlled word at full weight.
The short words k=2,3 use their P15 allowances too. -/
namespace Shor.VE2.Native.Words

def feedbackCost (t : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (min 25 t), wordError (d + 2)

def windowCost (P n : ℕ) : ℚ := ∑ t ∈ Finset.range n, feedbackCost (P + t)

theorem word_nonneg (d : ℕ) (hd : d < 25) : 0 ≤ wordError (d + 2) := by
  have h : ∀ i : Fin 25, 0 ≤ wordError (i.val + 2) := by decide +kernel
  exact h ⟨d, hd⟩

theorem feedback_nonneg (t : ℕ) : 0 ≤ feedbackCost t := by
  apply Finset.sum_nonneg
  intro d hd
  exact word_nonneg d (lt_of_lt_of_le (Finset.mem_range.mp hd) (min_le_left _ _))

theorem feedback_total : ∑ t ∈ Finset.range 4096, feedbackCost t = readoutWordSum := by
  have expand (t : ℕ) : feedbackCost t =
      ∑ d ∈ Finset.range 25, if d < t then wordError (d + 2) else 0 := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range 25).filter (· < t) = Finset.range (min 25 t) := by
      ext d; simp [lt_min_iff]
    rw [eq, feedbackCost]
  simp_rw [expand]
  rw [Finset.sum_comm, readoutWordSum, Leaf.sf_rows_list_sum]
  apply Finset.sum_congr rfl
  intro d _
  have eq : (Finset.range 4096).filter (d < ·) = Finset.Ico (d + 1) 4096 := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter, eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show 4096 - (d + 1) = 4095 - d by omega]

theorem window_total (A : ℕ → Reg) (M : ℕ) (h : W1.windowOffset A M = 4096) :
    ∑ i ∈ Finset.range M, windowCost (W1.windowOffset A i) (A i).width = readoutWordSum := by
  have split (m : ℕ) : ∑ i ∈ Finset.range m, windowCost (W1.windowOffset A i) (A i).width =
      ∑ t ∈ Finset.range (W1.windowOffset A m), feedbackCost t := by
    induction m with
    | zero => simp [W1.windowOffset]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih, show W1.windowOffset A (i + 1) =
        W1.windowOffset A i + (A i).width from Finset.sum_range_succ _ _, Finset.sum_range_add]
      rfl
  rw [split M, h, feedback_total]

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.window_total
