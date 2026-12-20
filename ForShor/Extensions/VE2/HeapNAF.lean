import ForShor.Extensions.VE2.LeafAllowance
import ForShor.ShorVerification.Implementation.AF.Proofs.Kick

namespace Shor.VE2.HeapDigits

open Shor.AF.Kick Shor.AF11.SF

/-- The fuel in `nafDigits` cannot cut off a nonzero remainder. -/
theorem naf_fuel_stable (f g j : ℕ) (k : ℤ) (hk : 0 ≤ k)
    (hf : k < (f : ℤ)) (hg : k < (g : ℤ)) :
    nafDigitsAux f k j = nafDigitsAux g k j := by
  induction f generalizing g j k with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      push_cast at hf hg
      by_cases h0 : k = 0
      · simp [nafDigitsAux, h0]
      by_cases hodd : k % 2 = 1
      · have h4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        simp only [nafDigitsAux, ite_eq_right h0, ite_eq_left hodd]
        refine congrArg (List.cons (j, 2 - k % 4)) ?_
        apply ih <;> omega
      · simp only [nafDigitsAux, ite_eq_right h0, ite_eq_right hodd]
        apply ih <;> omega

private theorem gap_filter (rows : List (ℕ × ℤ)) (keep : ℕ × ℤ → Bool) (a : ℕ)
    (h : sf_Gap a (rows.map (·.1))) : sf_Gap a ((rows.filter keep).map (·.1)) := by
  induction rows generalizing a with
  | nil => simp [sf_Gap]
  | cons r tail ih =>
    obtain ⟨har, ht⟩ := h
    have htail := ih (r.1 + 2) ht
    by_cases hr : keep r = true
    · rw [List.filter_cons_of_pos hr]
      exact ⟨har, htail⟩
    · rw [List.filter_cons_of_neg (by simpa using hr)]
      exact sf_Gap_mono a (r.1 + 2) _ (le_trans har (Nat.le_add_right r.1 2)) htail

private theorem cast_weight_sum (rows : List (ℕ × ℤ)) :
    (((rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum : ℤ) : ℚ) =
      (rows.map fun r => (r.2 : ℚ) * 2 ^ r.1).sum := by
  induction rows with
  | nil => simp
  | cons r tail ih => simp [ih]

/-- heap.py:62–64. Reduce first, retain only positions strictly below A. -/
theorem retained_digits (C : ℤ) (A : ℕ) (hA : 1 ≤ A) :
    let rows := rowsOfK (C % (2 : ℤ) ^ A).toNat A 0
    sf_Gap 0 (rows.map (·.1)) ∧
      (∀ r ∈ rows, r.1 < A ∧ (r.2 = 1 ∨ r.2 = -1)) ∧
      (rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum % (2 : ℤ) ^ A = C % (2 : ℤ) ^ A := by
  let n := (C % (2 : ℤ) ^ A).toNat
  intro rows
  refine ⟨?_, ?_, ?_⟩
  · exact gap_filter (nafDigits n) (fun r => r.1 < A + 0) 0 (sf_naf_gap n)
  · intro r hr
    change r ∈ (nafDigits n).filter (fun x => x.1 < A + 0) at hr
    obtain ⟨hmem, hlt⟩ := List.mem_filter.mp hr
    exact ⟨by simpa using hlt, sf_naf_aux_digits (n + 2) n 0 r hmem⟩
  · obtain ⟨q, hq⟩ := sf_rowsOfK_sum n A 0
    have hs : (rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum = (n : ℤ) - 2 ^ A * q := by
      have hcast : (((rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum : ℤ) : ℚ) =
          (((n : ℤ) - 2 ^ A * q : ℤ) : ℚ) := by
        rw [cast_weight_sum]
        push_cast
        simpa only [Nat.add_zero] using hq
      exact_mod_cast hcast
    have hn : (n : ℤ) = C % (2 : ℤ) ^ A :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [hs, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left, hn]
    exact Int.emod_emod_of_dvd _ dvd_rfl

private theorem split_signed_rows (rows : List (ℕ × ℤ))
    (signs : ∀ r ∈ rows, r.2 = 1 ∨ r.2 = -1) :
    (((rows.filter fun r => r.2 == 1).map (·.1)).map fun i => (2 : ℤ) ^ i).sum -
      (((rows.filter fun r => r.2 == -1).map (·.1)).map fun i => (2 : ℤ) ^ i).sum =
      (rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum := by
  induction rows with
  | nil => simp
  | cons r tail ih =>
    obtain ⟨i, d⟩ := r
    have hd : d = 1 ∨ d = -1 := signs (i, d) List.mem_cons_self
    have ht := ih (fun x hx => signs x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    rw [← ht]
    have hpn : ((1 : ℤ) == -1) = false := by decide
    have hnp : ((-1 : ℤ) == 1) = false := by decide
    rcases hd with rfl | rfl <;> simp [List.filter_cons, hpn, hnp] <;> ring

/-- heap.py:63–65. The sign partition counts every retained weight exactly once. -/
theorem split_weights (C : ℤ) (A : ℕ) (hA : 1 ≤ A) :
    let rows := rowsOfK (C % (2 : ℤ) ^ A).toNat A 0
    let pos := (rows.filter fun r => r.2 == 1).map (·.1)
    let negCols := (rows.filter fun r => r.2 == -1).map (·.1)
    (pos.map fun i => (2 : ℤ) ^ i).sum - (negCols.map fun i => (2 : ℤ) ^ i).sum =
      (rows.map fun r => r.2 * (2 : ℤ) ^ r.1).sum := by
  intro rows pos negCols
  exact split_signed_rows rows (fun r hr => ((retained_digits C A hA).2.1 r hr).2)

end Shor.VE2.HeapDigits
