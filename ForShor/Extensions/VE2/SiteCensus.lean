import ForShor.Extensions.VE2.BudgetE

/-! D4: split the selected31 ledger into the three turn allowances in `Setup.winBudget`.
This deals only with the ledger. The site operators still require `PhaseSiteWithin`. -/

namespace Shor.VE2.Leaf

theorem selected31_roles :
    ∀ r ∈ selected31Records, r.role = 1 ∨ r.role = 2 ∨ r.role = 5 := by
  have h : selected31Records.all (fun r => r.role == 1 || r.role == 2 || r.role == 5) = true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] using h

private theorem split_roles (rs : List Rec)
    (h : ∀ r ∈ rs, r.role = 1 ∨ r.role = 2 ∨ r.role = 5) :
    2 * Real.pi * ((siteAllowance rs 1 + siteAllowance rs 2 + siteAllowance rs 5 : ℚ) : ℝ) =
      (rs.map fun r => (r.mult : ℝ) * (2 * Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ))).sum := by
  induction rs with
  | nil => simp [siteAllowance]
  | cons r rs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold siteAllowance at ht ⊢
    rw [List.map_cons, List.sum_cons, ← ht]
    rcases h r (by simp) with h1 | h2 | h5
    · simp [h1]; ring
    · simp [h2]; ring
    · simp [h5]; ring

/-- Real π, with each role's multiplicity and conversion from turns included exactly once. -/
theorem selected31_phase :
    157 * (2 * Real.pi * ((siteAllowance selected31Records 1 + siteAllowance selected31Records 2 +
      siteAllowance selected31Records 5 : ℚ) : ℝ)) = Budget.ephaseReal :=
  congrArg (fun x : ℝ => 157 * x) (split_roles selected31Records selected31_roles)

end Shor.VE2.Leaf

#print axioms Shor.VE2.Leaf.selected31_phase
