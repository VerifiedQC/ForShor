import ForShor.Extensions.VE2.V8Sum

/-! Fixed precision and D4 allowances, variable window count. The old
aggregate estimates calibrate local charges via exact identities only. -/
namespace Shor.VE2.Native.RunLayout

open Words W1.RunSharp

noncomputable def comparisonCharge {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) : ℝ :=
  (∑ i ∈ Finset.range R.sched.length, roundCharge S i) +
    (assignedReadout R.run : ℝ) + (assignedPair R.run : ℝ)

noncomputable def countLedger (m : ℕ) : ℝ :=
  (m : ℝ) * (winVal_e + phasePer + qftPer) + Budget.eomReal + (readoutWordSum : ℝ) + 2 * prepError

/-- Outward-rounded certificate, not a lower bound on the actual distance. -/
noncomputable def comparisonCap (m : ℕ) : ℝ :=
  (m : ℝ) * 2.7104e-5 + 3.8107e-4 + 1.265e-8 + 8.63e-12

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}

theorem PulseLink.comparison_charge (h : R.PulseLink S) :
    R.comparisonCharge S ≤ countLedger R.sched.length := by
  have base := h.sum_roundCharge
  rw [phase_assignment_count] at base
  rw [comparisonCharge, R.assignedReadout_of_sum h.fit.1, R.assignedPair_eq h.fixed.cat,
    Rat.cast_mul, Rat.cast_ofNat, countLedger, mul_add (R.sched.length : ℝ) _ qftPer,
    mul_add (R.sched.length : ℝ) _ phasePer]
  exact add_le_add (add_le_add base le_rfl) le_rfl

theorem countLedger_le (m : ℕ) : countLedger m ≤ comparisonCap m := by
  have phase : 157 * phasePer ≤ 1.30400e-3 :=
    (show 157 * phasePer = Budget.ephaseReal from Leaf.selected31_phase).trans_le phase_reference_bound
  have qft := qftPer_reference.trans_le Budget.eqftReal_le
  have per : winVal_e + phasePer + qftPer ≤ 2.7104e-5 := by
    linarith only [Budget.winVal_e_le, phase, qft]
  have readout : (readoutWordSum : ℝ) ≤ 1.265e-8 := by
    have upper := (Rat.cast_le (K := ℝ)).mpr readoutWordSum_bounds.2
    push_cast at upper
    linarith only [upper]
  have pair : 2 * prepError ≤ 8.63e-12 := by
    have upper := (Rat.cast_le (K := ℝ)).mpr intrinsic_pair_bounds.2
    push_cast at upper
    unfold prepError
    linarith only [upper]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left per (Nat.cast_nonneg m))
    Budget.eomReal_le) readout) pair

theorem comparisonCap_reference : comparisonCap 157 ≤ 0.0046373 := by
  norm_num [comparisonCap]

/-- Certificate comparisons only. Missing either test does not refute a
smaller true error. No claim of order recovery is made. -/
theorem comparisonCap_boundaries :
    comparisonCap 156 ≤ 0.00468 ∧ comparisonCap 157 ≤ 0.00468 ∧
    comparisonCap 158 ≤ 0.00468 ∧ 0.00468 < comparisonCap 159 ∧
    comparisonCap 159 ≤ 0.005 ∧ 0.005 < comparisonCap 256 := by
  norm_num [comparisonCap]

end Shor.VE2.Native.RunLayout
