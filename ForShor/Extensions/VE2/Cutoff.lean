/-
Provenance (VE-2, V7 readout cutoff: the per-round charge; by hand). IF source: NX:52–65 (`ReadoutReset`: keep the
phases −π/2^{k−s} with max(0, k+1−cutoff) ≤ s < k), OB:50–56 (`readout_counts`, `readout_omission`), PR "Readout".
ForShor: `Readout.ApproxTests.phase_shift_dist_le` (phase-angle perturbation), the `ρ_j` slot of
`semiclassical_dist_le_sum_errors_finite`.
-/
import ForShor.Extensions.VE2.MGateX
import ForShor.ShorVerification.Implementation.Readout.Proofs.ApproxTests

/-!
# Readout cutoff (V7): per-round and total charge

**Convention.** `ffAngleWin o c j r` keeps the earlier outcomes `i ∈ [j − c, j)`, i.e. the phases `π/2^d` with
`d = j − i ≤ c`. IF's "cutoff 26" keeps `d = k − s ≤ 25` (denominator exponent `d + 1 ∈ [2, 26]`), so it is
`c = 25` here.

* `phase_cutoff_le`: dropping the phases with `d > c` moves round `j` by at most `π · dropW c j` in operator norm,
  `dropW c j = Σ_{i < j − c} 2^{−(j−i)} ≤ 2^{−c}` (`dropW_le`).
* `sum_dropW_le`: over `L` rounds, `Σ_j dropW c j ≤ (L − c − 1)/2^c`.
* `cutoff_e`: at (e) (`L = 4096`, `c = 25`) the total charge `π Σ_j dropW` is at most `3.81121e-4`, IF's Eom.
-/

namespace Shor.VE2.Cutoff

open Shor Shor.VE2

/-- The dropped weight of round `j`: `Σ_{i < j − c} 2^{−(j − i)}`. -/
def dropW (c j : ℕ) : ℚ := ∑ i ∈ Finset.range (j - c), (1 : ℚ) / 2 ^ (j - i)

theorem geom_tail (t c : ℕ) :
    ∑ i ∈ Finset.range t, (1 : ℚ) / 2 ^ (c + t - i) = 1 / 2 ^ c - 1 / 2 ^ (c + t) := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have e : ∀ i ∈ Finset.range t, (1 : ℚ) / 2 ^ (c + (t + 1) - i) = 1 / 2 ^ ((c + 1) + t - i) :=
      fun i _ => by congr 2; omega
    rw [Finset.sum_congr rfl e, ih (c + 1), show c + (t + 1) - t = c + 1 by omega,
      show c + 1 + t = c + (t + 1) by omega, pow_succ]
    field_simp
    ring

theorem dropW_eq {c j : ℕ} (h : c ≤ j) : dropW c j = 1 / 2 ^ c - 1 / 2 ^ j := by
  obtain ⟨t, rfl⟩ : ∃ t, j = c + t := ⟨j - c, by omega⟩
  unfold dropW
  rw [show c + t - c = t by omega, geom_tail]

theorem dropW_le (c j : ℕ) : dropW c j ≤ 1 / 2 ^ c := by
  by_cases h : c ≤ j
  · rw [dropW_eq h]
    have : (0 : ℚ) < 1 / 2 ^ j := by positivity
    linarith
  · unfold dropW
    rw [show j - c = 0 by omega]
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity

theorem dropW_nonneg (c j : ℕ) : 0 ≤ dropW c j :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem dropW_of_le {c j : ℕ} (h : j ≤ c) : dropW c j = 0 := by
  unfold dropW
  rw [show j - c = 0 by omega]
  simp

/-- The full window minus the cut window: the dropped phases, all of the same sign. -/
theorem ffAngleWin_cut (o c j : ℕ) (r : Record) :
    ffAngleWin o c j r = ffAngleWin o j j r +
      ∑ i ∈ Finset.range (j - c), (if r.getD (o + i) false then (1 : ℚ) else 0) / 2 ^ (j - i) := by
  unfold ffAngleWin
  rw [Nat.sub_self, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j - c)) (Nat.sub_le j c)]
  ring

theorem dropped_le (o c j : ℕ) (r : Record) :
    0 ≤ ∑ i ∈ Finset.range (j - c), (if r.getD (o + i) false then (1 : ℚ) else 0) / 2 ^ (j - i) ∧
      ∑ i ∈ Finset.range (j - c), (if r.getD (o + i) false then (1 : ℚ) else 0) / 2 ^ (j - i) ≤ dropW c j := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  · apply Finset.sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (by positivity)
    split_ifs <;> norm_num

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **Per-round cutoff charge.** The cut feed-forward phase is within `π · dropW c j` of the full one. -/
theorem phase_cutoff_le {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (q o c j : ℕ) (r : Record) (φ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.Phase q (ffAngleWin o c j r)) φ -
        LowerGateClass.evalL (LowGate.Phase q (ffAngleWin o j j r)) φ‖ ≤
      Real.pi * (dropW c j : ℝ) * ‖φ‖ := by
  set δ : Angle := ∑ i ∈ Finset.range (j - c), (if r.getD (o + i) false then (1 : ℚ) else 0) / 2 ^ (j - i)
    with hδ
  rw [ffAngleWin_cut o c j r, ← hδ]
  refine (Readout.ApproxTests.phase_shift_dist_le q _ δ φ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  obtain ⟨h0, h1⟩ := dropped_le o c j r
  rw [← hδ] at h0 h1
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h0
  have hδ1 : ((δ : ℚ) : ℝ) ≤ (dropW c j : ℝ) := by exact_mod_cast h1
  rw [mul_comm (((Angle.toReal δ : ℝ) : ℂ)) Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, Angle.toReal, abs_of_nonneg (mul_nonneg hδ0 Real.pi_pos.le)]
  nlinarith [Real.pi_pos]

/-- **Total over `L` rounds.** -/
theorem sum_dropW_le (c L : ℕ) : ∑ j ∈ Finset.range L, dropW c j ≤ ((L - (c + 1) : ℕ) : ℚ) / 2 ^ c := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    by_cases h : L ≤ c
    · rw [dropW_of_le h, add_zero, show L + 1 - (c + 1) = 0 by omega]
      rw [show L - (c + 1) = 0 by omega] at ih
      simpa using ih
    · have := dropW_le c L
      rw [show L + 1 - (c + 1) = (L - (c + 1)) + 1 by omega]
      push_cast
      rw [add_div]
      linarith

/-- **The cutoff charge at (e)**: 4096 rounds, IF's cutoff 26 (`c = 25`), at most IF's Eom `3.81121e-4`. -/
theorem cutoff_e : Real.pi * ((∑ j ∈ Finset.range 4096, dropW 25 j : ℚ) : ℝ) ≤ 3.81121e-4 := by
  have h1 : ∑ j ∈ Finset.range 4096, dropW 25 j ≤ 4070 / 2 ^ 25 := by
    have := sum_dropW_le 25 4096
    norm_num at this ⊢
    exact this
  have hR : ((∑ j ∈ Finset.range 4096, dropW 25 j : ℚ) : ℝ) ≤ 4070 / 2 ^ 25 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have h0 : (0 : ℝ) ≤ ((∑ j ∈ Finset.range 4096, dropW 25 j : ℚ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg fun j _ => dropW_nonneg 25 j
  have hpi := Real.pi_lt_d4
  calc Real.pi * ((∑ j ∈ Finset.range 4096, dropW 25 j : ℚ) : ℝ) ≤ 3.1416 * (4070 / 2 ^ 25) :=
        mul_le_mul hpi.le hR h0 (by norm_num)
    _ ≤ 3.81121e-4 := by norm_num

end Shor.VE2.Cutoff
