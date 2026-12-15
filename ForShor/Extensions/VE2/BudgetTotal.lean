/-
Provenance (VE-2, V8 numerics; by hand). IF source: OB `budget` (OB:117–122), CL:11–14 (selected31 total
0.0046373). Efin is W1's `RunSharp.winVal_e` (= IF's per-window Efin at ε = 2^{−21}, pad 58); Ephase is lane ve2's
`Leaf` records (VE-P9 C7, C8, labelled hypotheses until VE-P9 is promoted); Eqft and Eom are `Budget`.
-/
import ForShor.Extensions.VE2.Budget
import ForShor.Extensions.VE2.LeafRecords
import ForShor.Extensions.W1.Proofs.RunSharpE

/-!
# VE-2 error budget at selected31: the total

`total_e`: with real π, `157 · Efin + Ephase + Eqft + Eom + Esyn + Ecat ≤ 0.0046373`, IF's admitted total, given
VE-P9's C7/C8 (Ephase), the readout-synthesis bound `Esyn ≤ 1.26e-8` (part of the labelled hypothesis H_syn) and
the catalyst-boundary bound `Ecat ≤ 8.6e-12` (prep/inverse-prep words, also H_syn). Margin ≈ 9e-7.
-/

namespace Shor.VE2.Budget

open Shor.W1.RunSharp Shor.VE2.Leaf

/-- W1's per-window Efin at (e), sharper than `RunSharpE`'s working bound. -/
theorem winVal_e_le : winVal_e ≤ 6.8109e-6 := by
  have hs : Real.sqrt (1 / (2 * ((2 : ℝ) ^ 37 - 1))) ≤ 19074 / 10000000000 := by
    calc Real.sqrt (1 / (2 * ((2 : ℝ) ^ 37 - 1))) ≤ Real.sqrt ((19074 / 10000000000 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 19074 / 10000000000 := Real.sqrt_sq (by norm_num)
  have hpi := Real.pi_lt_d4
  unfold winVal_e εe
  have : 2 * Real.pi * (1 / (2 : ℝ) ^ 21) ≤ 2 * 3.1416 * (1 / 2 ^ 21) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have : 2 * (19074 / 10000000000 : ℝ) + 2 * 3.1416 * (1 / 2 ^ 21) ≤ 6.8109e-6 := by norm_num
  linarith

/-- The real Ephase of the selected31 records (VE-P9 C8's left side). -/
noncomputable def ephaseReal : ℝ :=
  (157 : ℝ) * ((selected31Records.map fun r =>
      (r.mult : ℝ) * (2 * Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ))).sum)

/-- Eqft at (e), real π. -/
noncomputable def eqftReal : ℝ := 2 * 157 * Real.pi * ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ)

/-- Eom at (e), real π. -/
noncomputable def eomReal : ℝ := 2 * Real.pi * (eomSum 4096 26 : ℝ)

theorem eqftReal_le : eqftReal ≤ 1.8820e-3 := by
  unfold eqftReal
  have h1 : qftCensus 2106 31 + qftCensus 2049 31 ≤ 4097 / 2 ^ 31 := by
    have a := qftCensus_le (p := 31) (w := 2106) (by norm_num) (by norm_num)
    have b := qftCensus_le (p := 31) (w := 2049) (by norm_num) (by norm_num)
    norm_num at a b ⊢
    linarith
  have hR : ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ) ≤ 4097 / 2 ^ 31 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have h0 : (0 : ℝ) ≤ ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ qftCensus 2106 31 + qftCensus 2049 31 :=
      add_nonneg (qftCensus_nonneg _ _) (qftCensus_nonneg _ _)
    exact_mod_cast this
  have hpi := Real.pi_lt_d4
  calc 2 * 157 * Real.pi * ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ)
      ≤ 2 * 157 * 3.1416 * (4097 / 2 ^ 31) := by
        have := mul_le_mul hpi.le hR h0 (by norm_num)
        nlinarith
    _ ≤ 1.8820e-3 := by norm_num

theorem eomReal_le : eomReal ≤ 3.8107e-4 := by
  unfold eomReal
  have h1 : eomSum 4096 26 ≤ 4070 / 2 ^ 26 := by
    have := eomSum_le 4096 26
    norm_num at this ⊢
    exact this
  have hR : (eomSum 4096 26 : ℝ) ≤ 4070 / 2 ^ 26 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this
    exact this
  have h0 : (0 : ℝ) ≤ (eomSum 4096 26 : ℝ) := by exact_mod_cast eomSum_nonneg 4096 26
  have hpi := Real.pi_lt_d4
  calc 2 * Real.pi * (eomSum 4096 26 : ℝ) ≤ 2 * 3.1416 * (4070 / 2 ^ 26) := by
        have := mul_le_mul hpi.le hR (by exact h0) (by norm_num)
        linarith
    _ ≤ 3.8107e-4 := by norm_num

/-- **The VE-2 error total at selected31** is at most IF's admitted `0.0046373`. -/
theorem total_e (hC7 : EphaseBoundClaim) (hC8 : EphaseRealClaim) {Esyn Ecat : ℝ}
    (hsyn : Esyn ≤ 1.26e-8) (hcat : Ecat ≤ 8.6e-12) :
    157 * winVal_e + ephaseReal + eqftReal + eomReal + Esyn + Ecat ≤ 0.0046373 := by
  have hP : ephaseReal ≤ 1.30400e-3 := by
    have h7 := (Rat.cast_le (K := ℝ)).mpr hC7
    push_cast at h7
    unfold ephaseReal
    unfold EphaseRealClaim at hC8
    push_cast at hC8
    linarith
  have := winVal_e_le
  have := eqftReal_le
  have := eomReal_le
  linarith

end Shor.VE2.Budget
