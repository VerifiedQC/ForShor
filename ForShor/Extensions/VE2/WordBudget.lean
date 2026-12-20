import ForShor.Extensions.VE2.BudgetE
import ForShor.Extensions.VE2.WordSynthesis

/-! Selected31 numerical budget with outward bounds for the assigned IF words.
The sum uses the intrinsic error of each pinned word. Relating it to the actual
record law still requires the labelled `WordAccuracy` and the branch estimates. -/

namespace Shor.VE2.Native.Words

open Shor.W1.RunSharp Shor.VE2.Budget Shor.VE2.Leaf

/-- Exponent k = i + 2 occurs 4096 - (k - 1) times at cutoff 26. -/
def readoutWordSum : ℚ :=
  ((List.range 25).map fun i => ((4095 - i : ℕ) : ℚ) * wordError (i + 2)).sum

theorem readoutWordSum_bounds :
    126 / 10 ^ 10 < readoutWordSum ∧ readoutWordSum ≤ 1265 / 10 ^ 11 := by
  decide +kernel

/-- The inverse is charged here as well, even though terminal cleanup preserves records. -/
theorem intrinsic_pair_bounds :
    (86 / 10 ^ 13 : ℚ) < 2 * prefixError 33 33 ∧
      2 * prefixError 33 33 ≤ 863 / 10 ^ 14 := by
  decide +kernel

theorem phase_reference_bound : ephaseReal ≤ 1.30400e-3 := by
  have h7 := (Rat.cast_le (K := ℝ)).mpr Shor.VE2.Reference.ve_p9_bound
  have h8 := Shor.VE2.Reference.ve_p9_real
  unfold ephaseReal
  unfold EphaseRealClaim at h8
  push_cast at h7 h8
  linarith only [h7, h8]

/-- A budget for both the intrinsic sums and more conservative exported charges
when the caller supplies their outward bounds. -/
theorem total_outward {Esyn Ecat : ℝ} (hsyn : Esyn ≤ 1.265e-8) (hcat : Ecat ≤ 8.63e-12) :
    157 * winVal_e + ephaseReal + eqftReal + eomReal + Esyn + Ecat ≤ 0.0046373 := by
  linarith only [winVal_e_le, phase_reference_bound, eqftReal_le, eomReal_le, hsyn, hcat]

theorem total_intrinsic :
    157 * winVal_e + ephaseReal + eqftReal + eomReal + (readoutWordSum : ℝ) +
      2 * prepError ≤ 0.0046373 := by
  apply total_outward
  · have h := (Rat.cast_le (K := ℝ)).mpr readoutWordSum_bounds.2
    push_cast at h
    linarith only [h]
  · have h := (Rat.cast_le (K := ℝ)).mpr intrinsic_pair_bounds.2
    push_cast at h
    unfold prepError
    linarith only [h]

end Shor.VE2.Native.Words
