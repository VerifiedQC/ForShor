import ForShor.Extensions.W1.F0
import ForShor.Extensions.VE2.EkeraOrder

/-! Explicit single-run order-recovery floor at the SPEC §5 parameters.
This is arithmetic on the named bound, not a proof of Theorem 3. -/
namespace Shor.VE2.Native
open W1.F0

private theorem offset_loss :
    (1 / Real.pi ^ 2) * (2 / 100 + 1 / 100 ^ 2 + 1 / (3 * 100 ^ 3)) ≤ 0.00206 := by
  have hpi : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private theorem smooth_loss : 1 / (100 * Real.logb 2 (100 * 2047)) ≤ 0.00059 := by
  have hl : 17 ≤ Real.logb 2 (100 * 2047) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num),
      show (17 : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  calc
    _ ≤ 1 / (100 * (17 : ℝ)) := one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left hl (by norm_num))
    _ ≤ _ := by norm_num

set_option exponentiation.threshold 4096 in
private theorem finite_loss {r : ℕ} (hr : r < 2 ^ 2047) :
    Real.pi ^ 2 * (r : ℝ) * (2 * 100 + 1) / (2 : ℝ) ^ 4096 ≤ 0.00001 := by
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hr' : (r : ℝ) ≤ 2 ^ 2047 := by exact_mod_cast hr.le
  rw [div_le_iff₀ (by positivity), show 4096 = 2047 + 2049 by decide, pow_add]
  calc
    _ ≤ 16 * (2 : ℝ) ^ 2047 * (2 * 100 + 1) := by gcongr
    _ = 3216 * (2 : ℝ) ^ 2047 := by ring
    _ ≤ 0.00001 * (2 : ℝ) ^ 2049 * 2 ^ 2047 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        (3216 : ℝ) ≤ 0.00001 * 2 ^ 29 := by norm_num
        _ ≤ 0.00001 * 2 ^ 2049 := by gcongr <;> norm_num
    _ = _ := by ring

set_option exponentiation.threshold 4096 in
theorem ekera_rate {r : ℕ} (hr : r < 2 ^ 2047) :
    0.9927 ≤ ekeraThm3Bound 2047 2049 100 100 r - 0.0046373 := by
  unfold ekeraThm3Bound
  rw [show 2047 + 2049 = 4096 by decide, Nat.cast_ofNat, Nat.cast_ofNat, le_sub_iff_add_le]
  refine le_trans (b := (1 - 0.00206 - 0.00001) * (1 - 0.00059)) (by norm_num) ?_
  exact mul_le_mul (by linarith [offset_loss, finite_loss hr]) (by linarith [smooth_loss])
    (by norm_num) (by linarith [offset_loss, finite_loss hr])

/-- Instantiate the arithmetic at the admitted base, using the order certificate at 51. -/
theorem LayoutNV.fixture_ekera_rate :
    0.9927 ≤ ekeraThm3Bound 2047 2049 100 100 (ord 51 ifN LayoutNV.fixture.coprime) - 0.0046373 :=
  ekera_rate LayoutNV.fixture_order_lt

end Shor.VE2.Native

#print axioms Shor.VE2.Native.ekera_rate
#print axioms Shor.VE2.Native.LayoutNV.fixture_ekera_rate
