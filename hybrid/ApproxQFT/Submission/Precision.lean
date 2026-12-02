import ApproxQFT.Integration.CoreValidity

namespace ArithmeticAQFT.Submission
open Shor

/-- A rational precision family for executable width selection. -/
def precisionEta (k : ℕ) : ℚ := 1 / (2 * ((2 : ℚ)^k - 2))

private theorem denominator_bound (k : ℕ) (hk : 2 ≤ k) : (4 : ℚ) ≤ 2^k := by
  calc
    _ = (2 : ℚ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

theorem precisionEta_range (k : ℕ) (hk : 2 ≤ k) : 0 < precisionEta k ∧ precisionEta k < 1/2 := by
  have hd := denominator_bound k hk
  unfold precisionEta
  have hp : 0 < 2 * ((2 : ℚ)^k - 2) := by linarith
  exact ⟨div_pos (by norm_num) hp, (div_lt_iff₀ hp).2 (by linarith)⟩

theorem precisionEta_extra (k : ℕ) (hk : 2 ≤ k) : algorithm1ExtraBits (precisionEta k : ℝ) = 2*k := by
  have hd : (4 : ℝ) ≤ 2^k := by exact_mod_cast denominator_bound k hk
  have hn : (2 : ℝ)^k - 2 ≠ 0 := by linarith
  have he : 2 + 1 / (2 * (precisionEta k : ℝ)) = (2 : ℝ)^k := by
    unfold precisionEta
    push_cast
    field_simp [hn]
    ring
  rw [algorithm1ExtraBits, he, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  simp only [mul_one]
  have he' : ((2*k : ℕ) : ℝ) = 2*(k : ℝ) := by push_cast; rfl
  rw [← he', Nat.ceil_natCast]

theorem precisionEta_certifies {k : ℕ} (hk : 2 ≤ k) (data work : Reg)
    (hw : regSize work = regSize data + 2*k) :
    Algorithm1Precision (precisionEta k : ℝ) data work := by
  obtain ⟨h₀, h₁⟩ := precisionEta_range k hk
  have hr : (precisionEta k : ℝ) < ((1/2 : ℚ) : ℝ) := by exact_mod_cast h₁
  exact ⟨by exact_mod_cast h₀, by simpa using hr, by simpa only [precisionEta_extra k hk] using hw⟩

end ArithmeticAQFT.Submission
