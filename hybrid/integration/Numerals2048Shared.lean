import Provider2048

/-!
# 2048 numerals shared by the balanced reference and the comparator-approximate provider

`BalancedReference2048` and `ProviderCmpApprox` each declared the same eight `Hybrid` theorems (the
`w = 2153` widths and ForShor's balanced site budget at `2154 × 2154`). Lean's import accepts such
copies silently (identical theorem types), so the duplication went unnoticed. They are declared
once here, statements and proofs unchanged, and both files import this module.

* `widths_2153`: register widths of a 2048-bit context at `w = 2153` (the `w = 2347` analogue is
  `Provider2048.widths_2347`).
* `reserveNeed_standard_2154`, `peakReserve_standard_2154`, `defaultPlan_2154_2049`,
  `defaultPlan_2154_2050`: ForShor's reserve and default-rule plan at the padded `2154 × 2154`
  product (kernel `decide +kernel` on ForShor's fuel forms).
* `sitePeak_2049_2154`, `sitePeak_2154_2050`, `sitePeak_2050_2154`: `Rec.sitePeak standardPolicy2
  Balanced.defaultRule` at the three balanced roots for `w = 2153`, given the pool capacities.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Widths at `w = 2153` -/

section Widths2153
variable {ctx : ArithmeticContext} (hb : Bench2048 ctx) (hw : ctx.work.width = 2153)
include hb hw

theorem widths_2153 :
    regSize ctx.data.active = 2048 ∧ regSize ctx.work.active = 2153 ∧
      regSize (dataCarry ctx) = 2049 ∧ regSize (wideOf ctx) = 2050 ∧
      regSize (coreLayout ctx).accum = 2049 ∧ regSize (coreLayout ctx).lowWork = 2153 ∧
      regSize (coreLayout ctx).highWork = 0 := by
  have hv := valuation_eq_zero_of_odd ctx hb.odd
  have hw0 : 0 < ctx.work.width := by omega
  refine ⟨hb.data, hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regSize_dataCarry, hb.data]
  · rw [regSize_wideOf ctx hw0, hb.data]
  · rw [regSize_accum, hb.data]
  · rw [regSize_lowWork, hv, hw]
  · rw [regSize_highWork ctx (by omega), hv]

end Widths2153

/-! ## ForShor's balanced site budget at `2154 × 2154` -/

theorem reserveNeed_standard_2154 :
    Policy.reserveNeed standardPolicy2 2154 2154 = (42902, 42902) := by
  rw [← reserveBudgetD_eq]
  decide +kernel

theorem peakReserve_standard_2154 : Rec.peakReserve standardPolicy2 2154 2154 = 251 := by
  rw [← peakReserveD_eq]
  decide +kernel

theorem defaultPlan_2154_2049 : Balanced.defaultPlan 2154 2049 = some ⟨[], 2154⟩ :=
  defaultPlan_pad (by norm_num) (by norm_num) (by norm_num)

theorem defaultPlan_2154_2050 : Balanced.defaultPlan 2154 2050 = some ⟨[], 2154⟩ :=
  defaultPlan_pad (by norm_num) (by norm_num) (by norm_num)

theorem sitePeak_2049_2154 {cx cz : ℕ} (hx : 43007 ≤ cx) (hz : 42902 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2049 cx 2154 cz = 356 := by
  have hx' : 2154 - 2049 + 42902 ≤ cx := by omega
  have hz' : 2154 - 2154 + 42902 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2049, Rec.planFits,
    reserveNeed_standard_2154, Rec.splitPeakOf, peakReserve_standard_2154, hx', hz']

theorem sitePeak_2154_2050 {cx cz : ℕ} (hx : 42902 ≤ cx) (hz : 43006 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2154 cx 2050 cz = 355 := by
  have hx' : 2154 - 2154 + 42902 ≤ cx := by omega
  have hz' : 2154 - 2050 + 42902 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2050, Rec.planFits,
    reserveNeed_standard_2154, Rec.splitPeakOf, peakReserve_standard_2154, hx', hz']

theorem sitePeak_2050_2154 {cx cz : ℕ} (hx : 43006 ≤ cx) (hz : 42902 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2050 cx 2154 cz = 355 := by
  have hx' : 2154 - 2050 + 42902 ≤ cx := by omega
  have hz' : 2154 - 2154 + 42902 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2050, Rec.planFits,
    reserveNeed_standard_2154, Rec.splitPeakOf, peakReserve_standard_2154, hx', hz']

#print axioms widths_2153
#print axioms reserveNeed_standard_2154
#print axioms peakReserve_standard_2154
#print axioms defaultPlan_2154_2049
#print axioms defaultPlan_2154_2050
#print axioms sitePeak_2049_2154
#print axioms sitePeak_2154_2050
#print axioms sitePeak_2050_2154

end Hybrid
