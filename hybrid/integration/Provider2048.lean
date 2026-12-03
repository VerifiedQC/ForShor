import ProviderInstances

/-!
# 2048-bit instances of the balanced-aware and a stacked provider core

Field-draft widths: data `d = 2048`, work `w = 2347` (η = 2^-150), odd `N` (`Bench2048`),
`standardLowerer`, ForShor's `Balanced.defaultRule`.

## The balanced split at the hybrid's four balanced sites

The roots: root R1 (`2049 × 2348`), root R2 (`2348 × 2050`), root R5 (`2050 × 2348`) and the Step 4 product P4a/b
(`lowWork × accum`, `2348 × 2050`) are padded by the default rule to one `2348 × 2348` product
(`defaultPlan 2348 2049`, `defaultPlan 2348 2050`). ForShor's `Balanced.siteNeed` there is
`(43007, 42708)`, `(42708, 43006)`, `(43006, 42708)`, `(42708, 43006)` (`siteNeed_*`), so
`SplitFit` holds at all four sites **iff** the pools have at least `(43008, 43007)` qubits
(`balancedSplitFit_iff_2347`) — exactly `CoreSitesFit standardLowerer`'s bound
(`coreSitesFit_standard_iff`): under the core's own fit, ForShor's guard passes at every balanced
site and the site is split as `balanceU` splits it (`balancedSplit_of_coreSitesFit_2347`, with
`balancedCircuit_eq_balanceU`). No larger pool is needed.

## Peaks (equalities, ForShor's `peakQubitsFor`, core only)

* balanced: `Rec.sitePeak` at the four sites is `556`, `555`, `555`, `555`, so the balanced core
  peaks at **`4399 + 558`** (`balancedCore_peak_standard_2347`), against `4399 + 1154` for the
  unbalanced policy core (`hybridCoreWith_peak_standard_2347`; side by side:
  `balanced_vs_policy_peak_2347`);
* stacked (balanced roots and Step 4 products, ApproxQFT's lowered transform in the `work` family
  at any cutoffs, the hybrid's approximate CT in the `data` family at `t = 85`, the comparator
  exact): also **`4399 + 558`** (`stackedCore_peak_standard_2347`); its retained terms fit under the
  same pools (`stacked_fit_2347`). Its error is `stackedCore_error`'s allowance.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Numerals -/

theorem reserveNeed_standard_2348 : Policy.reserveNeed standardPolicy2 2348 2348 = (42708, 42708) := by
  rw [← reserveBudgetD_eq]
  decide +kernel

theorem peakReserve_standard_2348 : Rec.peakReserve standardPolicy2 2348 2348 = 257 := by
  rw [← peakReserveD_eq]
  decide +kernel

theorem defaultPlan_2348_2050 : Balanced.defaultPlan 2348 2050 = some ⟨[], 2348⟩ :=
  defaultPlan_pad (by norm_num) (by norm_num) (by norm_num)

theorem sitePeak_2049_2348 {cx cz : ℕ} (hx : 43007 ≤ cx) (hz : 42708 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2049 cx 2348 cz = 556 := by
  have hx' : 2348 - 2049 + 42708 ≤ cx := by omega
  have hz' : 2348 - 2348 + 42708 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_step1_2048, Rec.planFits,
    reserveNeed_standard_2348, Rec.splitPeakOf, peakReserve_standard_2348, hx', hz']

theorem sitePeak_2348_2050 {cx cz : ℕ} (hx : 42708 ≤ cx) (hz : 43006 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2348 cx 2050 cz = 555 := by
  have hx' : 2348 - 2348 + 42708 ≤ cx := by omega
  have hz' : 2348 - 2050 + 42708 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2348_2050, Rec.planFits,
    reserveNeed_standard_2348, Rec.splitPeakOf, peakReserve_standard_2348, hx', hz']

theorem sitePeak_2050_2348 {cx cz : ℕ} (hx : 43006 ≤ cx) (hz : 42708 ≤ cz) :
    Rec.sitePeak standardPolicy2 Balanced.defaultRule 2050 cx 2348 cz = 555 := by
  have hx' : 2348 - 2050 + 42708 ≤ cx := by omega
  have hz' : 2348 - 2348 + 42708 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2348_2050, Rec.planFits,
    reserveNeed_standard_2348, Rec.splitPeakOf, peakReserve_standard_2348, hx', hz']

theorem siteNeed_2049_2348 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2049 2348 = (43007, 42708) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_step1_2048,
    Balanced.planNeedOf, reserveNeed_standard_2348]

theorem siteNeed_2348_2050 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2348 2050 = (42708, 43006) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_2348_2050,
    Balanced.planNeedOf, reserveNeed_standard_2348]

theorem siteNeed_2050_2348 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2050 2348 = (43006, 42708) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_2348_2050,
    Balanced.planNeedOf, reserveNeed_standard_2348]

theorem siteNeed_2049_2348_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2049 2348 =
      (43007, 42708) := siteNeed_2049_2348

theorem siteNeed_2348_2050_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2348 2050 =
      (42708, 43006) := siteNeed_2348_2050

theorem siteNeed_2050_2348_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2050 2348 =
      (43006, 42708) := siteNeed_2050_2348

/-- The values of ForShor's live terms the core needs at these widths (from `siteTerms`). -/
theorem standard_terms_2347 :
    Rec.qftPeak standardPolicy2 2347 = 238 ∧ Rec.qftPeak standardPolicy2 2049 = 212 ∧
      Rec.qftPeak standardPolicy2 2050 = 205 ∧ Rec.peakReserve standardPolicy2 2 2050 = 0 := by
  have a := congrArg (fun l => l[1]?) siteTerms_standard_2347
  have b := congrArg (fun l => l[2]?) siteTerms_standard_2347
  have c := congrArg (fun l => l[4]?) siteTerms_standard_2347
  have d := congrArg (fun l => l[5]?) siteTerms_standard_2347
  simp only [siteTerms] at a b c d
  simp_all

/-! ## Widths of a 2048-bit context -/

section Widths
variable {ctx : ArithmeticContext} (hb : Bench2048 ctx) (hw : ctx.work.width = 2347)
include hb hw

theorem widths_2347 :
    regSize ctx.data.active = 2048 ∧ regSize ctx.work.active = 2347 ∧
      regSize (dataCarry ctx) = 2049 ∧ regSize (wideOf ctx) = 2050 ∧
      regSize (coreLayout ctx).accum = 2049 ∧ regSize (coreLayout ctx).lowWork = 2347 ∧
      regSize (coreLayout ctx).highWork = 0 := by
  have hv := valuation_eq_zero_of_odd ctx hb.odd
  have hw0 : 0 < ctx.work.width := by omega
  refine ⟨hb.data, hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regSize_dataCarry, hb.data]
  · rw [regSize_wideOf ctx hw0, hb.data]
  · rw [regSize_accum, hb.data]
  · rw [regSize_lowWork, hv, hw]
  · rw [regSize_highWork ctx (by omega), hv]

end Widths

/-! ## The balanced split at 2048 -/

section Split
variable {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **Pool need of the balanced split** (`SplitFit`) at the four balanced sites of a 2048-bit
context: exactly `(43008, 43007)`. -/
theorem balancedSplitFit_iff_2347 (hb : Bench2048 ctx) (hw : ctx.work.width = 2347) :
    (SplitFit standardLowerer Balanced.defaultRule pl ctx.data.active ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl ctx.work.active (dataCarry ctx) ∧
      SplitFit standardLowerer Balanced.defaultRule pl (dataCarry ctx) ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl (coreLayout ctx).lowWork
        (coreLayout ctx).accum) ↔
      43008 ≤ regSize pl.X ∧ 43007 ≤ regSize pl.Z := by
  obtain ⟨e1, e2, e3, -, e5, e6, -⟩ := widths_2347 hb hw
  simp only [SplitFit, e1, e2, e3, e5, e6, Nat.reduceAdd,
    siteNeed_2049_2348_L, siteNeed_2348_2050_L, siteNeed_2050_2348_L]
  omega

/-- Under the core's own fit `CoreSitesFit standardPolicy2`, every balanced site takes ForShor's
split (`SplitFit`), so `balancedCircuit_eq_balanceU` / `balancedProduct_eq_balanceU` apply. -/
theorem balancedSplit_of_coreSitesFit_2347 (hb : Bench2048 ctx) (hw : ctx.work.width = 2347)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit standardLowerer ctx pl) :
    SplitFit standardLowerer Balanced.defaultRule pl ctx.data.active ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl ctx.work.active (dataCarry ctx) ∧
      SplitFit standardLowerer Balanced.defaultRule pl (dataCarry ctx) ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl (coreLayout ctx).lowWork
        (coreLayout ctx).accum :=
  (balancedSplitFit_iff_2347 hb hw).mpr ((coreSitesFit_standard_iff hb hpl).mp hfit)

end Split

/-! ## The peaks at 2048 -/

section Peaks
variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg)) (hb : Bench2048 (configContext cfg))
  (hw : (configContext cfg).work.width = 2347) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl)
  (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
  (r : PolicyPhases standardLowerer (configContext cfg) pl)
include iso hb hw hpl hfit

omit iso in
theorem balancedTerms_total_2347 :
    (balancedTerms standardPolicy2 Balanced.defaultRule (configContext cfg) pl).total
      (coreLayout (configContext cfg)).highWork = 558 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
  obtain ⟨q1, q2, q3, p3⟩ := standard_terms_2347
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have s1 := sitePeak_2049_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s2 := sitePeak_2348_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s5 := sitePeak_2050_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have ef : regSize (qubitReg (configContext cfg).flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, balancedTerms, policyTerms, e1, e2, e3, e4, e5, e6, e7, ef,
    Nat.reduceAdd, s1, s2, s5, q1, q2, q3, p3, ↓reduceIte]
  rfl

/-- **The balanced-aware core at 2048** (`standardPolicy2`, default rule, `w = 2347`):
`4399 + 558`, under exactly the premises of the unbalanced peak theorem. -/
theorem balancedCore_peak_standard_2347 :
    ((balancedProvider standardLowerer Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4399 + 558 := by
  rw [balancedCore_peak Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile pl hpl hfit r,
    hybridBase_card iso, hb.data, hw, ← balancedTerms_eq_balancedTermsOf,
    balancedTerms_total_2347 cfg hb hw pl hpl hfit]

/-- **Side by side at 2048**: the balanced-aware core `4399 + 558`, the unbalanced policy core
`4399 + 1154`, same pools, same premises. -/
theorem balanced_vs_policy_peak_2347 :
    ((balancedProvider standardLowerer Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4399 + 558 ∧
      (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor standardLowerer.policy.negation
        (hybridBase (configContext cfg)) = 4399 + 1154 :=
  ⟨balancedCore_peak_standard_2347 cfg profile iso hb hw pl hpl hfit r,
    hybridCoreWith_peak_standard_2347 cfg profile iso hb pl hpl hw hfit r⟩

omit iso in
/-- The stacked configuration's Step 2 retained terms at `t = 85` fit the core's pools. -/
theorem stacked_fit_2347 :
    ∀ p ∈ approxSplits 85 (dataCarry (configContext cfg)), PoolFit standardLowerer pl p.1 p.2 := by
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have ha := ((approxSitesFit_standard_iff hb hpl).1 hw).mpr ⟨by omega, by omega⟩
  exact fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp))

/-- **A stacked configuration at 2048**: balanced roots and Step 4 products, ApproxQFT's lowered
transform in the `work` family (any cutoffs `t1`, `t5`), the hybrid's approximate CT at `t = 85` in
the `data` family, the comparator exact: `4399 + 558`. -/
theorem stackedCore_peak_standard_2347 (t1 t5 : ℕ) :
    ((stackedProvider standardLowerer Balanced.defaultRule pl r t1 85 t5).core cfg
        profile).peakQubitsFor standardLowerer.policy.negation (hybridBase (configContext cfg)) =
      4399 + 558 := by
  rw [stackedCore_peak Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile pl
    hpl hfit (stacked_fit_2347 cfg hb hw pl hpl hfit) r, hybridBase_card iso, hb.data, hw,
    ← stackedTerms_eq_stackedTermsOf]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
  obtain ⟨q1, q2, q3, p3⟩ := standard_terms_2347
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have s1 := sitePeak_2049_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s2 := sitePeak_2348_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s5 := sitePeak_2050_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have ef : regSize (qubitReg (configContext cfg).flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, stackedTerms, balancedTerms, policyTerms, e1, e2, e3, e4,
    e5, e6, e7, ef, Nat.reduceAdd, s1, s2, s5, q1, q2, q3, p3, approxQftPeak_standard_85.2,
    ↓reduceIte]
  rfl

end Peaks

#print axioms reserveNeed_standard_2348
#print axioms peakReserve_standard_2348
#print axioms sitePeak_2049_2348
#print axioms sitePeak_2348_2050
#print axioms sitePeak_2050_2348
#print axioms siteNeed_2049_2348
#print axioms siteNeed_2348_2050
#print axioms siteNeed_2050_2348
#print axioms standard_terms_2347
#print axioms widths_2347
#print axioms balancedSplitFit_iff_2347
#print axioms balancedSplit_of_coreSitesFit_2347
#print axioms balancedTerms_total_2347
#print axioms balancedCore_peak_standard_2347
#print axioms balanced_vs_policy_peak_2347
#print axioms stacked_fit_2347
#print axioms stackedCore_peak_standard_2347

end Hybrid
