import HybridCensus
import BalancedReference2048

/-!
# Lemma 15 at 2048: the census tables and the qubit timeline (kernel-checked)

Convention: **odd `N`**, so the valuation is `v = 0`; data width
`d = 2048`, work width `w ∈ {2347, 2153}` (`Bench2048`). The board's representative modulus `2^2047` is
even (`v = 2047`): its rows are different (`hybridRows_even_ne`), and they are never used here.

## Census (per controlled multiplication)

`tabulate (hybridCallList lab 2048 w 0)` is decided by the kernel for the labels of the policy,
balanced, approximate-CT (`t = 85`), stacked and fully stacked providers (`*Census_2347`,
`*Census_2153`); `policyRows_2347` keeps the slot of every row. The skeleton outside the
sites is `{h := 2w, x := 5, phase := 4100, cnot := 2, toffoli := 2}` (`census_coreFor_2048`). For every
2048-bit context with odd `N` the site list of **any** provider has exactly these rows
(`siteList_rows_2048`), and for the policy / balanced providers every entry is ForShor's object
(`policyCensus_2048`, `balancedCensus_2048`): the table does not depend on the policy.

## Timeline

* `policyTimeline_2347`: the 26 per-site terms of the policy provider under `standardPolicy2`
  (scan widths), maximum `1154`; the peak `4399 + 1154 = 5553` (`policyPeak_timeline_2347`).
* balanced provider, scan widths (`standardPolicy2`, ForShor's default): maximum `558`, peak
  `4399 + 558 = 4957` (`balancedPeak_timeline_2347`); `w = 2153`: `358`, `4205 + 358`.
* balanced provider, **exact widths** (`standardPolicy2Exact`, the board's `--balanced` rule):
  maximum `390`, peak `4399 + 390 = 4789` (`balancedExactPeak_timeline`); `w = 2153`: `194`,
  `4205 + 194 = 4399`.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Labels of the 2048 configurations -/

abbrev approxLabels85 : Slot → Template :=
  labelsWithQFT policyLabels (.approxQft 85) (.approxQft 85) (.approxQft 85)

abbrev stackedLabels85 : Slot → Template :=
  labelsWithQFT balancedLabels (.leadingQft 85) (.approxQft 85) (.leadingQft 85)

abbrev cmpStackedLabels85 : Slot → Template :=
  labelsWithCmp stackedLabels85 (.approxQft 85) (.approxQft 85) (.approxQft 85) (.approxQft 85)

/-- forshor_aqft's `classic 60` on the `work` and `data` slots (balanced). -/
abbrev classicLabels60 : Slot → Template :=
  labelsWithQFT balancedLabels (.classicQft 60) (.classicQft 60) (.classicQft 60)

/-! ## The census tables (kernel) -/

/-- **Policy provider, `w = 2347`** (any policy): `cphase_product (2049, 2348)` ×1, `qft 2347` ×4,
`qft 2049` ×8, `phase_product (2348, 2050)` ×5, `qft 2050` ×4, `phase_product (2, 2050)` ×1,
`scaled_qft 2347` ×2, `cphase_product (2050, 2348)` ×1. -/
theorem policyCensus_2347 :
    tabulate (hybridCallList policyLabels 2048 2347 0) =
      [((.cphaseProduct, 2049, 2348), 1), ((.qft, 2347, 0), 4), ((.qft, 2049, 0), 8),
        ((.phaseProduct, 2348, 2050), 5), ((.qft, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2347, 0), 2), ((.cphaseProduct, 2050, 2348), 1)] := by decide

/-- The same rows with their slots (the comparator transforms share widths with `data` and
`work`). -/
theorem policyRows_2347 :
    tabulate (hybridRows policyLabels 2048 2347 0) =
      [((.load, .cphaseProduct, 2049, 2348), 1), ((.qft1, .qft, 2347, 0), 1),
        ((.qft2, .qft, 2049, 0), 2), ((.subtract, .phaseProduct, 2348, 2050), 1),
        ((.cmpWide, .qft, 2050, 0), 4), ((.cmpCarry, .qft, 2049, 0), 2),
        ((.site3, .phaseProduct, 2, 2050), 1), ((.cmpAccum, .qft, 2049, 0), 4),
        ((.site4Low, .phaseProduct, 2348, 2050), 4), ((.cmpLowM, .scaledQft, 2347, 0), 2),
        ((.cmpLow, .qft, 2347, 0), 2), ((.qft5, .qft, 2347, 0), 1),
        ((.unload, .cphaseProduct, 2050, 2348), 1)] := by decide

theorem policyRows_2153 :
    tabulate (hybridRows policyLabels 2048 2153 0) =
      [((.load, .cphaseProduct, 2049, 2154), 1), ((.qft1, .qft, 2153, 0), 1),
        ((.qft2, .qft, 2049, 0), 2), ((.subtract, .phaseProduct, 2154, 2050), 1),
        ((.cmpWide, .qft, 2050, 0), 4), ((.cmpCarry, .qft, 2049, 0), 2),
        ((.site3, .phaseProduct, 2, 2050), 1), ((.cmpAccum, .qft, 2049, 0), 4),
        ((.site4Low, .phaseProduct, 2154, 2050), 4), ((.cmpLowM, .scaledQft, 2153, 0), 2),
        ((.cmpLow, .qft, 2153, 0), 2), ((.qft5, .qft, 2153, 0), 1),
        ((.unload, .cphaseProduct, 2050, 2154), 1)] := by decide

theorem policyCensus_2153 :
    tabulate (hybridCallList policyLabels 2048 2153 0) =
      [((.cphaseProduct, 2049, 2154), 1), ((.qft, 2153, 0), 4), ((.qft, 2049, 0), 8),
        ((.phaseProduct, 2154, 2050), 5), ((.qft, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2153, 0), 2), ((.cphaseProduct, 2050, 2154), 1)] := by decide

/-- **Balanced provider**: roots and Step 4 products balanced, P3 and the transforms not. -/
theorem balancedCensus_2347 :
    tabulate (hybridCallList balancedLabels 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.qft, 2347, 0), 4), ((.qft, 2049, 0), 8),
        ((.balancedPhaseProduct, 2348, 2050), 5), ((.qft, 2050, 0), 4),
        ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2347, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2348), 1)] := by decide

theorem balancedCensus_2153 :
    tabulate (hybridCallList balancedLabels 2048 2153 0) =
      [((.balancedCPhaseProduct, 2049, 2154), 1), ((.qft, 2153, 0), 4), ((.qft, 2049, 0), 8),
        ((.balancedPhaseProduct, 2154, 2050), 5), ((.qft, 2050, 0), 4),
        ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2153, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2154), 1)] := by decide

/-- **Approximate CT at `t = 85`** on Steps 1, 2, 5 (the comparator exact). -/
theorem approxCensus_2347 :
    tabulate (hybridCallList approxLabels85 2048 2347 0) =
      [((.cphaseProduct, 2049, 2348), 1), ((.approxQft 85, 2347, 0), 2),
        ((.approxQft 85, 2049, 0), 2), ((.phaseProduct, 2348, 2050), 5), ((.qft, 2050, 0), 4),
        ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2347, 0), 2),
        ((.qft, 2347, 0), 2), ((.cphaseProduct, 2050, 2348), 1)] := by decide

theorem approxCensus_2153 :
    tabulate (hybridCallList approxLabels85 2048 2153 0) =
      [((.cphaseProduct, 2049, 2154), 1), ((.approxQft 85, 2153, 0), 2),
        ((.approxQft 85, 2049, 0), 2), ((.phaseProduct, 2154, 2050), 5), ((.qft, 2050, 0), 4),
        ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2153, 0), 2),
        ((.qft, 2153, 0), 2), ((.cphaseProduct, 2050, 2154), 1)] := by decide

/-- **Stacked** (balanced; ApproxQFT's leading-bit plan in `work` at 85; approximate CT in `data` at 85). -/
theorem stackedCensus_2347 :
    tabulate (hybridCallList stackedLabels85 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.leadingQft 85, 2347, 0), 2),
        ((.approxQft 85, 2049, 0), 2), ((.balancedPhaseProduct, 2348, 2050), 5),
        ((.qft, 2050, 0), 4), ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2347, 0), 2), ((.qft, 2347, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2348), 1)] := by decide

/-- **Fully stacked** (the four approximable comparator members at 85; `a = −M` exact). -/
theorem cmpStackedCensus_2347 :
    tabulate (hybridCallList cmpStackedLabels85 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.leadingQft 85, 2347, 0), 2),
        ((.approxQft 85, 2049, 0), 8), ((.balancedPhaseProduct, 2348, 2050), 5),
        ((.approxQft 85, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2347, 0), 2),
        ((.approxQft 85, 2347, 0), 2), ((.balancedCPhaseProduct, 2050, 2348), 1)] := by decide

theorem cmpStackedCensus_2153 :
    tabulate (hybridCallList cmpStackedLabels85 2048 2153 0) =
      [((.balancedCPhaseProduct, 2049, 2154), 1), ((.leadingQft 85, 2153, 0), 2),
        ((.approxQft 85, 2049, 0), 8), ((.balancedPhaseProduct, 2154, 2050), 5),
        ((.approxQft 85, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2153, 0), 2),
        ((.approxQft 85, 2153, 0), 2), ((.balancedCPhaseProduct, 2050, 2154), 1)] := by decide

/-- **Classic** (forshor_aqft's `classic 60` in the `work` and `data` slots; balanced): `classic_qft(60)`
at 2347 ×2 (Steps 1, 5) and at 2049 ×2 (Step 2), the comparator exact. -/
theorem classicCensus_2347 :
    tabulate (hybridCallList classicLabels60 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.classicQft 60, 2347, 0), 2),
        ((.classicQft 60, 2049, 0), 2), ((.balancedPhaseProduct, 2348, 2050), 5),
        ((.qft, 2050, 0), 4), ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2347, 0), 2), ((.qft, 2347, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2348), 1)] := by decide

theorem classicCensus_2153 :
    tabulate (hybridCallList classicLabels60 2048 2153 0) =
      [((.balancedCPhaseProduct, 2049, 2154), 1), ((.classicQft 60, 2153, 0), 2),
        ((.classicQft 60, 2049, 0), 2), ((.balancedPhaseProduct, 2154, 2050), 5),
        ((.qft, 2050, 0), 4), ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2153, 0), 2), ((.qft, 2153, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2154), 1)] := by decide

/-- **The even representative.** At the board's even representative `N = 2^2047` (`v = 2047`, `lowWork = 300`) the
rows are not the odd-`N` rows: 28 calls with two P4c `highWork × accum` products. -/
theorem hybridRows_even_ne :
    (hybridCallList policyLabels 2048 2347 2047).length = 28 ∧
      hybridCallList policyLabels 2048 2347 2047 ≠ hybridCallList policyLabels 2048 2347 0 ∧
      tabulate (hybridCallList policyLabels 2048 2347 2047) =
        [((.cphaseProduct, 2049, 2348), 1), ((.qft, 2347, 0), 2), ((.qft, 2049, 0), 8),
          ((.phaseProduct, 2348, 2050), 1), ((.qft, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1),
          ((.phaseProduct, 2048, 2050), 2), ((.phaseProduct, 301, 2050), 4),
          ((.scaledQft, 300, 0), 2), ((.qft, 300, 0), 2), ((.cphaseProduct, 2050, 2348), 1)] := by
  decide

/-! ## Contexts -/

section Ctx
variable {ctx : ArithmeticContext} (hb : Bench2048 ctx)
include hb

theorem valuation_2048 : valuation ctx = 0 := valuation_eq_zero_of_odd ctx hb.odd

/-- **The rows of any provider's site list at 2048, odd `N`.** -/
theorem siteList_rows_2048 (S : SiteProvider) (lab : Slot → Template) :
    (siteList S lab ctx).map SiteEntry.row = hybridRows lab 2048 ctx.work.width 0 := by
  rw [siteList_rows S lab ctx (by rw [valuation_2048 hb]; exact Nat.zero_le _), hb.data,
    valuation_2048 hb]

theorem siteList_keys_2048 (S : SiteProvider) (lab : Slot → Template) :
    (siteList S lab ctx).map SiteEntry.key = hybridCallList lab 2048 ctx.work.width 0 := by
  rw [siteList_keys S lab ctx (by rw [valuation_2048 hb]; exact Nat.zero_le _), hb.data,
    valuation_2048 hb]

/-- **The census of the core at 2048**: sites plus `{h := 2w, x := 5, phase := 4100, cnot := 2,
toffoli := 2}`. -/
theorem census_coreFor_2048 (S : SiteProvider) (lab : Slot → Template)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    census (S.coreFor ctx s) =
      ((siteList S lab ctx).map fun e => census e.gate).sum +
        { h := 2 * ctx.work.width, x := 5, phase := 4100, cnot := 2, toffoli := 2 } := by
  have hw : 0 < ctx.work.width := by rcases hb.work with h | h <;> omega
  rw [census_coreFor S lab ctx s hw, hb.data]

/-- **Policy provider at 2048** (any admissible-or-not policy `L`): every site is ForShor's object
and the census table is `policyCensus_2347` / `policyCensus_2153`. -/
theorem policyCensus_2048 {L : PhaseProductLowerer} {pl : PolicyPools} (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) :
    (∀ e ∈ siteList (policyProvider L pl r) policyLabels ctx,
        IsForShorAt L pl e.template e.xw e.zw e.gate) ∧
      (ctx.work.width = 2347 →
        tabulate ((siteList (policyProvider L pl r) policyLabels ctx).map SiteEntry.key) =
          tabulate (hybridCallList policyLabels 2048 2347 0)) ∧
      (ctx.work.width = 2153 →
        tabulate ((siteList (policyProvider L pl r) policyLabels ctx).map SiteEntry.key) =
          tabulate (hybridCallList policyLabels 2048 2153 0)) := by
  have hw : 0 < ctx.work.width := by rcases hb.work with h | h <;> omega
  have hv : valuation ctx ≤ ctx.work.width := by rw [valuation_2048 hb]; exact Nat.zero_le _
  refine ⟨siteList_forShor (policyProvider_slotsForShor hpl hfit r hw hv), fun h => ?_, fun h => ?_⟩
  · rw [siteList_keys_2048 hb, h]
  · rw [siteList_keys_2048 hb, h]

/-- **Balanced provider at 2048**: every site is ForShor's object (balanced roots / Step 4 products
are ForShor's `--balanced` lowering) and the table is `balancedCensus_2347` / `_2153`. -/
theorem balancedCensus_2048 {L : PhaseProductLowerer} {pl : PolicyPools} (R : Balanced.Rule)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) :
    (∀ e ∈ siteList (balancedProvider L R pl r) balancedLabels ctx,
        IsForShorAt L pl e.template e.xw e.zw e.gate) ∧
      (ctx.work.width = 2347 →
        tabulate ((siteList (balancedProvider L R pl r) balancedLabels ctx).map SiteEntry.key) =
          tabulate (hybridCallList balancedLabels 2048 2347 0)) ∧
      (ctx.work.width = 2153 →
        tabulate ((siteList (balancedProvider L R pl r) balancedLabels ctx).map SiteEntry.key) =
          tabulate (hybridCallList balancedLabels 2048 2153 0)) := by
  have hw : 0 < ctx.work.width := by rcases hb.work with h | h <;> omega
  have hv : valuation ctx ≤ ctx.work.width := by rw [valuation_2048 hb]; exact Nat.zero_le _
  refine ⟨siteList_forShor (balancedProvider_slotsForShor hpl hfit r hw hv R), fun h => ?_,
    fun h => ?_⟩
  · rw [siteList_keys_2048 hb, h]
  · rw [siteList_keys_2048 hb, h]

/-! ## The policy timeline at `w = 2347` -/

/-- **The 26 per-site terms** of the policy provider under `standardPolicy2` (scan widths): root R1 1154,
the `work` transforms 238, the `d+1` transforms 212, the `wide` transforms 205, roots R2 and R5 and P4a/P4b 1149,
P3 2. The same list for every provider's site list (the timeline reads the slots only). -/
theorem policyTimeline_2347 (hw : ctx.work.width = 2347) (S : SiteProvider) (lab : Slot → Template) :
    siteTimeline (policyTerms standardPolicy2 ctx) (siteList S lab ctx) =
      [(.load, 1154), (.qft1, 238), (.qft2, 212), (.subtract, 1149), (.qft2, 212),
        (.cmpWide, 205), (.cmpWide, 205), (.cmpWide, 205), (.cmpWide, 205), (.cmpCarry, 212),
        (.site3, 2), (.cmpCarry, 212), (.cmpAccum, 212), (.site4Low, 1149), (.cmpLowM, 238),
        (.cmpLow, 238), (.site4Low, 1149), (.cmpAccum, 212), (.cmpAccum, 212), (.site4Low, 1149),
        (.cmpLow, 238), (.cmpLowM, 238), (.site4Low, 1149), (.cmpAccum, 212), (.qft5, 238),
        (.unload, 1149)] := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
  obtain ⟨q1, q2, q3, p3⟩ := standard_terms_2347
  have hs := siteTerms_standard_2347
  rw [siteTerms] at hs
  simp only [List.cons.injEq] at hs
  obtain ⟨s1, -, -, s4, -, -, -, -, s9, -⟩ := hs
  have ef : regSize (qubitReg ctx.flag) = 1 := rfl
  simp only [siteTimeline, siteList, SiteProvider.calls, e7, ↓reduceIte, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, CoreTerms.get, policyTerms,
    e1, e2, e3, e4, e5, e6, ef, Nat.reduceAdd, s1, s4, s9, q1, q2, q3, p3]

theorem policyTimelineMax_2347 (hw : ctx.work.width = 2347) (S : SiteProvider)
    (lab : Slot → Template) :
    timelineMax (policyTerms standardPolicy2 ctx) (siteList S lab ctx) = 1154 := by
  rw [timelineMax, policyTimeline_2347 hb hw]
  rfl

end Ctx

/-! ## Peaks through the timeline -/

section Peaks
variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg)) (hb : Bench2048 (configContext cfg))
  (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
include iso hb hpl

/-- **Policy provider, `standardPolicy2`, `w = 2347`**: peak `= |hybridBase| + timelineMax =
4399 + 1154` (5,553). -/
theorem policyPeak_timeline_2347 (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    ((policyProvider standardLowerer pl r).core cfg profile).peakQubitsFor standardLowerer.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        timelineMax (policyTerms standardPolicy2 (configContext cfg))
          (siteList (policyProvider standardLowerer pl r) policyLabels (configContext cfg)) ∧
      (hybridBase (configContext cfg)).card = 4399 ∧
      timelineMax (policyTerms standardPolicy2 (configContext cfg))
          (siteList (policyProvider standardLowerer pl r) policyLabels (configContext cfg)) = 1154 := by
  refine ⟨SiteProvider.core_peak_timeline policyLabels cfg profile
    (policyProvider_walks (standardPolicy_admissible 2 (by decide))
      (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hpl hfit r
      (configContext_work_pos cfg profile)), ?_, policyTimelineMax_2347 hb hw _ _⟩
  rw [hybridBase_card iso, hb.data, hw]

/-- **Balanced provider, scan widths** (`standardPolicy2`, ForShor's default rule): timeline maximum
`558` (`w = 2347`), peak `4399 + 558` (4,957). -/
theorem balancedPeak_timeline_2347 (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    ((balancedProvider standardLowerer Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        timelineMax (balancedTerms standardPolicy2 Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowerer Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) ∧
      (hybridBase (configContext cfg)).card = 4399 ∧
      timelineMax (balancedTerms standardPolicy2 Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowerer Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) = 558 := by
  have hW := balancedProvider_walks Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
      (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hpl hfit r
      (configContext_work_pos cfg profile)
  rw [← balancedTerms_eq_balancedTermsOf] at hW
  refine ⟨SiteProvider.core_peak_timeline balancedLabels cfg profile hW, ?_, ?_⟩
  · rw [hybridBase_card iso, hb.data, hw]
  · rw [← CoreTerms.total_eq_timelineMax]
    exact balancedTerms_total_2347 cfg hb hw pl hpl hfit

/-- The same at `w = 2153`: timeline maximum `358`, peak `4205 + 358`. -/
theorem balancedPeak_timeline_2153 (hw : (configContext cfg).work.width = 2153)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    ((balancedProvider standardLowerer Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        timelineMax (balancedTerms standardPolicy2 Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowerer Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) ∧
      (hybridBase (configContext cfg)).card = 4205 ∧
      timelineMax (balancedTerms standardPolicy2 Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowerer Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) = 358 := by
  have hW := balancedProvider_walks Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
      (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hpl hfit r
      (configContext_work_pos cfg profile)
  rw [← balancedTerms_eq_balancedTermsOf] at hW
  refine ⟨SiteProvider.core_peak_timeline balancedLabels cfg profile hW, ?_, ?_⟩
  · rw [hybridBase_card iso, hb.data, hw]
  · rw [← CoreTerms.total_eq_timelineMax]
    exact balancedTerms_total_2153 hb hw hpl hfit

/-- **Balanced provider, exact widths** (`standardPolicy2Exact`, the board's `--balanced` width rule):
timeline maximum `390` / `194`, peak `4399 + 390` (4,789) at `w = 2347`, `4205 + 194` at
`w = 2153`. -/
theorem balancedExactPeak_timeline (hfit : CoreSitesFit standardLowererExact (configContext cfg) pl)
    (r : PolicyPhases standardLowererExact (configContext cfg) pl) :
    ((balancedProvider standardLowererExact Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowererExact.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        timelineMax (balancedTerms standardPolicy2Exact Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowererExact Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) ∧
      ((configContext cfg).work.width = 2347 →
        (hybridBase (configContext cfg)).card = 4399 ∧
        timelineMax (balancedTerms standardPolicy2Exact Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowererExact Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) = 390) ∧
      ((configContext cfg).work.width = 2153 →
        (hybridBase (configContext cfg)).card = 4205 ∧
        timelineMax (balancedTerms standardPolicy2Exact Balanced.defaultRule (configContext cfg) pl)
          (siteList (balancedProvider standardLowererExact Balanced.defaultRule pl r) balancedLabels
            (configContext cfg)) = 194) := by
  have ht := balancedTerms_total_exact hb hpl hfit
  have hW := balancedProvider_walks Balanced.defaultRule standardPolicy2Exact_admissible
      (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) hpl hfit r
      (configContext_work_pos cfg profile)
  rw [← balancedTerms_eq_balancedTermsOf] at hW
  refine ⟨SiteProvider.core_peak_timeline balancedLabels cfg profile hW, fun hw => ⟨?_, ?_⟩, fun hw => ⟨?_, ?_⟩⟩
  · rw [hybridBase_card iso, hb.data, hw]
  · rw [← CoreTerms.total_eq_timelineMax]
    exact ht.1 hw
  · rw [hybridBase_card iso, hb.data, hw]
  · rw [← CoreTerms.total_eq_timelineMax]
    exact ht.2 hw

end Peaks

#print axioms classicCensus_2347
#print axioms classicCensus_2153
#print axioms policyCensus_2347
#print axioms policyRows_2347
#print axioms policyRows_2153
#print axioms policyCensus_2153
#print axioms balancedCensus_2347
#print axioms balancedCensus_2153
#print axioms approxCensus_2347
#print axioms approxCensus_2153
#print axioms stackedCensus_2347
#print axioms cmpStackedCensus_2347
#print axioms cmpStackedCensus_2153
#print axioms hybridRows_even_ne
#print axioms siteList_rows_2048
#print axioms siteList_keys_2048
#print axioms census_coreFor_2048
#print axioms policyCensus_2048
#print axioms balancedCensus_2048
#print axioms policyTimeline_2347
#print axioms policyTimelineMax_2347
#print axioms policyPeak_timeline_2347
#print axioms balancedPeak_timeline_2347
#print axioms balancedPeak_timeline_2153
#print axioms balancedExactPeak_timeline

end Hybrid
