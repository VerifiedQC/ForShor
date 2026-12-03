import CoherentHybrid
import Provider2048
import Numerals2048Shared
import ProviderScratchFree
import ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Fits
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowerPeak

/-!
# ForShor's balanced reference peak at 2048, and the fair balanced side-by-sides

The board prices the measured route **balanced** (`--balanced` = exact widths plus ForShor's
`Balanced.balance P Balanced.defaultRule` pass on Steps 1, 2, 4 (`work × scratch`) and 5, lowered
by `Policy.lowerGate` / `Policy.lowerMBalanced`). This file proves ForShor's balanced reference
peak and sets it beside the balanced hybrid (`balancedProvider`).

## ForShor's balanced reference (equalities, ForShor's `peakQubitsFor P.negation`)

For every admissible policy `P`, every instance and every precision level, on ForShor's reference
layout `Reference.allocateReferenceLayout P inst ℓ` (whose reserves hold the default rule's
`Balanced.siteNeed` at every site, so the four sites split: `refCoreFits`, from ForShor's
`Balanced.reference_fits`):

* `refBalancedCore_peak`: the **core**, `Policy.lowerGate P (Balanced.balance P defaultRule
  (CmodMulInPlaceCore c N ctrl …))` with the measured control and any multiplier `c`, from
  ForShor's `MulSpace` base `orderFindingBaseSetSC` (control, data with carry bit, work, scratch,
  flag), returns to it and peaks at `|base| + Policy.orderFindingPeakUSC P defaultRule d w s`
  (ForShor's `core_fact` with budget `Rec.sitePeak`, `balance_walk`, `lower_walk`, then
  `orderFindingQubitsBalancedSC_eq_USC` on the fitting sites);
* `refBalancedMeasured_peak`: the **whole measured circuit** `orderFindingSemiclassicalLowBalanced`
  (ForShor's `semiclassical_peak_formula_balanced`), the same number for `m ≥ 1` rounds;
* `refBalancedCoherent_peak`: the **whole coherent circuit** `Balanced.balancedShorCircuit`
  (ForShor's `orderFindingPeakFormulaBalanced`), `xW + (d + 1) + w + s + 1 +
  Policy.orderFindingPeakU P defaultRule xW d w s`.

ForShor's own 2048 statements (`reference2048PeakBalanced`, 13,449, in
`QubitCount/Proofs/BalancedNumerals.lean`; `reference2048PeakBalanced_policyU` in
`PolicyNumerals/Basic.lean`) are in modules with no oleans in the package, so they are not quoted;
the general theorems above are re-derived from built ForShor lemmas and the numerals re-checked
(`13449` agrees: `balancedReference_standard_2048`).

## The 2048 numbers (kernel `decide +kernel`)

`refBalancedTerms` is ForShor's eight-term list `modMulPhasePeaksWith` with the balanced site
budget `sitePeakU` (`balancedRefTerms_2048`):

| policy, w | P1 | P2 | P3 | P4 | P5 | P6 | P7 (work × scratch) | P8 | max |
|---|---|---|---|---|---|---|---|---|---|
| standardLowerer, 2347 | 558 | 238 | 212 | 557 | 3 | 257 | 555 | 557 | **558** |
| standardLowerer, 2153 | 358 | 240 | 212 | 357 | 3 | 259 | 355 | 357 | **358** |
| P₀Lowerer, 2347 | 301 | 2 | 2 | 300 | 3 | 2 | 298 | 300 | **301** |
| P₀Lowerer, 2153 | 107 | 2 | 2 | 106 | 3 | 2 | 104 | 106 | **107** |

So (`balancedReference_standard_2048`, `balancedReference_P₀_2048`), for every 2048-bit `N`:

* standardPolicy2: core and measured `8796 + 558 = 9354` (w = 2347), `8408 + 358 = 8766`
  (w = 2153); coherent `13449 / 13448` (xW = 4096 / 4095, w = 2347), `12861 / 12860` (w = 2153);
* P₀: core and measured `8796 + 301 = 9097`, `8408 + 107 = 8515`; coherent `13192 / 13191`,
  `12610 / 12609`. Balancing *raises* P₀Lowerer's reference peak (unbalanced `8796 + 3`): its layout
  reserves the padding qubits, so ForShor's guard splits.

## The fair side-by-sides (same layout, same widths, same control, ForShor's count)

* core (`balanced_core_side_by_side_2048`): balanced hybrid `4399 + 558` / `4205 + 358` vs balanced
  ForShor `8796 + 558` / `8408 + 358`, `standardLowerer`, every odd 2048-bit `N`, both levels. The
  `w = 2153` hybrid value is new here (`balancedCore_peak_standard_2153`; the `(43008, 43007)` pools
  are exactly enough for the split at `w = 2153` too: `balancedSplitFit_iff_2153`).
* measured whole circuit (`balanced_measured_side_by_side_2048`): the same numbers as the core
  (one round's core is the whole circuit's peak); coherent whole circuit
  (`balanced_coherent_side_by_side_2048`): hybrid `9052 / 9051` (w = 2347), `8658 / 8657`
  (w = 2153) vs ForShor `13449 / 13448`, `12861 / 12860`. The hybrid circuits are
  `measuredCircuit` and `coherentCircuit` with `balancedProvider` substituted
  (`ScratchFreeConfig.balancedMeasured`, `balancedCoherent`), on the same frame.

## The exact-width copy: what `--balanced` prints and the board prices

`--balanced` is the exact width rule plus the split, and the board prices
`policy.with_widths("exact")`; for `standardLowerer` that is `standardLowererExact`
(`{ standardLowerer with widthRule := .exact }`, ForShor's `policyExact`). Its balanced terms are
`[390, 82, 66, 389, 3, 91, 387, 389]` (w = 2347) and `[194, 84, 66, 193, 3, 89, 191, 193]`
(w = 2153). ForShor's balanced reference (`balancedReference_exact_2048`): core and measured
`8796 + 390 = 9186`, `8408 + 194 = 8602`; coherent `13281 / 13280`, `12697 / 12696`. The hybrid at
exact widths needs pools `(14336, 14335)` (`coreSitesFit_exact_iff`), which ForShor's exact-width
layout holds (`referenceReserves_exact`); its balanced core is `4399 + 390` / `4205 + 194`
(`balancedCore_peak_exact`). Side by side (`balanced_exact_side_by_side_2048`, core and measured;
`balanced_exact_coherent_side_by_side_2048`, coherent: hybrid `8884 / 8883`, `8494 / 8493`).

## Scope

Peaks only (ForShor's live-qubit count, named qubits plus negation scratch as a number; rotation
ancillas not modelled, as in every ForShor peak theorem). The approximate-CT balanced hybrid, the
static layout of the balanced hybrid, and `P₀Lowerer` on the hybrid side are not covered here.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT
open Shor.QubitCount HybridLayout

/-! ## The balanced budget on fitting sites -/

/-- Where ForShor's four sites fit, the capacity-aware balanced core budget
`Rec.modMulPeakWith P (Rec.sitePeak P R)` is the width-only `Policy.orderFindingPeakUSC`. -/
theorem modMulPeak_sitePeak_eq_USC (P : ShorLoweringPolicy) (R : Balanced.Rule)
    {dW dC wW wC sW sC : ℕ}
    (h : ∀ s ∈ orderFindingSites dW dC wW wC sW sC, SiteFitsAt P R s) :
    Rec.modMulPeakWith P (Rec.sitePeak P R) dW dC wW wC sW sC =
      Policy.orderFindingPeakUSC P R dW wW sW := by
  have e := orderFindingQubitsBalancedSC_eq_USC P R dW dC wW wC sW sC h
  rw [Policy.orderFindingQubitsBalancedSC, Policy.orderFindingQubitsUSC,
    orderFindingPeakBalancedSC_eq] at e
  omega

/-! ## ForShor's balanced reference, any policy, any level -/

section Reference

variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (ℓ : ℕ)

/-- ForShor's reference layout for the policy `P` at level `ℓ`. -/
abbrev refLayout := Reference.allocateReferenceLayout P inst ℓ

/-- ForShor's controlled multiplier on its reference layout: multiplier `c`, the measured
control `refControl` (the first exponent qubit). -/
abbrev refCoreGate (c : ℕ) : Gate :=
  CmodMulInPlaceCore c inst.N (refControl P inst ℓ) (refLayout P inst ℓ).data
    (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag
    (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ) (Reference.reference_step4Workspace P inst ℓ)

/-- ForShor's `MulSpace` base on the reference layout: control, data with carry bit, work,
scratch, flag (`orderFindingBaseSetSC`). -/
abbrev refBaseSC : Finset ℕ :=
  orderFindingBaseSetSC (refControl P inst ℓ) (refLayout P inst ℓ).data (refLayout P inst ℓ).work
    (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag

/-- The reference multiplier has its lowering workspace for every multiplier (from ForShor's
`reference_gateWorkspaceOK`; the workspace does not read the multiplier). -/
theorem refCoreGate_workspaceOK (c : ℕ) : Policy.GateWorkspaceOK P (refCoreGate P inst ℓ c) := by
  have hws := Reference.reference_gateWorkspaceOK P inst ℓ
  have h3 := hws.2.2.1
  unfold modExpApproxValid at h3
  rw [refX_qubits_eq P inst ℓ] at h3
  exact h3.1

/-- **ForShor's balanced reference core**: `Balanced.balance P defaultRule` of the reference
multiplier, lowered by `Policy.lowerGate P`. -/
def refBalancedCore (c : ℕ) : LowGate :=
  Policy.lowerGate P (Balanced.balance P Balanced.defaultRule (refCoreGate P inst ℓ c))
    (Balanced.balance_ok P _ _ (refCoreGate_workspaceOK P inst ℓ c))

/-- The reference layout's four sites fit the default rule (ForShor's `Balanced.reference_fits`:
its reserves hold `Balanced.siteNeed` at every site). -/
theorem refCoreFits :
    Balanced.CoreFits P Balanced.defaultRule (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
      (Reference.reference_step4Workspace P inst ℓ) := by
  have hx : (refLayout P inst ℓ).x.width ≠ 0 :=
    (x_active_pos (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ) (one_lt_inst inst)).ne'
  exact coreFits_of_fits P _ inst.a inst.N _ _ _ _ _ _ _ (Balanced.reference_fits P inst ℓ) hx

theorem refSites :
    ∀ s ∈ orderFindingSites (refLayout P inst ℓ).data.width (refLayout P inst ℓ).data.capacity
      (refLayout P inst ℓ).work.width (refLayout P inst ℓ).work.capacity
      (refLayout P inst ℓ).scratch.width (refLayout P inst ℓ).scratch.capacity,
      SiteFitsAt P Balanced.defaultRule s :=
  coreFits_sites P _ _ _ (refCoreFits P inst ℓ)

theorem refLayout_data_width : (refLayout P inst ℓ).data.width = dataWidth inst.N :=
  data_width inst.N (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)

theorem refLayout_work_width : (refLayout P inst ℓ).work.width = workWidth inst.N ℓ :=
  work_width inst.N ℓ (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)

theorem refLayout_scratch_width : (refLayout P inst ℓ).scratch.width = scratchWidth inst.N ℓ :=
  scratch_width inst.N ℓ (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)

theorem refLayout_x_width : (refLayout P inst ℓ).x.width = xWidth inst.N :=
  x_width inst.N (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)

/-- **ForShor's balanced reference core peak** (equality): from `orderFindingBaseSetSC` it returns
to the base and peaks at `(1 + (d + 1) + w + s + 1) + Policy.orderFindingPeakUSC P defaultRule d w s`. -/
theorem refBalancedCore_peak (hP : P.Admissible) (c : ℕ) :
    after (refBalancedCore P inst ℓ c) true (refBaseSC P inst ℓ) = refBaseSC P inst ℓ ∧
      (refBalancedCore P inst ℓ c).peakQubitsFor P.negation (refBaseSC P inst ℓ) =
        (1 + (dataWidth inst.N + 1) + workWidth inst.N ℓ + scratchWidth inst.N ℓ + 1) +
          Policy.orderFindingPeakUSC P Balanced.defaultRule (dataWidth inst.N) (workWidth inst.N ℓ)
            (scratchWidth inst.N ℓ) := by
  have hlay := refMeasured_layout P inst ℓ
  have hms := mulSpace_baseSC (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
    (Reference.reference_step4Workspace P inst ℓ) hlay
  have hws := refCoreGate_workspaceOK P inst ℓ c
  obtain ⟨g, a, p⟩ := core_fact (P := P) (pc := Rec.sitePeak P Balanced.defaultRule) c inst.N
    (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
    (Reference.reference_step4Workspace P inst ℓ) hms
  obtain ⟨gb, ab, pb⟩ := balance_walk (P := P) Balanced.defaultRule _ hws true _ g
  obtain ⟨la, lp⟩ := lower_walk P hP _ (Balanced.balance_ok P _ _ hws) true _ gb
  refine ⟨la.trans (ab.trans a), ?_⟩
  have h := lp.trans (pb.trans p)
  change peak (scratchFor P.negation) (refBalancedCore P inst ℓ c) true (refBaseSC P inst ℓ) =
    (refBaseSC P inst ℓ).card + Rec.modMulPeakWith P (Rec.sitePeak P Balanced.defaultRule)
      (refLayout P inst ℓ).data.width (refLayout P inst ℓ).data.capacity
      (refLayout P inst ℓ).work.width (refLayout P inst ℓ).work.capacity
      (refLayout P inst ℓ).scratch.width (refLayout P inst ℓ).scratch.capacity at h
  show peak (scratchFor P.negation) (refBalancedCore P inst ℓ c) true (refBaseSC P inst ℓ) = _
  have hc : (refBaseSC P inst ℓ).card = 1 + ((refLayout P inst ℓ).data.width + 1) +
      (refLayout P inst ℓ).work.width + (refLayout P inst ℓ).scratch.width + 1 :=
    orderFindingBaseSetSC_card (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
      (Reference.reference_step4Workspace P inst ℓ) hlay
  rw [h, modMulPeak_sitePeak_eq_USC P _ (refSites P inst ℓ), hc,
    refLayout_data_width, refLayout_work_width, refLayout_scratch_width]

/-- **ForShor's balanced measured reference** (the circuit `--balanced` prices,
`Policy.lowerMBalanced`), `m ≥ 1` rounds on the measured control: it returns to
`orderFindingBaseSetSC` and peaks at the core's number. -/
theorem refBalancedMeasured_peak (hP : P.Admissible) {m : ℕ} (hm : 1 ≤ m) :
    MLowGate.after (orderFindingSemiclassicalLowBalanced P Balanced.defaultRule inst.a inst.N
        (refControl P inst ℓ) m (refLayout P inst ℓ).data (refLayout P inst ℓ).work
        (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m))
        (refBaseSC P inst ℓ) = refBaseSC P inst ℓ ∧
    (orderFindingSemiclassicalLowBalanced P Balanced.defaultRule inst.a inst.N
        (refControl P inst ℓ) m (refLayout P inst ℓ).data (refLayout P inst ℓ).work
        (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ)
        (refMeasured_workspaceOK P inst ℓ m)).peakQubitsFor P.negation (refBaseSC P inst ℓ) =
      (1 + (dataWidth inst.N + 1) + workWidth inst.N ℓ + scratchWidth inst.N ℓ + 1) +
        Policy.orderFindingPeakUSC P Balanced.defaultRule (dataWidth inst.N) (workWidth inst.N ℓ)
          (scratchWidth inst.N ℓ) := by
  have hlay := refMeasured_layout P inst ℓ
  refine ⟨(circuit_fact (lowersAs_balanced hP Balanced.defaultRule) inst.a inst.N _ m _ _ _ _
    (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
    (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m) hlay).1, ?_⟩
  have h : (orderFindingSemiclassicalLowBalanced P Balanced.defaultRule inst.a inst.N
        (refControl P inst ℓ) m (refLayout P inst ℓ).data (refLayout P inst ℓ).work
        (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ)
        (refMeasured_workspaceOK P inst ℓ m)).peakQubitsFor P.negation (refBaseSC P inst ℓ) =
      Policy.orderFindingQubitsBalancedSC P Balanced.defaultRule (refLayout P inst ℓ).data.width
        (refLayout P inst ℓ).data.capacity (refLayout P inst ℓ).work.width
        (refLayout P inst ℓ).work.capacity (refLayout P inst ℓ).scratch.width
        (refLayout P inst ℓ).scratch.capacity :=
    semiclassical_peak_formula_balanced P Balanced.defaultRule hP inst.a inst.N _ m _ _ _ _
      (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
      (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m) hlay hm
  rw [orderFindingQubitsBalancedSC_eq_USC P _ _ _ _ _ _ _ (refSites P inst ℓ),
    Policy.orderFindingQubitsUSC, refLayout_data_width, refLayout_work_width,
    refLayout_scratch_width] at h
  exact h

/-- **ForShor's balanced coherent reference** (`Balanced.balancedShorCircuit`): from
`orderFindingBaseSet` it peaks at `xW + (d + 1) + w + s + 1 + Policy.orderFindingPeakU P
defaultRule xW d w s`. -/
theorem refBalancedCoherent_peak (hP : P.Admissible) :
    (Balanced.balancedShorCircuit P Balanced.defaultRule inst ℓ).peakQubitsFor P.negation
        (orderFindingBaseSet (refLayout P inst ℓ).x (refLayout P inst ℓ).data
          (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag) =
      xWidth inst.N + (dataWidth inst.N + 1) + workWidth inst.N ℓ + scratchWidth inst.N ℓ + 1 +
        Policy.orderFindingPeakU P Balanced.defaultRule (xWidth inst.N) (dataWidth inst.N)
          (workWidth inst.N ℓ) (scratchWidth inst.N ℓ) := by
  have hlay : OrderFindingSpaceLayout (refLayout P inst ℓ).x (refLayout P inst ℓ).data
      (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag :=
    ⟨Reference.reference_exponent_data_disjoint P inst ℓ,
      Reference.reference_exponent_work_disjoint P inst ℓ,
      Reference.reference_exponent_scratch_disjoint P inst ℓ,
      Reference.reference_flag_outside_exponent P inst ℓ⟩
  have h : (Balanced.balancedShorCircuit P Balanced.defaultRule inst ℓ).peakQubitsFor P.negation
        (orderFindingBaseSet (refLayout P inst ℓ).x (refLayout P inst ℓ).data
          (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag) =
      Policy.orderFindingQubitsBalanced P Balanced.defaultRule (refLayout P inst ℓ).x.width
        (refLayout P inst ℓ).data.width (refLayout P inst ℓ).data.capacity
        (refLayout P inst ℓ).work.width (refLayout P inst ℓ).work.capacity
        (refLayout P inst ℓ).scratch.width (refLayout P inst ℓ).scratch.capacity :=
    orderFindingPeakFormulaBalanced P Balanced.defaultRule hP inst.a inst.N _ _ _ _ _
      (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
      (Reference.reference_step4Workspace P inst ℓ) (Reference.reference_gateWorkspaceOK P inst ℓ)
      hlay
  rw [orderFindingQubitsBalanced_eq_U P _ _ _ _ _ _ _ _ (refSites P inst ℓ),
    Policy.orderFindingQubitsU, refLayout_x_width, refLayout_data_width, refLayout_work_width,
    refLayout_scratch_width] at h
  exact h

end Reference

/-! ## The 2048-bit numerals -/

/-- ForShor's eight phase terms of one multiplication with the balanced site budget
(`sitePeakU`, the default rule), at data width `d`, work `w`, scratch `s`. -/
def refBalancedTerms (P : ShorLoweringPolicy) (d w s : ℕ) : List ℕ :=
  modMulPhasePeaksWith P.negation
    (fun wx _ wz _ => sitePeakU (peakReserveD P.negation P.widthRule (Policy.compile P))
      Balanced.defaultRule wx wz)
    (qftPeakD P.negation P.widthRule (Policy.compile P)) d 0 w 0 s 0

theorem orderFindingPeakUSC_eq_terms (P : ShorLoweringPolicy) (d w s : ℕ) :
    Policy.orderFindingPeakUSC P Balanced.defaultRule d w s = (refBalancedTerms P d w s).foldr max 0 :=
  rfl

theorem balancedRefTerms_2048 :
    refBalancedTerms standardPolicy2 2048 2347 4398 = [558, 238, 212, 557, 3, 257, 555, 557] ∧
      refBalancedTerms standardPolicy2 2048 2153 4204 = [358, 240, 212, 357, 3, 259, 355, 357] ∧
      refBalancedTerms P₀ 2048 2347 4398 = [301, 2, 2, 300, 3, 2, 298, 300] ∧
      refBalancedTerms P₀ 2048 2153 4204 = [107, 2, 2, 106, 3, 2, 104, 106] := by
  decide +kernel

theorem orderFindingPeakUSC_2048 :
    Policy.orderFindingPeakUSC standardPolicy2 Balanced.defaultRule 2048 2347 4398 = 558 ∧
      Policy.orderFindingPeakUSC standardPolicy2 Balanced.defaultRule 2048 2153 4204 = 358 ∧
      Policy.orderFindingPeakUSC P₀ Balanced.defaultRule 2048 2347 4398 = 301 ∧
      Policy.orderFindingPeakUSC P₀ Balanced.defaultRule 2048 2153 4204 = 107 := by
  simp only [orderFindingPeakUSC_eq_terms, balancedRefTerms_2048]
  decide

theorem orderFindingPeakU_standard_2048 :
    Policy.orderFindingPeakU standardPolicy2 Balanced.defaultRule 4096 2048 2347 4398 = 558 ∧
      Policy.orderFindingPeakU standardPolicy2 Balanced.defaultRule 4095 2048 2347 4398 = 558 ∧
      Policy.orderFindingPeakU standardPolicy2 Balanced.defaultRule 4096 2048 2153 4204 = 358 ∧
      Policy.orderFindingPeakU standardPolicy2 Balanced.defaultRule 4095 2048 2153 4204 = 358 := by
  decide +kernel

theorem orderFindingPeakU_P₀_2048 :
    Policy.orderFindingPeakU P₀ Balanced.defaultRule 4096 2048 2347 4398 = 301 ∧
      Policy.orderFindingPeakU P₀ Balanced.defaultRule 4095 2048 2347 4398 = 301 ∧
      Policy.orderFindingPeakU P₀ Balanced.defaultRule 4096 2048 2153 4204 = 107 ∧
      Policy.orderFindingPeakU P₀ Balanced.defaultRule 4095 2048 2153 4204 = 107 := by
  decide +kernel

/-! ## ForShor's balanced reference at 2048 -/

section Reference2048

variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance)

/-- **ForShor's balanced reference at 2048, any admissible policy, both levels, every 2048-bit
`N`**: core and measured `(1 + 2049 + w + s + 1) + orderFindingPeakUSC`, coherent
`xW + 2049 + w + s + 1 + orderFindingPeakU`, with `s = 2 + (2049 + w)`. -/
theorem balancedReference_2048 (hP : P.Admissible) (hN : Is2048Bit inst.N) (ℓ c : ℕ) :
    (refBalancedCore P inst ℓ c).peakQubitsFor P.negation (refBaseSC P inst ℓ) =
        (1 + 2049 + workWidth inst.N ℓ + (2 + (2049 + workWidth inst.N ℓ)) + 1) +
          Policy.orderFindingPeakUSC P Balanced.defaultRule 2048 (workWidth inst.N ℓ)
            (2 + (2049 + workWidth inst.N ℓ)) ∧
    (orderFindingSemiclassicalLowBalanced P Balanced.defaultRule inst.a inst.N
        (refControl P inst ℓ) (Nat.log2 (2 * inst.N ^ 2)) (refLayout P inst ℓ).data
        (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ)
        (refMeasured_workspaceOK P inst ℓ _)).peakQubitsFor P.negation (refBaseSC P inst ℓ) =
      (1 + 2049 + workWidth inst.N ℓ + (2 + (2049 + workWidth inst.N ℓ)) + 1) +
          Policy.orderFindingPeakUSC P Balanced.defaultRule 2048 (workWidth inst.N ℓ)
            (2 + (2049 + workWidth inst.N ℓ)) ∧
    (Balanced.balancedShorCircuit P Balanced.defaultRule inst ℓ).peakQubitsFor P.negation
        (orderFindingBaseSet (refLayout P inst ℓ).x (refLayout P inst ℓ).data
          (refLayout P inst ℓ).work (refLayout P inst ℓ).scratch (refLayout P inst ℓ).flag) =
      xWidth inst.N + 2049 + workWidth inst.N ℓ + (2 + (2049 + workWidth inst.N ℓ)) + 1 +
        Policy.orderFindingPeakU P Balanced.defaultRule (xWidth inst.N) 2048 (workWidth inst.N ℓ)
          (2 + (2049 + workWidth inst.N ℓ)) := by
  have hm : 1 ≤ Nat.log2 (2 * inst.N ^ 2) := Nat.one_le_iff_ne_zero.mpr (rounds_ne_zero_2048 hN)
  have h1 := (refBalancedCore_peak P inst ℓ hP c).2
  have h2 := (refBalancedMeasured_peak P inst ℓ hP hm).2
  have h3 := refBalancedCoherent_peak P inst ℓ hP
  rw [scratchWidth_2048 hN, dataWidth_2048 hN] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **`standardPolicy2`**: core and measured `8796 + 558` (w = 2347), `8408 + 358` (w = 2153);
coherent `13449 / 13448` (xW = 4096 / 4095) and `12861 / 12860`. -/
theorem balancedReference_standard_2048 (hN : Is2048Bit inst.N) (c : ℕ) :
    (refBalancedCore standardPolicy2 inst Reference.m2048 c).peakQubitsFor standardLowerer.policy.negation
        (refBaseSC standardPolicy2 inst Reference.m2048) = 8796 + 558 ∧
    (orderFindingSemiclassicalLowBalanced standardPolicy2 Balanced.defaultRule inst.a inst.N
        (refControl standardPolicy2 inst Reference.m2048) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout standardPolicy2 inst Reference.m2048).data
        (refLayout standardPolicy2 inst Reference.m2048).work
        (refLayout standardPolicy2 inst Reference.m2048).scratch
        (refLayout standardPolicy2 inst Reference.m2048).flag
        (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst Reference.m2048)
        (Reference.reference_step4Workspace standardPolicy2 inst Reference.m2048)
        (refMeasured_workspaceOK standardPolicy2 inst Reference.m2048 _)).peakQubitsFor
        standardLowerer.policy.negation (refBaseSC standardPolicy2 inst Reference.m2048) = 8796 + 558 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit standardPolicy2 Balanced.defaultRule inst
          Reference.m2048).peakQubitsFor standardLowerer.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2 inst Reference.m2048).x
          (refLayout standardPolicy2 inst Reference.m2048).data
          (refLayout standardPolicy2 inst Reference.m2048).work
          (refLayout standardPolicy2 inst Reference.m2048).scratch
          (refLayout standardPolicy2 inst Reference.m2048).flag) = 13449) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit standardPolicy2 Balanced.defaultRule inst
          Reference.m2048).peakQubitsFor standardLowerer.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2 inst Reference.m2048).x
          (refLayout standardPolicy2 inst Reference.m2048).data
          (refLayout standardPolicy2 inst Reference.m2048).work
          (refLayout standardPolicy2 inst Reference.m2048).scratch
          (refLayout standardPolicy2 inst Reference.m2048).flag) = 13448) ∧
    (refBalancedCore standardPolicy2 inst m53 c).peakQubitsFor standardLowerer.policy.negation
        (refBaseSC standardPolicy2 inst m53) = 8408 + 358 ∧
    (orderFindingSemiclassicalLowBalanced standardPolicy2 Balanced.defaultRule inst.a inst.N
        (refControl standardPolicy2 inst m53) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout standardPolicy2 inst m53).data (refLayout standardPolicy2 inst m53).work
        (refLayout standardPolicy2 inst m53).scratch (refLayout standardPolicy2 inst m53).flag
        (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst m53)
        (Reference.reference_step4Workspace standardPolicy2 inst m53)
        (refMeasured_workspaceOK standardPolicy2 inst m53 _)).peakQubitsFor
        standardLowerer.policy.negation (refBaseSC standardPolicy2 inst m53) = 8408 + 358 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit standardPolicy2 Balanced.defaultRule inst m53).peakQubitsFor
        standardLowerer.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2 inst m53).x
          (refLayout standardPolicy2 inst m53).data (refLayout standardPolicy2 inst m53).work
          (refLayout standardPolicy2 inst m53).scratch
          (refLayout standardPolicy2 inst m53).flag) = 12861) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit standardPolicy2 Balanced.defaultRule inst m53).peakQubitsFor
        standardLowerer.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2 inst m53).x
          (refLayout standardPolicy2 inst m53).data (refLayout standardPolicy2 inst m53).work
          (refLayout standardPolicy2 inst m53).scratch
          (refLayout standardPolicy2 inst m53).flag) = 12860) := by
  have hP := standardPolicy_admissible 2 (by decide)
  obtain ⟨a1, a2, a3⟩ := balancedReference_2048 standardPolicy2 inst hP hN Reference.m2048 c
  obtain ⟨b1, b2, b3⟩ := balancedReference_2048 standardPolicy2 inst hP hN m53 c
  obtain ⟨u1, u2, -, -⟩ := orderFindingPeakUSC_2048
  obtain ⟨v1, v2, v3, v4⟩ := orderFindingPeakU_standard_2048
  rw [workWidth_m2048 hN] at a1 a2 a3
  rw [workWidth_m53 hN] at b1 b2 b3
  rw [u1] at a1 a2
  rw [u2] at b1 b2
  refine ⟨a1, a2, fun hx => ?_, fun hx => ?_, b1, b2, fun hx => ?_, fun hx => ?_⟩
  · rw [hx, v1] at a3; exact a3
  · rw [hx, v2] at a3; exact a3
  · rw [hx, v3] at b3; exact b3
  · rw [hx, v4] at b3; exact b3

/-- **`P₀`** (the empty-band witness): core and measured `8796 + 301` / `8408 + 107`; coherent
`13192 / 13191` and `12610 / 12609`. -/
theorem balancedReference_P₀_2048 (hN : Is2048Bit inst.N) (c : ℕ) :
    (refBalancedCore P₀ inst Reference.m2048 c).peakQubitsFor P₀Lowerer.policy.negation
        (refBaseSC P₀ inst Reference.m2048) = 8796 + 301 ∧
    (orderFindingSemiclassicalLowBalanced P₀ Balanced.defaultRule inst.a inst.N
        (refControl P₀ inst Reference.m2048) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout P₀ inst Reference.m2048).data (refLayout P₀ inst Reference.m2048).work
        (refLayout P₀ inst Reference.m2048).scratch (refLayout P₀ inst Reference.m2048).flag
        (Reference.reference_modMulCircuitWorkspaceOK P₀ inst Reference.m2048)
        (Reference.reference_step4Workspace P₀ inst Reference.m2048)
        (refMeasured_workspaceOK P₀ inst Reference.m2048 _)).peakQubitsFor
        P₀Lowerer.policy.negation (refBaseSC P₀ inst Reference.m2048) = 8796 + 301 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit P₀ Balanced.defaultRule inst Reference.m2048).peakQubitsFor
        P₀Lowerer.policy.negation
        (orderFindingBaseSet (refLayout P₀ inst Reference.m2048).x
          (refLayout P₀ inst Reference.m2048).data (refLayout P₀ inst Reference.m2048).work
          (refLayout P₀ inst Reference.m2048).scratch
          (refLayout P₀ inst Reference.m2048).flag) = 13192) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit P₀ Balanced.defaultRule inst Reference.m2048).peakQubitsFor
        P₀Lowerer.policy.negation
        (orderFindingBaseSet (refLayout P₀ inst Reference.m2048).x
          (refLayout P₀ inst Reference.m2048).data (refLayout P₀ inst Reference.m2048).work
          (refLayout P₀ inst Reference.m2048).scratch
          (refLayout P₀ inst Reference.m2048).flag) = 13191) ∧
    (refBalancedCore P₀ inst m53 c).peakQubitsFor P₀Lowerer.policy.negation (refBaseSC P₀ inst m53) =
        8408 + 107 ∧
    (orderFindingSemiclassicalLowBalanced P₀ Balanced.defaultRule inst.a inst.N
        (refControl P₀ inst m53) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout P₀ inst m53).data (refLayout P₀ inst m53).work
        (refLayout P₀ inst m53).scratch (refLayout P₀ inst m53).flag
        (Reference.reference_modMulCircuitWorkspaceOK P₀ inst m53)
        (Reference.reference_step4Workspace P₀ inst m53)
        (refMeasured_workspaceOK P₀ inst m53 _)).peakQubitsFor
        P₀Lowerer.policy.negation (refBaseSC P₀ inst m53) = 8408 + 107 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit P₀ Balanced.defaultRule inst m53).peakQubitsFor P₀Lowerer.policy.negation
        (orderFindingBaseSet (refLayout P₀ inst m53).x (refLayout P₀ inst m53).data
          (refLayout P₀ inst m53).work (refLayout P₀ inst m53).scratch
          (refLayout P₀ inst m53).flag) = 12610) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit P₀ Balanced.defaultRule inst m53).peakQubitsFor P₀Lowerer.policy.negation
        (orderFindingBaseSet (refLayout P₀ inst m53).x (refLayout P₀ inst m53).data
          (refLayout P₀ inst m53).work (refLayout P₀ inst m53).scratch
          (refLayout P₀ inst m53).flag) = 12609) := by
  obtain ⟨a1, a2, a3⟩ := balancedReference_2048 P₀ inst P₀_admissible hN Reference.m2048 c
  obtain ⟨b1, b2, b3⟩ := balancedReference_2048 P₀ inst P₀_admissible hN m53 c
  obtain ⟨-, -, u1, u2⟩ := orderFindingPeakUSC_2048
  obtain ⟨v1, v2, v3, v4⟩ := orderFindingPeakU_P₀_2048
  rw [workWidth_m2048 hN] at a1 a2 a3
  rw [workWidth_m53 hN] at b1 b2 b3
  rw [u1] at a1 a2
  rw [u2] at b1 b2
  refine ⟨a1, a2, fun hx => ?_, fun hx => ?_, b1, b2, fun hx => ?_, fun hx => ?_⟩
  · rw [hx, v1] at a3; exact a3
  · rw [hx, v2] at a3; exact a3
  · rw [hx, v3] at b3; exact b3
  · rw [hx, v4] at b3; exact b3

end Reference2048

/-! ## The balanced hybrid core at `w = 2153` (`Provider2048.lean` proves `w = 2347`) -/

theorem siteNeed_2049_2154 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2049 2154 = (43007, 42902) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_2154_2049,
    Balanced.planNeedOf, reserveNeed_standard_2154]

theorem siteNeed_2154_2050 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2154 2050 = (42902, 43006) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_2154_2050,
    Balanced.planNeedOf, reserveNeed_standard_2154]

theorem siteNeed_2050_2154 :
    Balanced.siteNeed standardPolicy2 Balanced.defaultRule 2050 2154 = (43006, 42902) := by
  simp [Balanced.siteNeed, Balanced.siteNeedOf, Balanced.defaultRule, defaultPlan_2154_2050,
    Balanced.planNeedOf, reserveNeed_standard_2154]

theorem siteNeed_2049_2154_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2049 2154 =
      (43007, 42902) := siteNeed_2049_2154

theorem siteNeed_2154_2050_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2154 2050 =
      (42902, 43006) := siteNeed_2154_2050

theorem siteNeed_2050_2154_L :
    PhaseProductLowerer.Balanced.siteNeed standardLowerer Balanced.defaultRule 2050 2154 =
      (43006, 42902) := siteNeed_2050_2154

/-- ForShor's live terms the core needs at `w = 2153` (from `siteTerms`). -/
theorem standard_terms_2153 :
    Rec.qftPeak standardPolicy2 2153 = 240 ∧ Rec.qftPeak standardPolicy2 2049 = 212 ∧
      Rec.qftPeak standardPolicy2 2050 = 205 ∧ Rec.peakReserve standardPolicy2 2 2050 = 0 := by
  have a := congrArg (fun l => l[1]?) siteTerms_standard_2153
  have b := congrArg (fun l => l[2]?) siteTerms_standard_2153
  have c := congrArg (fun l => l[4]?) siteTerms_standard_2153
  have d := congrArg (fun l => l[5]?) siteTerms_standard_2153
  simp only [siteTerms] at a b c d
  simp_all

section Widths2153
variable {ctx : ArithmeticContext} (hb : Bench2048 ctx) (hw : ctx.work.width = 2153)
include hb hw

/-- **Pool need of the balanced split at `w = 2153`**: exactly `(43008, 43007)` again, the
`CoreSitesFit standardLowerer` bound (`balancedSplit_of_coreSitesFit_2153`). -/
theorem balancedSplitFit_iff_2153 {pl : PolicyPools} :
    (SplitFit standardLowerer Balanced.defaultRule pl ctx.data.active ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl ctx.work.active (dataCarry ctx) ∧
      SplitFit standardLowerer Balanced.defaultRule pl (dataCarry ctx) ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl (coreLayout ctx).lowWork
        (coreLayout ctx).accum) ↔
      43008 ≤ regSize pl.X ∧ 43007 ≤ regSize pl.Z := by
  obtain ⟨e1, e2, e3, -, e5, e6, -⟩ := widths_2153 hb hw
  simp only [SplitFit, e1, e2, e3, e5, e6, Nat.reduceAdd,
    siteNeed_2049_2154_L, siteNeed_2154_2050_L, siteNeed_2050_2154_L]
  omega

theorem balancedSplit_of_coreSitesFit_2153 {pl : PolicyPools} (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowerer ctx pl) :
    SplitFit standardLowerer Balanced.defaultRule pl ctx.data.active ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl ctx.work.active (dataCarry ctx) ∧
      SplitFit standardLowerer Balanced.defaultRule pl (dataCarry ctx) ctx.work.active ∧
      SplitFit standardLowerer Balanced.defaultRule pl (coreLayout ctx).lowWork
        (coreLayout ctx).accum :=
  (balancedSplitFit_iff_2153 hb hw).mpr ((coreSitesFit_standard_iff hb hpl).mp hfit)

theorem balancedTerms_total_2153 {pl : PolicyPools} (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowerer ctx pl) :
    (balancedTerms standardPolicy2 Balanced.defaultRule ctx pl).total (coreLayout ctx).highWork =
      358 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2153 hb hw
  obtain ⟨q1, q2, q3, p3⟩ := standard_terms_2153
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have s1 := sitePeak_2049_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s2 := sitePeak_2154_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s5 := sitePeak_2050_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have ef : regSize (qubitReg ctx.flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, balancedTerms, policyTerms, e1, e2, e3, e4, e5, e6, e7, ef,
    Nat.reduceAdd, s1, s2, s5, q1, q2, q3, p3, ↓reduceIte]
  rfl

end Widths2153

/-- The balanced provider's term on a 2048-bit context with the `standardPolicy2` fit:
`558` at `w = 2347`, `358` at `w = 2153`. -/
theorem balancedTerms_total_2048 {ctx : ArithmeticContext} (hb : Bench2048 ctx) {pl : PolicyPools}
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit standardLowerer ctx pl) :
    (ctx.work.width = 2347 →
      (balancedTerms standardPolicy2 Balanced.defaultRule ctx pl).total (coreLayout ctx).highWork =
        558) ∧
    (ctx.work.width = 2153 →
      (balancedTerms standardPolicy2 Balanced.defaultRule ctx pl).total (coreLayout ctx).highWork =
        358) := by
  refine ⟨fun hw => ?_, fun hw => balancedTerms_total_2153 hb hw hpl hfit⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
  obtain ⟨q1, q2, q3, p3⟩ := standard_terms_2347
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have s1 := sitePeak_2049_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s2 := sitePeak_2348_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s5 := sitePeak_2050_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have ef : regSize (qubitReg ctx.flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, balancedTerms, policyTerms, e1, e2, e3, e4, e5, e6, e7, ef,
    Nat.reduceAdd, s1, s2, s5, q1, q2, q3, p3, ↓reduceIte]
  rfl

/-- **The balanced-aware core at 2048, `w = 2153`**: `4205 + 358`. -/
theorem balancedCore_peak_standard_2153 {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (hb : Bench2048 (configContext cfg)) (hw : (configContext cfg).work.width = 2153)
    (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    ((balancedProvider standardLowerer Balanced.defaultRule pl r).core cfg profile).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4205 + 358 := by
  rw [balancedCore_peak Balanced.defaultRule (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile
    pl hpl hfit r, hybridBase_card iso, hb.data, hw, ← balancedTerms_eq_balancedTermsOf,
    balancedTerms_total_2153 hb hw hpl hfit]

/-! ## Side by side, core -/

/-- **Balanced core side by side on ForShor's `standardPolicy2` reference layout**, every odd
2048-bit instance, both levels, the same registers, the measured control and the same multiplier
`c`, both in ForShor's `peakQubitsFor standardLowerer.policy.negation`: the balanced hybrid core
(`balancedProvider`, `(43008, 43007)` pools) from `hybridBase` and ForShor's balanced reference
core from its `MulSpace` base. -/
theorem balanced_core_side_by_side_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) {c : ℕ} (hc : Nat.Coprime c inst.N) :
    let R := referenceReserves standardLowerer inst ℓ
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hctrl : ControlOutside inst.N ℓ R (refControl standardPolicy2 inst ℓ) :=
      firstControl_outside (one_lt_inst inst)
    let hs := referenceReserves_standard inst hN hℓ
    let hf := fit2048_standard hN hR hc hctrl hodd hℓ hs.1 hs.2
    let pl := pools2048 hN hR hc hctrl 43008 43007
    let r := PolicyPhases.ofFit standardLowerer _ pl hf.1 hf.2 (iso2048 hN hR hc hctrl)
    let hyb := (balancedProvider standardLowerer Balanced.defaultRule pl r).core
      (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
    (ℓ = Reference.m2048 →
      hyb.peakQubitsFor standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 + 558 ∧
      (refBalancedCore standardPolicy2 inst ℓ c).peakQubitsFor standardLowerer.policy.negation
        (refBaseSC standardPolicy2 inst ℓ) = 8796 + 558) ∧
    (ℓ = m53 →
      hyb.peakQubitsFor standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) = 4205 + 358 ∧
      (refBalancedCore standardPolicy2 inst ℓ c).peakQubitsFor standardLowerer.policy.negation
        (refBaseSC standardPolicy2 inst ℓ) = 8408 + 358) := by
  intro R hR hctrl hs hf pl r hyb
  have hb := bench2048 hN hR hc hctrl hodd hℓ
  have hww : (ctx2048 hN hR hc hctrl).work.width = workWidth inst.N ℓ := configContext_work_width
  have href := balancedReference_standard_2048 inst hN c
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · subst e
    exact balancedCore_peak_standard_2347 _ _ (iso2048 hN hR hc hctrl) hb
      (hww.trans (workWidth_m2048 hN)) pl hf.1 hf.2 r
  · subst e
    exact href.1
  · subst e
    exact balancedCore_peak_standard_2153 _ _ (iso2048 hN hR hc hctrl) hb
      (hww.trans (workWidth_m53 hN)) pl hf.1 hf.2 r
  · subst e
    exact href.2.2.2.2.1

/-! ## The balanced hybrid core without scratch, and its whole circuits

The measured circuit and the coherent circuit with the balanced provider in place of the policy
core: the same frame (`MeasuredSpace` / `coherentLive`, `of_superset_of_reach`), with
`SiteProvider.core_walk` / `core_reach` for `balancedProvider` on the ghost configuration. -/

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η) (R : Balanced.Rule)

/-- **The balanced-aware scratch-free core**: `balancedProvider` (`sfCore`). -/
def balancedCore (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (r : sf.Phases L pl) : LowGate :=
  (balancedProvider L R pl (r.toPolicy (sf.ghostAbove ∅))).sfCore sf profile

/-- Its peak term: `balancedTerms` on the ghost context (widths and pools only). -/
def balancedTerm (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) : ℕ :=
  (balancedTermsOf L F R (sf.ghostCtx (sf.ghostAbove ∅)) pl).total
    (coreLayout (sf.ghostCtx (sf.ghostAbove ∅))).highWork

variable {L : PhaseProductLowerer}

theorem balancedCore_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl) :
    WalkFact (scratchFor L.policy.negation) sf.base (sf.balancedCore R L profile pl r)
      (sf.balancedTerm R L F pl) :=
  SiteProvider.core_walk (sf.withGhost (sf.ghostAbove ∅)) profile
    (balancedProvider_walks R hP F ((sf.pools_iff (sf.ghostAbove ∅)).mp hpl)
      ((sf.sitesFit_iff (sf.ghostAbove ∅)).mp hfit) (r.toPolicy (sf.ghostAbove ∅))
      (configContext_work_pos _ profile))

theorem balancedCore_reach (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (r : sf.Phases L pl) : reach (sf.balancedCore R L profile pl r) ⊆ sf.owned :=
  SiteProvider.core_reach (sf.withGhost (sf.ghostAbove ∅)) profile
    (balancedProvider_foot R F (r.toPolicy (sf.ghostAbove ∅))) ((sf.pools_iff (sf.ghostAbove ∅)).mp hpl)

/-- The balanced term at the 2048 widths, `standardPolicy2`, on pools it fits: `558` / `358`. -/
theorem balancedTerm_standard {pl : PolicyPools} (hd : sf.data.width = 2048)
    (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowerer pl) :
    (sf.work.width = 2347 → sf.balancedTerm Balanced.defaultRule standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) pl = 558) ∧
      (sf.work.width = 2153 → sf.balancedTerm Balanced.defaultRule standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) pl = 358) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    show (balancedTermsOf _ _ _ _ _).total _ = _
    rw [← balancedTerms_eq_balancedTermsOf]
    exact (balancedTerms_total_2048 hb hpl hfit).1 hw
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    show (balancedTermsOf _ _ _ _ _).total _ = _
    rw [← balancedTerms_eq_balancedTermsOf]
    exact (balancedTerms_total_2048 hb hpl hfit).2 hw

/-! ### The measured circuit -/

/-- Round `j`'s balanced core. -/
def balancedRound (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    LowGate :=
  (sf.roundCfg a ha m j).balancedCore R L profile pl
    (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)

/-- **The whole measured-readout circuit with the balanced-aware core** (`measuredCircuit`). -/
def balancedMeasured (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) :
    MLowGate :=
  measuredCircuit sf.data.active (sf.balancedRound R L profile pl hpl hfit a ha m) sf.ctrl m

/-- **Balanced measured peak, frame form**: from every `MeasuredSpace` live set, if every round's
balanced term is `T`, the circuit returns and peaks at `|L| + (if m = 0 then 0 else T)`. -/
theorem balancedMeasured_fact (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ)
    {Ls : Finset ℕ} (hL : sf.MeasuredSpace Ls) {T : ℕ}
    (hT : ∀ j, (sf.roundCfg a ha m j).balancedTerm R L F pl = T) :
    MFact L.policy (sf.balancedMeasured R L profile pl hpl hfit a ha m) Ls Ls
      (Ls.card + if m = 0 then 0 else T) :=
  measuredCircuit_fact _ _ (fun _ hq => hL.base_sub (sf.data_mem_base hq))
    (hL.base_sub sf.ctrl_mem_base) m fun j _ =>
      MFact.of_walk ((((sf.roundCfg a ha m j).balancedCore_walk R hP F profile pl hpl hfit
        (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)).congr (hT j)).of_superset_of_reach
          hL.base_sub ((sf.roundCfg a ha m j).balancedCore_reach R F profile pl hpl _) hL.owned_live)

/-- **Balanced measured peak from the hybrid base** (`|base| = d + w + 4`). -/
theorem balancedMeasured_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ)
    {T : ℕ} (hT : ∀ j, (sf.roundCfg a ha m j).balancedTerm R L F pl = T) :
    MLowGate.after (sf.balancedMeasured R L profile pl hpl hfit a ha m) sf.base = sf.base ∧
      (sf.balancedMeasured R L profile pl hpl hfit a ha m).peakQubitsFor L.policy.negation sf.base =
        sf.data.width + sf.work.width + 4 + if m = 0 then 0 else T := by
  have h := sf.balancedMeasured_fact R hP F profile pl hpl hfit a ha m sf.measuredSpace_base hT
  rw [sf.base_card] at h
  exact h

/-! ### The coherent circuit -/

variable {x : ExtReg}

/-- The balanced core of step `(e, q)` (`.id` off the exponent register, never used). -/
def balancedStep (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (e q : ℕ) : LowGate :=
  if hq : q ∈ x.active.qubits then
    (sf.stepCfg hx a ha e q hq).balancedCore R L profile pl
      (Phases.ofFit (sf := sf.stepCfg hx a ha e q hq) (hpl.step hx hq) hfit)
  else .id

/-- **The whole coherent-readout circuit with the balanced-aware core** (`coherentCircuit`,
ForShor's policy-lowered inverse exponent QFT). -/
def balancedCoherent (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) : LowGate :=
  coherentCircuit x.active sf.data.active (sf.balancedStep R L profile pl hpl hfit hx a ha)
    (L.lowerGate (IQFT x) hq)

theorem balancedStep_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) {T : ℕ}
    (hT : ∀ e q (hq : q ∈ x.active.qubits), (sf.stepCfg hx a ha e q hq).balancedTerm R L F pl = T)
    {e q : ℕ} (hq : q ∈ x.active.qubits) :
    WalkFact (scratchFor L.policy.negation) (sf.coherentLive x)
      (sf.balancedStep R L profile pl hpl hfit hx a ha e q) T := by
  rw [balancedStep, dite_eq_left hq]
  exact (((sf.stepCfg hx a ha e q hq).balancedCore_walk R hP F profile pl (hpl.step hx hq) hfit
    _).congr (hT e q hq)).of_superset_of_reach (stepCfg_base_sub hx hq)
    ((sf.stepCfg hx a ha e q hq).balancedCore_reach R F profile pl (hpl.step hx hq) _)
    (stepCfg_owned_live hx hq)

/-- **Balanced coherent peak** (equality): from `coherentLive x` the circuit returns and peaks at
`|x| + (d + w + 3) + max (if 0 < |x| then T else 0) (Rec.qftPeakOf F.peak.need |x|)`. -/
theorem balancedCoherent_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) {T : ℕ}
    (hT : ∀ e q (hq : q ∈ x.active.qubits), (sf.stepCfg hx a ha e q hq).balancedTerm R L F pl = T) :
    after (sf.balancedCoherent R L profile pl hpl hfit hx a ha hq) true (sf.coherentLive x) =
        sf.coherentLive x ∧
      (sf.balancedCoherent R L profile pl hpl hfit hx a ha hq).peakQubitsFor L.policy.negation
          (sf.coherentLive x) =
        x.width + (sf.data.width + sf.work.width + 3) +
          max (if 0 < x.width then T else 0) (Rec.qftPeakOf F.peak.need x.width) := by
  obtain ⟨h1, h2, -⟩ := coherentCircuit_walk hP F _ hq active_sub_coherentLive
    (fun _ hq => data_mem_coherentLive hq) (coherentLive_reserve hx)
    (fun _ => sf.balancedStep_walk R hP F profile pl hpl hfit hx a ha hT (List.get_mem _ _)) true
  exact ⟨h1, h2.trans (by rw [coherentLive_card hx])⟩

end ScratchFreeConfig

/-! ## Side by side, measured whole circuit -/

/-- **Balanced measured whole circuit side by side on ForShor's `standardPolicy2` reference
layout**, every odd 2048-bit instance, both levels, `m = log₂(2N²)` rounds on the same recycled
control, both in ForShor's `MLowGate.peakQubitsFor standardLowerer.policy.negation`: the measured circuit
with the balanced hybrid core from its base (`4399 + 558` / `4205 + 358`) and ForShor's balanced
measured reference (`Policy.lowerMBalanced`, the circuit `--balanced` prices) from
`orderFindingBaseSetSC` (`8796 + 558` / `8408 + 358`). -/
theorem balanced_measured_side_by_side_2048 (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    let R := referenceReserves standardLowerer inst ℓ
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hctrl : ControlOutside inst.N ℓ R (refControl standardPolicy2 inst ℓ) :=
      firstControl_outside (one_lt_inst inst)
    let hs := referenceReserves_standard inst hN hℓ
    let hf := fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hs.1 hs.2
    let hyb := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule standardLowerer
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2
      inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    let ref := orderFindingSemiclassicalLowBalanced standardPolicy2 Balanced.defaultRule inst.a
      inst.N (refControl standardPolicy2 inst ℓ) (Nat.log2 (2 * inst.N ^ 2))
      (refLayout standardPolicy2 inst ℓ).data (refLayout standardPolicy2 inst ℓ).work
      (refLayout standardPolicy2 inst ℓ).scratch (refLayout standardPolicy2 inst ℓ).flag
      (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst ℓ)
      (Reference.reference_step4Workspace standardPolicy2 inst ℓ)
      (refMeasured_workspaceOK standardPolicy2 inst ℓ _)
    (ℓ = Reference.m2048 →
      hyb.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4399 + 558 ∧
      ref.peakQubitsFor standardLowerer.policy.negation (refBaseSC standardPolicy2 inst ℓ) = 8796 + 558) ∧
    (ℓ = m53 →
      hyb.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4205 + 358 ∧
      ref.peakQubitsFor standardLowerer.policy.negation (refBaseSC standardPolicy2 inst ℓ) =
        8408 + 358) := by
  intro R hR hctrl hs hf hyb ref
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hT := fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
    (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm_standard hd hodd hf.1 hf.2)
  have href := balancedReference_standard_2048 inst hN 1
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · subst e
    have hw' := hw.trans (workWidth_m2048 hN)
    have h := ((measured2048 hN hR hctrl).balancedMeasured_peak Balanced.defaultRule
      (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) (fun j => (hT j).1 hw')).2
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    exact h
  · subst e
    exact href.2.1
  · subst e
    have hw' := hw.trans (workWidth_m53 hN)
    have h := ((measured2048 hN hR hctrl).balancedMeasured_peak Balanced.defaultRule
      (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) (fun j => (hT j).2 hw')).2
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    exact h
  · subst e
    exact href.2.2.2.2.2.1

/-! ## Side by side, coherent whole circuit -/

/-- **Balanced coherent whole circuit side by side on ForShor's `standardPolicy2` reference
layout**, every odd 2048-bit instance, both levels, the same exponent register and controls, both in
ForShor's `peakQubitsFor standardLowerer.policy.negation`: the coherent circuit with the balanced hybrid
core from its live set (`9052 / 9051` at `w = 2347`, `8658 / 8657` at `w = 2153`, for
`xW = 4096 / 4095`) and ForShor's `Balanced.balancedShorCircuit` from `orderFindingBaseSet`
(`13449 / 13448`, `12861 / 12860`). -/
theorem balanced_coherent_side_by_side_2048 (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    let R := referenceReserves standardLowerer inst ℓ
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hs := referenceReserves_standard inst hN hℓ
    let hq : standardLowerer.GateWorkspaceOK (IQFT (x inst.N R)) :=
      (Reference.reference_gateWorkspaceOK standardPolicy2 inst ℓ).2.2.2
    let hf := fit2048_standard hN hR _ _ hodd hℓ hs.1 hs.2
    let hyb := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule standardLowerer
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 43008 43007) hf.1 hf.2
      (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    let ref := Balanced.balancedShorCircuit standardPolicy2 Balanced.defaultRule inst ℓ
    let refBase := orderFindingBaseSet (refLayout standardPolicy2 inst ℓ).x
      (refLayout standardPolicy2 inst ℓ).data (refLayout standardPolicy2 inst ℓ).work
      (refLayout standardPolicy2 inst ℓ).scratch (refLayout standardPolicy2 inst ℓ).flag
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 9052 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 13449) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 9051 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 13448)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8658 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 12861) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8657 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 12860)) := by
  intro R hR hs hq hf hyb ref refBase
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  have hT := fun e q (hq : q ∈ (x inst.N R).active.qubits) =>
    ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
      hq).balancedTerm_standard hd hodd
      (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR) hq)
      hf.2
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  obtain ⟨q6, q5⟩ := qftPeak_standard_x
  have href := balancedReference_standard_2048 inst hN 1
  have hyb_eq : ∀ {T : ℕ}, (∀ e q (hq : q ∈ (x inst.N R).active.qubits),
      ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
        hq).balancedTerm Balanced.defaultRule standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
          (canonicalPools (ctx2048c ℓ hN hR) 43008 43007) = T) →
      hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) =
        xWidth inst.N + (2048 + workWidth inst.N ℓ + 3) +
          max T (Rec.qftPeak standardPolicy2 (xWidth inst.N)) := by
    intro T hT'
    have h := ((coherent2048 ℓ hN hR).balancedCoherent_peak Balanced.defaultRule
      (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2) (profile2048 hN hR _ _)
      (canonicalPools (ctx2048c ℓ hN hR) 43008 43007) hf.1 hf.2 (coherentLayout2048 ℓ hN hR) inst.a
      (instCoprime inst) hq hT').2
    rw [hd, hw, x_width] at h
    simp only [hx0, ↓reduceIte] at h
    exact h
  refine ⟨fun e => ⟨fun hx => ⟨?_, ?_⟩, fun hx => ⟨?_, ?_⟩⟩,
    fun e => ⟨fun hx => ⟨?_, ?_⟩, fun hx => ⟨?_, ?_⟩⟩⟩
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).1 (hw.trans (workWidth_m2048 hN)), workWidth_m2048 hN, hx,
      q6]
    rfl
  · subst e
    exact href.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).1 (hw.trans (workWidth_m2048 hN)), workWidth_m2048 hN, hx,
      q5]
    rfl
  · subst e
    exact href.2.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).2 (hw.trans (workWidth_m53 hN)), workWidth_m53 hN, hx, q6]
    rfl
  · subst e
    exact href.2.2.2.2.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).2 (hw.trans (workWidth_m53 hN)), workWidth_m53 hN, hx, q5]
    rfl
  · subst e
    exact href.2.2.2.2.2.2.2 hx

/-! ## The exact-width copy: the policy `--balanced` prints and the board prices

`--balanced` is the exact width rule plus the balanced split; the board prices
`policy.with_widths("exact")`. `standardLowererExact` is `standardLowerer` with
`widthRule := .exact` (ForShor's `policyExact`, `Submission/PolicyCheck.lean:229`, for this policy). -/

/-- `standardPolicy2` on the exact width rule. -/
abbrev standardPolicy2Exact : ShorLoweringPolicy := { standardPolicy2 with widthRule := .exact }

/-- The exact-width-rule table as a lowerer. -/
abbrev standardLowererExact : PhaseProductLowerer := PhaseProductLowerer.ofPolicy standardPolicy2Exact

theorem standardPolicy2Exact_admissible : standardPolicy2Exact.Admissible :=
  standardPolicy_admissible 2 (by decide)

theorem balancedRefTerms_exact_2048 :
    refBalancedTerms standardPolicy2Exact 2048 2347 4398 = [390, 82, 66, 389, 3, 91, 387, 389] ∧
      refBalancedTerms standardPolicy2Exact 2048 2153 4204 = [194, 84, 66, 193, 3, 89, 191, 193] := by
  decide +kernel

theorem orderFindingPeakUSC_exact_2048 :
    Policy.orderFindingPeakUSC standardPolicy2Exact Balanced.defaultRule 2048 2347 4398 = 390 ∧
      Policy.orderFindingPeakUSC standardPolicy2Exact Balanced.defaultRule 2048 2153 4204 = 194 := by
  simp only [orderFindingPeakUSC_eq_terms, balancedRefTerms_exact_2048]
  decide

theorem orderFindingPeakU_exact_2048 :
    Policy.orderFindingPeakU standardPolicy2Exact Balanced.defaultRule 4096 2048 2347 4398 = 390 ∧
      Policy.orderFindingPeakU standardPolicy2Exact Balanced.defaultRule 4095 2048 2347 4398 = 390 ∧
      Policy.orderFindingPeakU standardPolicy2Exact Balanced.defaultRule 4096 2048 2153 4204 = 194 ∧
      Policy.orderFindingPeakU standardPolicy2Exact Balanced.defaultRule 4095 2048 2153 4204 = 194 := by
  decide +kernel

/-- **ForShor's balanced reference at 2048, exact widths** (the board's measured route): core and
measured `8796 + 390` / `8408 + 194`; coherent `13281 / 13280` and `12697 / 12696`. -/
theorem balancedReference_exact_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (c : ℕ) :
    (refBalancedCore standardPolicy2Exact inst Reference.m2048 c).peakQubitsFor
        standardLowererExact.policy.negation (refBaseSC standardPolicy2Exact inst Reference.m2048) =
      8796 + 390 ∧
    (orderFindingSemiclassicalLowBalanced standardPolicy2Exact Balanced.defaultRule inst.a inst.N
        (refControl standardPolicy2Exact inst Reference.m2048) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout standardPolicy2Exact inst Reference.m2048).data
        (refLayout standardPolicy2Exact inst Reference.m2048).work
        (refLayout standardPolicy2Exact inst Reference.m2048).scratch
        (refLayout standardPolicy2Exact inst Reference.m2048).flag
        (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2Exact inst Reference.m2048)
        (Reference.reference_step4Workspace standardPolicy2Exact inst Reference.m2048)
        (refMeasured_workspaceOK standardPolicy2Exact inst Reference.m2048 _)).peakQubitsFor
        standardLowererExact.policy.negation (refBaseSC standardPolicy2Exact inst Reference.m2048) =
      8796 + 390 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit standardPolicy2Exact Balanced.defaultRule inst
          Reference.m2048).peakQubitsFor standardLowererExact.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2Exact inst Reference.m2048).x
          (refLayout standardPolicy2Exact inst Reference.m2048).data
          (refLayout standardPolicy2Exact inst Reference.m2048).work
          (refLayout standardPolicy2Exact inst Reference.m2048).scratch
          (refLayout standardPolicy2Exact inst Reference.m2048).flag) = 13281) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit standardPolicy2Exact Balanced.defaultRule inst
          Reference.m2048).peakQubitsFor standardLowererExact.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2Exact inst Reference.m2048).x
          (refLayout standardPolicy2Exact inst Reference.m2048).data
          (refLayout standardPolicy2Exact inst Reference.m2048).work
          (refLayout standardPolicy2Exact inst Reference.m2048).scratch
          (refLayout standardPolicy2Exact inst Reference.m2048).flag) = 13280) ∧
    (refBalancedCore standardPolicy2Exact inst m53 c).peakQubitsFor standardLowererExact.policy.negation
        (refBaseSC standardPolicy2Exact inst m53) = 8408 + 194 ∧
    (orderFindingSemiclassicalLowBalanced standardPolicy2Exact Balanced.defaultRule inst.a inst.N
        (refControl standardPolicy2Exact inst m53) (Nat.log2 (2 * inst.N ^ 2))
        (refLayout standardPolicy2Exact inst m53).data (refLayout standardPolicy2Exact inst m53).work
        (refLayout standardPolicy2Exact inst m53).scratch
        (refLayout standardPolicy2Exact inst m53).flag
        (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2Exact inst m53)
        (Reference.reference_step4Workspace standardPolicy2Exact inst m53)
        (refMeasured_workspaceOK standardPolicy2Exact inst m53 _)).peakQubitsFor
        standardLowererExact.policy.negation (refBaseSC standardPolicy2Exact inst m53) = 8408 + 194 ∧
    (xWidth inst.N = 4096 →
      (Balanced.balancedShorCircuit standardPolicy2Exact Balanced.defaultRule inst m53).peakQubitsFor
        standardLowererExact.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2Exact inst m53).x
          (refLayout standardPolicy2Exact inst m53).data
          (refLayout standardPolicy2Exact inst m53).work
          (refLayout standardPolicy2Exact inst m53).scratch
          (refLayout standardPolicy2Exact inst m53).flag) = 12697) ∧
    (xWidth inst.N = 4095 →
      (Balanced.balancedShorCircuit standardPolicy2Exact Balanced.defaultRule inst m53).peakQubitsFor
        standardLowererExact.policy.negation
        (orderFindingBaseSet (refLayout standardPolicy2Exact inst m53).x
          (refLayout standardPolicy2Exact inst m53).data
          (refLayout standardPolicy2Exact inst m53).work
          (refLayout standardPolicy2Exact inst m53).scratch
          (refLayout standardPolicy2Exact inst m53).flag) = 12696) := by
  have hP := standardPolicy2Exact_admissible
  obtain ⟨a1, a2, a3⟩ := balancedReference_2048 standardPolicy2Exact inst hP hN Reference.m2048 c
  obtain ⟨b1, b2, b3⟩ := balancedReference_2048 standardPolicy2Exact inst hP hN m53 c
  obtain ⟨u1, u2⟩ := orderFindingPeakUSC_exact_2048
  obtain ⟨v1, v2, v3, v4⟩ := orderFindingPeakU_exact_2048
  rw [workWidth_m2048 hN] at a1 a2 a3
  rw [workWidth_m53 hN] at b1 b2 b3
  rw [u1] at a1 a2
  rw [u2] at b1 b2
  refine ⟨a1, a2, fun hx => ?_, fun hx => ?_, b1, b2, fun hx => ?_, fun hx => ?_⟩
  · rw [hx, v1] at a3; exact a3
  · rw [hx, v2] at a3; exact a3
  · rw [hx, v3] at b3; exact b3
  · rw [hx, v4] at b3; exact b3

/-! ### The balanced hybrid at exact widths -/

theorem poolNeed_exact_2048 :
    poolNeed standardLowererExact (coreSiteWidths 2048 2347 0) = (14336, 14335) ∧
      poolNeed standardLowererExact (coreSiteWidths 2048 2153 0) = (14336, 14335) := by
  simp only [poolNeed_eq_budget]
  decide +kernel

theorem reserveNeed_exact_2348 :
    Policy.reserveNeed standardPolicy2Exact 2348 2348 = (14036, 14036) := by
  rw [← reserveBudgetD_eq]
  decide +kernel

theorem reserveNeed_exact_2154 :
    Policy.reserveNeed standardPolicy2Exact 2154 2154 = (14230, 14230) := by
  rw [← reserveBudgetD_eq]
  decide +kernel

theorem peakReserve_exact_2348 : Rec.peakReserve standardPolicy2Exact 2348 2348 = 89 := by
  rw [← peakReserveD_eq]
  decide +kernel

theorem peakReserve_exact_2154 : Rec.peakReserve standardPolicy2Exact 2154 2154 = 87 := by
  rw [← peakReserveD_eq]
  decide +kernel

/-- ForShor's live terms at the exact widths. -/
theorem exact_terms :
    Rec.qftPeak standardPolicy2Exact 2347 = 82 ∧ Rec.qftPeak standardPolicy2Exact 2153 = 84 ∧
      Rec.qftPeak standardPolicy2Exact 2049 = 66 ∧ Rec.qftPeak standardPolicy2Exact 2050 = 65 ∧
      Rec.peakReserve standardPolicy2Exact 2 2050 = 0 ∧ Rec.qftPeak standardPolicy2Exact 4096 = 71 ∧
      Rec.qftPeak standardPolicy2Exact 4095 = 72 := by
  rw [← qftPeakD_eq, ← peakReserveD_eq]
  decide +kernel

/-- The reserve needs of ForShor's exact-width reference layout at Steps 1 and 4. -/
theorem reserveNeed_exact_sites :
    (Policy.reserveNeed standardPolicy2Exact 2049 2348).1 = 14335 ∧
      (Policy.reserveNeed standardPolicy2Exact 2348 4399).1 = 30420 ∧
      (Policy.reserveNeed standardPolicy2Exact 2049 2154).1 = 14335 ∧
      (Policy.reserveNeed standardPolicy2Exact 2154 4205).1 = 30614 := by
  simp only [← reserveBudgetD_eq]
  decide +kernel

theorem sitePeak_exact_2049_2348 {cx cz : ℕ} (hx : 14335 ≤ cx) (hz : 14036 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2049 cx 2348 cz = 388 := by
  have hx' : 2348 - 2049 + 14036 ≤ cx := by omega
  have hz' : 2348 - 2348 + 14036 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_step1_2048, Rec.planFits,
    reserveNeed_exact_2348, Rec.splitPeakOf, peakReserve_exact_2348, hx', hz']

theorem sitePeak_exact_2348_2050 {cx cz : ℕ} (hx : 14036 ≤ cx) (hz : 14334 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2348 cx 2050 cz = 387 := by
  have hx' : 2348 - 2348 + 14036 ≤ cx := by omega
  have hz' : 2348 - 2050 + 14036 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2348_2050, Rec.planFits,
    reserveNeed_exact_2348, Rec.splitPeakOf, peakReserve_exact_2348, hx', hz']

theorem sitePeak_exact_2050_2348 {cx cz : ℕ} (hx : 14334 ≤ cx) (hz : 14036 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2050 cx 2348 cz = 387 := by
  have hx' : 2348 - 2050 + 14036 ≤ cx := by omega
  have hz' : 2348 - 2348 + 14036 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2348_2050, Rec.planFits,
    reserveNeed_exact_2348, Rec.splitPeakOf, peakReserve_exact_2348, hx', hz']

theorem sitePeak_exact_2049_2154 {cx cz : ℕ} (hx : 14335 ≤ cx) (hz : 14230 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2049 cx 2154 cz = 192 := by
  have hx' : 2154 - 2049 + 14230 ≤ cx := by omega
  have hz' : 2154 - 2154 + 14230 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2049, Rec.planFits,
    reserveNeed_exact_2154, Rec.splitPeakOf, peakReserve_exact_2154, hx', hz']

theorem sitePeak_exact_2154_2050 {cx cz : ℕ} (hx : 14230 ≤ cx) (hz : 14334 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2154 cx 2050 cz = 191 := by
  have hx' : 2154 - 2154 + 14230 ≤ cx := by omega
  have hz' : 2154 - 2050 + 14230 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2050, Rec.planFits,
    reserveNeed_exact_2154, Rec.splitPeakOf, peakReserve_exact_2154, hx', hz']

theorem sitePeak_exact_2050_2154 {cx cz : ℕ} (hx : 14334 ≤ cx) (hz : 14230 ≤ cz) :
    Rec.sitePeak standardPolicy2Exact Balanced.defaultRule 2050 cx 2154 cz = 191 := by
  have hx' : 2154 - 2050 + 14230 ≤ cx := by omega
  have hz' : 2154 - 2154 + 14230 ≤ cz := by omega
  simp [Rec.sitePeak, Balanced.defaultRule, defaultPlan_2154_2050, Rec.planFits,
    reserveNeed_exact_2154, Rec.splitPeakOf, peakReserve_exact_2154, hx', hz']

section ExactCtx
variable {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **Exact-width site fit at 2048**: under `CorePools`, iff the pools hold `(14336, 14335)`. -/
theorem coreSitesFit_exact_iff (hb : Bench2048 ctx) (hpl : CorePools ctx pl) :
    CoreSitesFit standardLowererExact ctx pl ↔ 14336 ≤ regSize pl.X ∧ 14335 ≤ regSize pl.Z := by
  have hw0 : 0 < ctx.work.width := by rcases hb.work with h | h <;> omega
  have hv : valuation ctx ≤ ctx.work.width := by
    rw [valuation_eq_zero_of_odd ctx hb.odd]
    exact Nat.zero_le _
  have hs : coreSiteWidths ctx.data.width ctx.work.width (valuation ctx) =
      coreSiteWidths 2048 ctx.work.width 0 := by
    rw [hb.data, valuation_eq_zero_of_odd ctx hb.odd]
  rw [coreSitesFit_iff_widthFit hpl hw0 hv, hs, widthFit_iff_poolNeed]
  rcases hb.work with h | h <;> rw [h]
  · rw [poolNeed_exact_2048.1]
  · rw [poolNeed_exact_2048.2]

/-- The balanced provider's term at exact widths: `390` at `w = 2347`, `194` at `w = 2153`. -/
theorem balancedTerms_total_exact (hb : Bench2048 ctx) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowererExact ctx pl) :
    (ctx.work.width = 2347 →
      (balancedTerms standardPolicy2Exact Balanced.defaultRule ctx pl).total
        (coreLayout ctx).highWork = 390) ∧
    (ctx.work.width = 2153 →
      (balancedTerms standardPolicy2Exact Balanced.defaultRule ctx pl).total
        (coreLayout ctx).highWork = 194) := by
  obtain ⟨hX, hZ⟩ := (coreSitesFit_exact_iff hb hpl).mp hfit
  obtain ⟨q1, q2, q3, q4, p3, -, -⟩ := exact_terms
  have ef : regSize (qubitReg ctx.flag) = 1 := rfl
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
    have s1 := sitePeak_exact_2049_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s2 := sitePeak_exact_2348_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s5 := sitePeak_exact_2050_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    simp only [CoreTerms.total, bodyTerm, balancedTerms, policyTerms, e1, e2, e3, e4, e5, e6, e7,
      ef, Nat.reduceAdd, s1, s2, s5, q1, q3, q4, p3, ↓reduceIte]
    rfl
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2153 hb hw
    have s1 := sitePeak_exact_2049_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s2 := sitePeak_exact_2154_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s5 := sitePeak_exact_2050_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    simp only [CoreTerms.total, bodyTerm, balancedTerms, policyTerms, e1, e2, e3, e4, e5, e6, e7,
      ef, Nat.reduceAdd, s1, s2, s5, q2, q3, q4, p3, ↓reduceIte]
    rfl

end ExactCtx

/-- **The balanced hybrid core at exact widths**: `4399 + 390` (w = 2347), `4205 + 194` (w = 2153). -/
theorem balancedCore_peak_exact {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (hb : Bench2048 (configContext cfg)) (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
    (hfit : CoreSitesFit standardLowererExact (configContext cfg) pl)
    (r : PolicyPhases standardLowererExact (configContext cfg) pl) :
    ((configContext cfg).work.width = 2347 →
      ((balancedProvider standardLowererExact Balanced.defaultRule pl r).core cfg
        profile).peakQubitsFor standardLowererExact.policy.negation (hybridBase (configContext cfg)) =
        4399 + 390) ∧
    ((configContext cfg).work.width = 2153 →
      ((balancedProvider standardLowererExact Balanced.defaultRule pl r).core cfg
        profile).peakQubitsFor standardLowererExact.policy.negation (hybridBase (configContext cfg)) =
        4205 + 194) := by
  have h := balancedCore_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) cfg profile pl
    hpl hfit r
  rw [hybridBase_card iso, hb.data, ← balancedTerms_eq_balancedTermsOf] at h
  have ht := balancedTerms_total_exact hb hpl hfit
  exact ⟨fun hw => by rw [h, hw, ht.1 hw], fun hw => by rw [h, hw, ht.2 hw]⟩

/-- ForShor's exact-width reference layout holds the hybrid's exact-width pools (`14336, 14335`)
plus one qubit each, at both levels, every 2048-bit modulus. -/
theorem referenceReserves_exact (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    14337 ≤ (referenceReserves standardLowererExact inst ℓ).data ∧
      14336 ≤ (referenceReserves standardLowererExact inst ℓ).work := by
  have h := referenceReserves_ge standardLowererExact inst ℓ
  obtain ⟨r1, r2, r3, r4⟩ := reserveNeed_exact_sites
  have q1 : (standardLowererExact.need 2049 2348).1 = 14335 := r1
  have q2 : (standardLowererExact.need 2348 4399).1 = 30420 := r2
  have q3 : (standardLowererExact.need 2049 2154).1 = 14335 := r3
  have q4 : (standardLowererExact.need 2154 4205).1 = 30614 := r4
  rw [scratchWidth_2048 hN, dataWidth_2048 hN] at h
  rcases hℓ with rfl | rfl
  · rw [workWidth_m2048 hN, q1, q2] at h
    omega
  · rw [workWidth_m53 hN, q3, q4] at h
    omega

/-- The canonical `(14336, 14335)` pools on a 2048-bit configuration fit `standardPolicy2Exact`. -/
theorem fit2048_exact {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl) (hodd : N % 2 = 1)
    (hℓ : Level2048 ℓ) (hx : 14337 ≤ R.data) (hz : 14336 ≤ R.work) :
    CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 14336 14335) ∧
      CoreSitesFit standardLowererExact (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 14336 14335) := by
  refine fit2048 hN hR hc hctrl hodd hx hz ?_
  rw [widthFit_iff_poolNeed]
  rcases workWidth_level hN hℓ with h | h <;> rw [h]
  · rw [poolNeed_exact_2048.1]
    omega
  · rw [poolNeed_exact_2048.2]
    omega

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η)

theorem balancedTerm_exact {pl : PolicyPools} (hd : sf.data.width = 2048)
    (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowererExact pl) :
    (sf.work.width = 2347 → sf.balancedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl = 390) ∧
      (sf.work.width = 2153 →
        sf.balancedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl = 194) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    show (balancedTermsOf _ _ _ _ _).total _ = _
    rw [← balancedTerms_eq_balancedTermsOf]
    exact (balancedTerms_total_exact hb hpl hfit).1 hw
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    show (balancedTermsOf _ _ _ _ _).total _ = _
    rw [← balancedTerms_eq_balancedTermsOf]
    exact (balancedTerms_total_exact hb hpl hfit).2 hw

end ScratchFreeConfig

/-! ### Side by side at exact widths: the board's route -/

/-- **Balanced side by side at exact widths on ForShor's exact-width reference layout** (the
route `--balanced` prints and the board prices), every odd 2048-bit instance, both levels, same
registers and controls, ForShor's count: core `4399 + 390` vs `8796 + 390` (`w = 2347`),
`4205 + 194` vs `8408 + 194` (`w = 2153`); the whole measured circuit (`m = log₂(2N²)`) the same
numbers. -/
theorem balanced_exact_side_by_side_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) {c : ℕ} (hc : Nat.Coprime c inst.N) :
    let R := referenceReserves standardLowererExact inst ℓ
    let hR := referenceReserves_ready standardLowererExact inst ℓ
    let hctrl : ControlOutside inst.N ℓ R (refControl standardPolicy2Exact inst ℓ) :=
      firstControl_outside (one_lt_inst inst)
    let hs := referenceReserves_exact inst hN hℓ
    let hf := fit2048_exact hN hR hc hctrl hodd hℓ hs.1 hs.2
    let pl := pools2048 hN hR hc hctrl 14336 14335
    let r := PolicyPhases.ofFit standardLowererExact _ pl hf.1 hf.2 (iso2048 hN hR hc hctrl)
    let hybCore := (balancedProvider standardLowererExact Balanced.defaultRule pl r).core
      (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
    let hf1 := fit2048_exact hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hs.1 hs.2
    let hybMeas := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule
      standardLowererExact (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf1.1 hf1.2
      inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    let refMeas := orderFindingSemiclassicalLowBalanced standardPolicy2Exact Balanced.defaultRule
      inst.a inst.N (refControl standardPolicy2Exact inst ℓ) (Nat.log2 (2 * inst.N ^ 2))
      (refLayout standardPolicy2Exact inst ℓ).data (refLayout standardPolicy2Exact inst ℓ).work
      (refLayout standardPolicy2Exact inst ℓ).scratch (refLayout standardPolicy2Exact inst ℓ).flag
      (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2Exact inst ℓ)
      (Reference.reference_step4Workspace standardPolicy2Exact inst ℓ)
      (refMeasured_workspaceOK standardPolicy2Exact inst ℓ _)
    (ℓ = Reference.m2048 →
      hybCore.peakQubitsFor standardLowererExact.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) =
        4399 + 390 ∧
      (refBalancedCore standardPolicy2Exact inst ℓ c).peakQubitsFor standardLowererExact.policy.negation
        (refBaseSC standardPolicy2Exact inst ℓ) = 8796 + 390 ∧
      hybMeas.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base =
        4399 + 390 ∧
      refMeas.peakQubitsFor standardLowererExact.policy.negation (refBaseSC standardPolicy2Exact inst ℓ) =
        8796 + 390) ∧
    (ℓ = m53 →
      hybCore.peakQubitsFor standardLowererExact.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) =
        4205 + 194 ∧
      (refBalancedCore standardPolicy2Exact inst ℓ c).peakQubitsFor standardLowererExact.policy.negation
        (refBaseSC standardPolicy2Exact inst ℓ) = 8408 + 194 ∧
      hybMeas.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base =
        4205 + 194 ∧
      refMeas.peakQubitsFor standardLowererExact.policy.negation (refBaseSC standardPolicy2Exact inst ℓ) =
        8408 + 194) := by
  intro R hR hctrl hs hf pl r hybCore hf1 hybMeas refMeas
  have hb := bench2048 hN hR hc hctrl hodd hℓ
  have hww : (ctx2048 hN hR hc hctrl).work.width = workWidth inst.N ℓ := configContext_work_width
  have hcore := balancedCore_peak_exact (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
    (iso2048 hN hR hc hctrl) hb pl hf.1 hf.2 r
  have hc1 := balancedReference_exact_2048 inst hN c
  have hm1 := balancedReference_exact_2048 inst hN 1
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hT := fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
    (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm_exact hd hodd hf1.1 hf1.2)
  have hmeas := fun {T : ℕ} (hT' : ∀ j, ((measured2048 hN hR hctrl).roundCfg inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm Balanced.defaultRule
        standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) = T) =>
    ((measured2048 hN hR hctrl).balancedMeasured_peak Balanced.defaultRule
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf1.1 hf1.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) hT').2
  refine ⟨fun e => ⟨?_, ?_, ?_, ?_⟩, fun e => ⟨?_, ?_, ?_, ?_⟩⟩
  · subst e
    exact hcore.1 (hww.trans (workWidth_m2048 hN))
  · subst e
    exact hc1.1
  · subst e
    have hw' := hw.trans (workWidth_m2048 hN)
    have h := hmeas (fun j => (hT j).1 hw')
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    exact h
  · subst e
    exact hm1.2.1
  · subst e
    exact hcore.2 (hww.trans (workWidth_m53 hN))
  · subst e
    exact hc1.2.2.2.2.1
  · subst e
    have hw' := hw.trans (workWidth_m53 hN)
    have h := hmeas (fun j => (hT j).2 hw')
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    exact h
  · subst e
    exact hm1.2.2.2.2.2.1

/-- **Coherent side by side at exact widths**: the coherent circuit with the balanced hybrid core
(`8884 / 8883` at `w = 2347`, `8494 / 8493` at `w = 2153`, `xW = 4096 / 4095`) and ForShor's
exact-width `Balanced.balancedShorCircuit` (`13281 / 13280`, `12697 / 12696`). -/
theorem balanced_exact_coherent_side_by_side_2048 (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    let R := referenceReserves standardLowererExact inst ℓ
    let hR := referenceReserves_ready standardLowererExact inst ℓ
    let hs := referenceReserves_exact inst hN hℓ
    let hq : standardLowererExact.GateWorkspaceOK (IQFT (x inst.N R)) :=
      (Reference.reference_gateWorkspaceOK standardPolicy2Exact inst ℓ).2.2.2
    let hf := fit2048_exact hN hR _ _ hodd hℓ hs.1 hs.2
    let hyb := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule standardLowererExact
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2
      (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    let ref := Balanced.balancedShorCircuit standardPolicy2Exact Balanced.defaultRule inst ℓ
    let refBase := orderFindingBaseSet (refLayout standardPolicy2Exact inst ℓ).x
      (refLayout standardPolicy2Exact inst ℓ).data (refLayout standardPolicy2Exact inst ℓ).work
      (refLayout standardPolicy2Exact inst ℓ).scratch (refLayout standardPolicy2Exact inst ℓ).flag
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8884 ∧
        ref.peakQubitsFor standardLowererExact.policy.negation refBase = 13281) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8883 ∧
        ref.peakQubitsFor standardLowererExact.policy.negation refBase = 13280)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8494 ∧
        ref.peakQubitsFor standardLowererExact.policy.negation refBase = 12697) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8493 ∧
        ref.peakQubitsFor standardLowererExact.policy.negation refBase = 12696)) := by
  intro R hR hs hq hf hyb ref refBase
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  have hT := fun e q (hq : q ∈ (x inst.N R).active.qubits) =>
    ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
      hq).balancedTerm_exact hd hodd
      (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR) hq)
      hf.2
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  obtain ⟨-, -, -, -, -, q6, q5⟩ := exact_terms
  have href := balancedReference_exact_2048 inst hN 1
  have hyb_eq : ∀ {T : ℕ}, (∀ e q (hq : q ∈ (x inst.N R).active.qubits),
      ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
        hq).balancedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
          (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) = T) →
      hyb.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) =
        xWidth inst.N + (2048 + workWidth inst.N ℓ + 3) +
          max T (Rec.qftPeak standardPolicy2Exact (xWidth inst.N)) := by
    intro T hT'
    have h := ((coherent2048 ℓ hN hR).balancedCoherent_peak Balanced.defaultRule
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) (profile2048 hN hR _ _)
      (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2 (coherentLayout2048 ℓ hN hR) inst.a
      (instCoprime inst) hq hT').2
    rw [hd, hw, x_width] at h
    simp only [hx0, ↓reduceIte] at h
    exact h
  refine ⟨fun e => ⟨fun hx => ⟨?_, ?_⟩, fun hx => ⟨?_, ?_⟩⟩,
    fun e => ⟨fun hx => ⟨?_, ?_⟩, fun hx => ⟨?_, ?_⟩⟩⟩
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).1 (hw.trans (workWidth_m2048 hN)), workWidth_m2048 hN, hx,
      q6]
    rfl
  · subst e
    exact href.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).1 (hw.trans (workWidth_m2048 hN)), workWidth_m2048 hN, hx,
      q5]
    rfl
  · subst e
    exact href.2.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).2 (hw.trans (workWidth_m53 hN)), workWidth_m53 hN, hx, q6]
    rfl
  · subst e
    exact href.2.2.2.2.2.2.1 hx
  · subst e
    rw [hyb_eq fun e q hq => (hT e q hq).2 (hw.trans (workWidth_m53 hN)), workWidth_m53 hN, hx, q5]
    rfl
  · subst e
    exact href.2.2.2.2.2.2.2 hx

#print axioms modMulPeak_sitePeak_eq_USC
#print axioms refCoreGate_workspaceOK
#print axioms refCoreFits
#print axioms refSites
#print axioms refBalancedCore_peak
#print axioms refBalancedMeasured_peak
#print axioms refBalancedCoherent_peak
#print axioms orderFindingPeakUSC_eq_terms
#print axioms balancedRefTerms_2048
#print axioms orderFindingPeakUSC_2048
#print axioms orderFindingPeakU_standard_2048
#print axioms orderFindingPeakU_P₀_2048
#print axioms balancedReference_2048
#print axioms balancedReference_standard_2048
#print axioms balancedReference_P₀_2048
#print axioms reserveNeed_standard_2154
#print axioms peakReserve_standard_2154
#print axioms sitePeak_2049_2154
#print axioms sitePeak_2154_2050
#print axioms sitePeak_2050_2154
#print axioms siteNeed_2049_2154
#print axioms siteNeed_2154_2050
#print axioms siteNeed_2050_2154
#print axioms standard_terms_2153
#print axioms widths_2153
#print axioms balancedSplitFit_iff_2153
#print axioms balancedSplit_of_coreSitesFit_2153
#print axioms balancedTerms_total_2153
#print axioms balancedTerms_total_2048
#print axioms balancedCore_peak_standard_2153
#print axioms balanced_core_side_by_side_2048
#print axioms ScratchFreeConfig.balancedCore_walk
#print axioms ScratchFreeConfig.balancedCore_reach
#print axioms ScratchFreeConfig.balancedTerm_standard
#print axioms ScratchFreeConfig.balancedMeasured_fact
#print axioms ScratchFreeConfig.balancedMeasured_peak
#print axioms ScratchFreeConfig.balancedStep_walk
#print axioms ScratchFreeConfig.balancedCoherent_peak
#print axioms balanced_measured_side_by_side_2048
#print axioms balanced_coherent_side_by_side_2048
#print axioms standardPolicy2Exact_admissible
#print axioms balancedRefTerms_exact_2048
#print axioms orderFindingPeakUSC_exact_2048
#print axioms orderFindingPeakU_exact_2048
#print axioms balancedReference_exact_2048
#print axioms poolNeed_exact_2048
#print axioms reserveNeed_exact_2348
#print axioms reserveNeed_exact_2154
#print axioms peakReserve_exact_2348
#print axioms peakReserve_exact_2154
#print axioms exact_terms
#print axioms reserveNeed_exact_sites
#print axioms sitePeak_exact_2049_2348
#print axioms sitePeak_exact_2348_2050
#print axioms sitePeak_exact_2050_2348
#print axioms sitePeak_exact_2049_2154
#print axioms sitePeak_exact_2154_2050
#print axioms sitePeak_exact_2050_2154
#print axioms coreSitesFit_exact_iff
#print axioms balancedTerms_total_exact
#print axioms balancedCore_peak_exact
#print axioms referenceReserves_exact
#print axioms fit2048_exact
#print axioms ScratchFreeConfig.balancedTerm_exact
#print axioms balanced_exact_side_by_side_2048
#print axioms balanced_exact_coherent_side_by_side_2048

end Hybrid
