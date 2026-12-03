import PolicyWidths
import PolicyReach
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals

/-!
# Site fit at the 2048-bit widths (adapter lemma 14 instances)

Every statement here is a theorem checked by the kernel (`decide +kernel` on ForShor's fuel
recursions `reserveBudgetD`, `peakReserveD`, `qftPeakD`, bridged by `poolNeed_eq_budget`,
`QubitCount.peakReserveD_eq`, `QubitCount.qftPeakD_eq`). Widths: data `d = 2048`, work
`w ∈ {2347, 2153}` (η = 2^-150, 2^-53), odd `N` (valuation `0`).

* `coreSitesFit_standard_iff`, `coreSitesFit_P₀_iff`: under `CorePools`, `CoreSitesFit` holds
  iff the pools have at least `(43008, 43007)` qubits for `standardLowerer` (both work widths)
  and `(1, 1)` for the empty-band `P₀Lowerer`. The bounds are the least ones.
* `canonicalPools_standard_2048`: the canonical pools of those sizes satisfy `CorePools` and
  `CoreSitesFit` on every such context whose reserves hold one more qubit on each side.
* `approxSitesFit_standard_iff`: the approximate-CT retained terms at the measured cutoffs
  (`t = 85` at `w = 2347`, `t = 38` at `w = 2153`) need `(1335, 1334)` and `(320, 320)`.
* `siteTerms_standard_2347/_2153`: the values of ForShor's live peak terms
  `Rec.peakReserve` / `Rec.qftPeak` at the widths of the per-site rows below. These are values of
  the functions only: the peak theorem (lemma 12) that would make them the core's peak is not proved.
-/

namespace Hybrid

open Shor ArithmeticAQFT QubitCount

/-! ## Size of the width lists (the decision is cheap) -/

theorem ctSplitWidths_length_2347 :
    (ctSplitWidths 2347).length = 2346 ∧ (ctSplitWidthsFast 2347).length = 22 := by
  decide +kernel

theorem coreSiteWidths_length :
    (coreSiteWidths 2048 2347 0).length = 42 ∧ (coreSiteWidths 2048 2153 0).length = 38 := by
  decide +kernel

/-! ## Least pool sizes -/

theorem poolNeed_standard_2347 :
    poolNeed standardLowerer (coreSiteWidths 2048 2347 0) = (43008, 43007) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_standard_2153 :
    poolNeed standardLowerer (coreSiteWidths 2048 2153 0) = (43008, 43007) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_P₀_2347 : poolNeed P₀Lowerer (coreSiteWidths 2048 2347 0) = (1, 1) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_P₀_2153 : poolNeed P₀Lowerer (coreSiteWidths 2048 2153 0) = (1, 1) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_standard_approx_2347 :
    poolNeed standardLowerer (approxSiteWidths 2048 2347 85 85 85) = (1335, 1334) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_standard_approx_2153 :
    poolNeed standardLowerer (approxSiteWidths 2048 2153 38 38 38) = (320, 320) := by
  rw [poolNeed_eq_budget]
  decide +kernel

/-- Width-only fit for `standardPolicy2` at exactly the least sizes, and failure one below on
either side (the gate can fail). -/
theorem widthFit_standard_2048 {w : ℕ} (hw : w = 2347 ∨ w = 2153) :
    WidthFit standardLowerer (coreSiteWidths 2048 w 0) 43008 43007 ∧
      ¬ WidthFit standardLowerer (coreSiteWidths 2048 w 0) 43007 43007 ∧
      ¬ WidthFit standardLowerer (coreSiteWidths 2048 w 0) 43008 43006 := by
  have h : poolNeed standardLowerer (coreSiteWidths 2048 w 0) = (43008, 43007) := by
    rcases hw with rfl | rfl
    · exact poolNeed_standard_2347
    · exact poolNeed_standard_2153
  simp only [widthFit_iff_poolNeed, h]
  omega

theorem widthFit_P₀_2048 {w : ℕ} (hw : w = 2347 ∨ w = 2153) :
    WidthFit P₀Lowerer (coreSiteWidths 2048 w 0) 1 1 ∧ ¬ WidthFit P₀Lowerer (coreSiteWidths 2048 w 0) 0 1 ∧
      ¬ WidthFit P₀Lowerer (coreSiteWidths 2048 w 0) 1 0 := by
  have h : poolNeed P₀Lowerer (coreSiteWidths 2048 w 0) = (1, 1) := by
    rcases hw with rfl | rfl
    · exact poolNeed_P₀_2347
    · exact poolNeed_P₀_2153
  simp only [widthFit_iff_poolNeed, h]
  omega

/-! ## Site fit on 2048-bit contexts -/

section Contexts
variable {ctx : ArithmeticContext} {pl : PolicyPools}

/-- The benchmark shape of a context: data width 2048, work width 2347 or 2153, odd `N`. -/
structure Bench2048 (ctx : ArithmeticContext) : Prop where
  data : ctx.data.width = 2048
  work : ctx.work.width = 2347 ∨ ctx.work.width = 2153
  odd : ctx.N % 2 = 1

private theorem Bench2048.sites (hb : Bench2048 ctx) :
    coreSiteWidths ctx.data.width ctx.work.width (valuation ctx) =
      coreSiteWidths 2048 ctx.work.width 0 := by
  rw [hb.data, valuation_eq_zero_of_odd ctx hb.odd]

private theorem Bench2048.work_pos (hb : Bench2048 ctx) : 0 < ctx.work.width := by
  rcases hb.work with h | h <;> omega

private theorem Bench2048.val_le (hb : Bench2048 ctx) : valuation ctx ≤ ctx.work.width := by
  rw [valuation_eq_zero_of_odd ctx hb.odd]
  exact Nat.zero_le _

/-- **`standardPolicy2` at 2048.** Under `CorePools`, the core's sites fit iff the pools hold at
least 43008 (data side) and 43007 (work side) qubits. -/
theorem coreSitesFit_standard_iff (hb : Bench2048 ctx) (hpl : CorePools ctx pl) :
    CoreSitesFit standardLowerer ctx pl ↔ 43008 ≤ regSize pl.X ∧ 43007 ≤ regSize pl.Z := by
  rw [coreSitesFit_iff_widthFit hpl hb.work_pos hb.val_le, hb.sites, widthFit_iff_poolNeed]
  rcases hb.work with h | h <;> rw [h]
  · rw [poolNeed_standard_2347]
  · rw [poolNeed_standard_2153]

/-- **`P₀` at 2048.** Under `CorePools`, the core's sites fit iff both pools are nonempty. -/
theorem coreSitesFit_P₀_iff (hb : Bench2048 ctx) (hpl : CorePools ctx pl) :
    CoreSitesFit P₀Lowerer ctx pl ↔ 1 ≤ regSize pl.X ∧ 1 ≤ regSize pl.Z := by
  rw [coreSitesFit_iff_widthFit hpl hb.work_pos hb.val_le, hb.sites, widthFit_iff_poolNeed]
  rcases hb.work with h | h <;> rw [h]
  · rw [poolNeed_P₀_2347]
  · rw [poolNeed_P₀_2153]

/-- **Canonical pools at 2048.** With room for the sign bit plus 43008 / 43007 qubits in
`data.reserve` / `work.reserve` (beyond the carry bit and Step-4 helper), the canonical pools
satisfy `CorePools` and `CoreSitesFit standardLowerer`. -/
theorem canonicalPools_standard_2048 (hb : Bench2048 ctx) (iso : FullControlIsolated ctx)
    (hx : 43009 ≤ ctx.data.capacity) (hz : 43008 ≤ ctx.work.capacity) :
    CorePools ctx (canonicalPools ctx 43008 43007) ∧
      CoreSitesFit standardLowerer ctx (canonicalPools ctx 43008 43007) := by
  refine canonicalPools_coreSitesFit ctx iso hb.work_pos hb.val_le hx hz ?_
  rw [hb.sites]
  exact (widthFit_standard_2048 hb.work).1

theorem canonicalPools_P₀_2048 (hb : Bench2048 ctx) (iso : FullControlIsolated ctx)
    (hx : 2 ≤ ctx.data.capacity) (hz : 2 ≤ ctx.work.capacity) :
    CorePools ctx (canonicalPools ctx 1 1) ∧ CoreSitesFit P₀Lowerer ctx (canonicalPools ctx 1 1) := by
  refine canonicalPools_coreSitesFit ctx iso hb.work_pos hb.val_le hx hz ?_
  rw [hb.sites]
  exact (widthFit_P₀_2048 hb.work).1

/-- **Approximate retained terms at 2048**, at the measured cutoffs. -/
theorem approxSitesFit_standard_iff (hb : Bench2048 ctx) (hpl : CorePools ctx pl) :
    (ctx.work.width = 2347 →
      (ApproxSitesFit standardLowerer ctx pl 85 85 85 ↔
        1335 ≤ regSize pl.X ∧ 1334 ≤ regSize pl.Z)) ∧
    (ctx.work.width = 2153 →
      (ApproxSitesFit standardLowerer ctx pl 38 38 38 ↔
        320 ≤ regSize pl.X ∧ 320 ≤ regSize pl.Z)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [approxSitesFit_iff_widthFit hpl, hb.data, h, widthFit_iff_poolNeed]
  · rw [poolNeed_standard_approx_2347]
  · rw [poolNeed_standard_approx_2153]

end Contexts

/-! ## Values of ForShor's live peak terms at the per-site widths

`siteTerms P d w v` lists, in the order of `hybridPhasePeaks`:
root R1 `2 + pp(d+1, w+1)`; C1/C5/C4c `qp(w)`; C2/C3b/C4a `qp(d+1)`; root R2 `2 + pp(w+1, d+2)`; C3a `qp(d+2)`;
P3 `2 + pp(2, d+2)`; P4a/b `2 + pp(w-v+1, d+2)`; P4c (`0` for `v = 0`); root R5 `2 + pp(d+2, w+1)`,
with `pp = Rec.peakReserve P` and `qp = Rec.qftPeak P`. Values only: that the core's peak is
`(d + w + 4) + max` of this list is lemma 12, not proved. -/
def siteTerms (P : ShorLoweringPolicy) (d w v : ℕ) : List ℕ :=
  [ 2 + Rec.peakReserve P (d + 1) (w + 1), Rec.qftPeak P w, Rec.qftPeak P (d + 1),
    2 + Rec.peakReserve P (w + 1) (d + 2), Rec.qftPeak P (d + 2),
    2 + Rec.peakReserve P 2 (d + 2), 2 + Rec.peakReserve P (w - v + 1) (d + 2),
    if 0 < v then 2 + Rec.peakReserve P (v + 1) (d + 2) else 0,
    2 + Rec.peakReserve P (d + 2) (w + 1) ]

/-- `siteTerms` for any reserve peak `need` (a lowerer's `F.peak.need`). -/
def siteTermsOf (need : ℕ → ℕ → ℕ) (d w v : ℕ) : List ℕ :=
  [ 2 + need (d + 1) (w + 1), Rec.qftPeakOf need w, Rec.qftPeakOf need (d + 1),
    2 + need (w + 1) (d + 2), Rec.qftPeakOf need (d + 2),
    2 + need 2 (d + 2), 2 + need (w - v + 1) (d + 2),
    if 0 < v then 2 + need (v + 1) (d + 2) else 0,
    2 + need (d + 2) (w + 1) ]

theorem siteTerms_eq_siteTermsOf (P : ShorLoweringPolicy) (d w v : ℕ) :
    siteTerms P d w v = siteTermsOf (Rec.peakReserve P) d w v := rfl

theorem siteTerms_standard_2347 :
    siteTerms standardPolicy2 2048 2347 0 = [1154, 238, 212, 1149, 205, 2, 1149, 0, 1149] := by
  rw [siteTerms, ← qftPeakD_eq, ← peakReserveD_eq]
  decide +kernel

theorem siteTerms_standard_2153 :
    siteTerms standardPolicy2 2048 2153 0 = [574, 240, 212, 567, 205, 2, 567, 0, 567] := by
  rw [siteTerms, ← qftPeakD_eq, ← peakReserveD_eq]
  decide +kernel

theorem siteTerms_P₀_2048 {w : ℕ} (hw : w = 2347 ∨ w = 2153) :
    siteTerms P₀ 2048 w 0 = [2, 2, 2, 2, 2, 2, 2, 0, 2] := by
  rcases hw with rfl | rfl <;>
  · rw [siteTerms, ← qftPeakD_eq, ← peakReserveD_eq]
    decide +kernel

/-- ForShor's eight baseline phase terms P1..P8 at the same widths with
`scratchW = 2 + (d + 1) + w` (the check value at `w = 2347`). -/
theorem baselineTerms_standard :
    Rec.modMulPhasePeaksWith standardPolicy2 (Rec.ppPeak standardPolicy2) 2048 0 2347 0 4398 0 =
        [1154, 238, 212, 1149, 3, 257, 6428, 1149] ∧
      Rec.modMulPhasePeaksWith standardPolicy2 (Rec.ppPeak standardPolicy2) 2048 0 2153 0 4204 0 =
        [574, 240, 212, 567, 3, 259, 6430, 567] := by
  simp only [Rec.modMulPhasePeaksWith, Rec.ppPeak, ← qftPeakD_eq, ← peakReserveD_eq]
  decide +kernel

/-! ## Cross-check at the N = 3 fixture: the width route agrees with `fixture_coreSitesFit` -/

set_option maxRecDepth 16384 in
theorem fixture_coreSitesFit_by_widths :
    CoreSitesFit ValidCoreChecks.lowerer ValidCoreChecks.ctx PolicyCoreFixture.pools :=
  (coreSitesFit_iff_widthFit PolicyCoreFixture.fixture_corePools (by decide +kernel)
    (by decide +kernel)).mpr (by decide +kernel)

#print axioms ctSplitWidths_length_2347
#print axioms coreSiteWidths_length
#print axioms poolNeed_standard_2347
#print axioms poolNeed_standard_2153
#print axioms poolNeed_P₀_2347
#print axioms poolNeed_P₀_2153
#print axioms poolNeed_standard_approx_2347
#print axioms poolNeed_standard_approx_2153
#print axioms widthFit_standard_2048
#print axioms widthFit_P₀_2048
#print axioms coreSitesFit_standard_iff
#print axioms coreSitesFit_P₀_iff
#print axioms canonicalPools_standard_2048
#print axioms canonicalPools_P₀_2048
#print axioms approxSitesFit_standard_iff
#print axioms siteTerms_standard_2347
#print axioms siteTerms_standard_2153
#print axioms siteTerms_P₀_2048
#print axioms baselineTerms_standard
#print axioms fixture_coreSitesFit_by_widths

end Hybrid
