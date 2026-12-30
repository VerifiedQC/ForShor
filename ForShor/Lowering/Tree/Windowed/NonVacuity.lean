import ForShor.Lowering.Tree.Windowed.Closed
import ForShor.Lowering.Tree.Windowed.Catalog
import ForShor.Lowering.Tree.Windowed.UserSite
import ForShor.Lowering.Tree.Windowed.Lookup
import ForShor.Lowering.Tree.RotationDirect
import ForShor.Lowering.Tree.ModMulInPlace
import ForShor.Extensions.VE2.ParticipantPrice

/-!
# Concrete witnesses for the windowed closed form, peak, user sites, lookup, direct rotation, and in-place modmul

Kept out of `Closed.lean` and the validator modules so that the witnesses never enter their
theorem lists. Covers concrete witnesses at `n = 128`, `n = 2048`, and `n = 16384`, plus negative
controls.
-/

namespace ForShor.Lowering.Tree.Windowed.NonVacuity

open Shor.VE2.TCount
open Shor.VE2.Native
open Shor.VE2.Native.LayoutNV
open ForShor.Lowering.Tree
open ForShor.Lowering.Tree.Windowed

/-! ## A user U2 price on the installed 25-first layout -/

/-- The source tariff with a replaced U2 charge. -/
def userU2Price : SitePrice := { sourceSitePrice with t2 := 86235780 }

theorem userU2Price_sites :
    userU2Price.t1 + userU2Price.t2 + userU2Price.t5 = 18381624 + 86235780 + 18382260 := rfl

set_option maxRecDepth 100000 in
theorem user_schedule :
    pricedScheduleT shortFirst (fun _ => userU2Price) =
      1764725248 + 157 * (userU2Price.t1 + userU2Price.t2 + userU2Price.t5) := by
  simp only [pricedScheduleT_shortFirst, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul]

theorem user_schedule_value :
    pricedScheduleT shortFirst (fun _ => userU2Price) = 21075672496 := by
  rw [user_schedule, userU2Price_sites]

theorem user_schedule_ne_source :
    pricedScheduleT shortFirst (fun _ => userU2Price) ≠ 7950409068 := by
  rw [user_schedule_value]; decide

set_option maxRecDepth 100000 in
/-- On the installed 25-first layout, the user U2 price gives the run T
`1764725248 + 157·(t1 + t2 + t5)`, and the meter separates it from the source run
T `7950409068`. -/
theorem user_installed_run :
    ∃ R : RunLayout, R.FixedHardware ∧ R.sched = shortFirst ∧
      (runPriced R (fun _ => userU2Price)).tcount =
        1764725248 + 157 * (userU2Price.t1 + userU2Price.t2 + userU2Price.t5) ∧
      (runPriced R (fun _ => userU2Price)).tcount ≠ 7950409068 := by
  obtain ⟨_, _, R, _, _, _, hw, hs, _⟩ := shortFirst_real_sites
  have fits : FitsWindows R.sched := by rw [hs]; exact shortFirst_fits
  refine ⟨R, hw, hs, ?_, ?_⟩
  · rw [runPriced_tcount_of_fits R hw _ fits, hs, user_schedule]
  · rw [← runPriced_source_shortFirst R hw hs]
    apply meter_tcount_ne_of_siteT_sum_ne
    rw [hs, shortFirst_length]
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    decide

/-! ## Width dependence at `n = 128`, `n = 2048`, and `n = 16384` -/

theorem lookupT_n_128 : lookupT_n 128 swapBits 16 = 132088 := by decide +kernel
theorem lookupT_n_2048_16 : lookupT_n 2048 swapBits 16 = 2082808 := by decide +kernel
theorem lookupT_n_16384 : lookupT_n 16384 swapBits 16 = 16648184 := by decide +kernel

theorem readoutT_n_128 : readoutT_n 128 = 718490 := by decide +kernel
theorem readoutT_n_16384 : readoutT_n 16384 = 97246618 := by decide +kernel

theorem pricedWindowT_n_128 (u4 : ℕ) :
    pricedWindowT_n 128 u4 16 sourceSitePrice = 39601444 + u4 := by
  have h : nativeWindowPrice_n 128 0 16 = 202184 := by decide +kernel
  rw [pricedWindowT_n_eq_native, nativeWindowPrice_n_u4, h]
  simp only [sourceSitePrice, RunLayout.siteT1, RunLayout.siteT2, RunLayout.siteT5]
  omega

theorem pricedWindowT_n_16384 (u4 : ℕ) :
    pricedWindowT_n 16384 u4 16 sourceSitePrice = 63790372 + u4 := by
  have h : nativeWindowPrice_n 16384 0 16 = 24391112 := by decide +kernel
  rw [pricedWindowT_n_eq_native, nativeWindowPrice_n_u4, h]
  simp only [sourceSitePrice, RunLayout.siteT1, RunLayout.siteT2, RunLayout.siteT5]
  omega

theorem pricedWindowT_n_2048_16 (u4 : ℕ) :
    pricedWindowT_n 2048 u4 16 sourceSitePrice = 42458404 + u4 := by
  have h : nativeWindowPrice_n 2048 0 16 = 3059144 := by decide +kernel
  rw [pricedWindowT_n_eq_native, nativeWindowPrice_n_u4, h]
  simp only [sourceSitePrice, RunLayout.siteT1, RunLayout.siteT2, RunLayout.siteT5]
  omega

/-- `n = 128`: 16 windows of 16 bits cover the 256 exponent bits. -/
theorem pricedScheduleT_n_128 (u4 : ℕ) :
    pricedScheduleT_n 128 u4 (List.replicate 16 16) (fun _ => sourceSitePrice) =
      634349428 + 16 * u4 := by
  rw [pricedScheduleT_n_replicate, pricedWindowT_n_128, readoutT_n_128, catalystT_eq]
  omega

/-- `n = 16384`: 2048 windows of 16 bits cover the 32768 exponent bits. -/
theorem pricedScheduleT_n_16384 (u4 : ℕ) :
    pricedScheduleT_n 16384 u4 (List.replicate 2048 16) (fun _ => sourceSitePrice) =
      130739936308 + 2048 * u4 := by
  rw [pricedScheduleT_n_replicate, pricedWindowT_n_16384, readoutT_n_16384, catalystT_eq]
  omega

/-- The same schedule and prices at three widths give three different run T. -/
theorem pricedScheduleT_n_depends_on_n (u4 : ℕ) :
    pricedScheduleT_n 128 u4 (List.replicate 16 16) (fun _ => sourceSitePrice) ≠
        pricedScheduleT_n 2048 u4 (List.replicate 16 16) (fun _ => sourceSitePrice) ∧
      pricedScheduleT_n 16384 u4 (List.replicate 16 16) (fun _ => sourceSitePrice) ≠
        pricedScheduleT_n 2048 u4 (List.replicate 16 16) (fun _ => sourceSitePrice) := by
  simp only [pricedScheduleT_n_replicate, pricedWindowT_n_128, pricedWindowT_n_16384,
    pricedWindowT_n_2048_16, readoutT_n_128, readoutT_n_16384, readoutT_n_2048, catalystT_eq]
  omega

/-- The width-`n` schedule at `n = 2048` reproduces the live 25-first source price. -/
theorem pricedScheduleT_n_2048_source :
    pricedScheduleT_n 2048 u4NativeT shortFirst (fun _ => sourceSitePrice) = 7950409068 := by
  rw [pricedScheduleT_n_2048]; exact meter_pricedScheduleT_source

/-! ## Concrete witnesses for Peak, Trim, UserSite, Lookup, RotationDirect, and ModMulInPlace at `n = 128, 2048, 16384` -/

theorem nv_base_n_128_2048_16384 :
    base_n 128 swapBits = 33144 ∧
    base_n 2048 swapBits = 528504 ∧
    base_n 16384 swapBits = 4227192 := by decide +kernel

theorem nv_site_dims_128_2048_16384 :
    siteDimsU1 128 = (128, 128, 186) ∧
    siteDimsU2 128 = (186, 129) ∧
    siteDimsU5 128 = (129, 128, 186) ∧
    siteDimsU1 2048 = (2048, 2048, 2106) ∧
    siteDimsU2 2048 = (2106, 2049) ∧
    siteDimsU5 2048 = (2049, 2048, 2106) ∧
    siteDimsU1 16384 = (16384, 16384, 16442) ∧
    siteDimsU2 16384 = (16442, 16385) ∧
    siteDimsU5 16384 = (16385, 16384, 16442) := by decide

theorem nv_trim_witnesses :
    windowsPerStep 2050 8 = 257 ∧
    trimDeltaT 6 = 32 ∧
    2 * windowsPerStep 2050 8 * trimDeltaT 6 = 16448 ∧
    windowsPerStep 128 16 = 8 ∧
    windowsPerStep 16384 16 = 1024 := by decide

theorem nv_lookup_witnesses :
    mergedUnaryAnds 4 = 14 ∧
    mergedCoherentAnds 4 = 28 ∧
    mergedUnaryAnds 8 = 254 ∧
    mergedCoherentAnds 8 = 508 ∧
    mergedMeasuredFixupAnds 27 = 24572 ∧
    rollingAnfMand 4 = 11 ∧
    anfBennettT (rollingAnfMand 4) = 88 ∧
    anfMeasuredT (rollingAnfMand 4) = 44 ∧
    rollingAnfMand 8 = 247 ∧
    rollingAnfMand 12 = 4083 ∧
    rollingAnfMand 16 = 65519 ∧
    bilinearAnfMand 4 4 ((2 ^ 4 - 1) * (2 ^ 4 - 1)) = rollingAnfMand 8 ∧
    packedZeroTailMand 12 6 = rollingAnfMand 6 := by decide

theorem nv_modmul_inplace_128_2048_16384 :
    ipModMulAdmissible 128 128 7 15 .beauregardPair 0 true ∧
    ipModMulAdmissible 2048 2048 7 15 .dialogExact 0 true ∧
    ipModMulAdmissible 16384 16384 7 15 .dialogApprox (1 / 1000) true ∧
    ¬ ipModMulAdmissible 2048 2048 6 15 .beauregardPair 0 true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, rfl, by decide, by decide, by decide, rfl, fun h => by cases h⟩
  · refine ⟨by decide, rfl, by decide, by decide, by decide, rfl, fun h => by cases h⟩
  · refine ⟨by decide, rfl, by decide, by decide, by decide, rfl, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · intro h; have hcop := h.2.2.2.2.1; revert hcop; decide

end ForShor.Lowering.Tree.Windowed.NonVacuity
