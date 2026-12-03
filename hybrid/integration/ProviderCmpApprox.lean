import Provider2048
import Numerals2048Shared
import ComparatorApproxCore

/-!
# Approximate comparator members in the site provider

The comparator approximation (`Hybrid/ComparatorApprox.lean`, `integration/ComparatorApproxCore.lean`) proved that
approximate transforms at four of the comparator's five transform calls keep the comparator within
`4 εW + 2 εD` (Step 3) and `4 εA + 2 εM + 2 εL` (Step 4) of the exact one on the code.
The site provider (`SiteProvider`) left the comparator stages as `GateErrorOn` hypotheses `ε3`, `ε4` of
`SiteProvider.coreFor_error_stacked`. This file connects the two.

## Shapes

* `step3With_eq_step3G`, `streamedComparatorWith_eq_G`: the parameterised comparators **are** the
  two-slot constructions with the site slot equal to the transform middle (`rfl`).

## The stage errors over a provider

* `step3G_error`, `streamedComparatorG_error`: the hybrid argument of `Hybrid/ComparatorApprox.lean` (its public
  `fourierTranslate_error`, `ccu_error`, `splitActions_error`, `Keeps` API) re-run for the two-slot
  constructions, with its `MiddleExact` replaced by exactly the laws (`ScaledLaw`, `SiteLaw`) of
  the calls. Needed because the balanced provider's Step 4 product slot (the balanced middle) is
  not the middle of its transforms, so the single-middle theorems of `Hybrid/ComparatorApprox.lean` do not apply to it verbatim.
* `SiteProvider.stage3_withCmp_error`, `SiteProvider.stage4_withCmp_error`: for **every** exact
  provider, the `ε3`/`ε4` hypotheses of `coreFor_error_stacked` from per-member errors:
  `ε3 = 4 εW + 2 εD`, `ε4 = 4 εA + 2·0 + 2 εL` (the scaled `a = −M` member `cmpScaled` is kept exact
  by `withCmp`).
* `SiteProvider.stage3_leadingCmp_error`, `SiteProvider.stage4_leadingCmp_error`: the members
  replaced by the leading-bit transforms `approxCTWith (policyMiddle L pl) t` (retained terms the
  policy's products), for any exact provider whose comparator members are the policy transforms
  (`PolicyCmp`: the policy and the balanced providers). Premises: `CoreSitesFit` and
  `CmpApproxSitesFit`.
* `policyStage3_error_L3`, `policyStage4_error_L3`: for the policy provider the same bounds come
  **literally from the comparator approximation's theorems** (`approxStep3With_error_on`, `approxStep4With_error_on`, i.e.
  `ComparatorApprox.step3With_error` / `streamedComparatorWith_error` at `fitMiddle`).

No code mismatch arises: those theorems are stated on `retainedCode pl.code`, the code of
`coreFor_error_stacked`, so `seq_on` on the one code suffices (no stage codes / `seq_on'`).

## The approximate-comparator core through the provider

* `approxCmpCoreWith_eq_provider`: `approxCmpCoreWith … = ((policyProvider L pl r).withQFT (approxCTWith pm
  t1) (approxCTWith pm t2) (approxCTWith pm t5) |>.withCmp (approxCTWith pm tW) … (approxCTWith pm
  tL)).core …` (the only non-`rfl` step: `Step3.wide s = wideOf ctx`).
* `approxCmpCoreWith_error_exact'`: `approxCmpCoreWith_error_exact`, same statement and premises,
  from `coreFor_error_stacked`.

## The fully stacked instance

`cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL`: the balanced-aware core, ApproxQFT's lowered
leading-bit transform in the `work` family (ApproxQFT's leading-bit QFT is an allowed
`work`/`data` QFT choice; the policy still dictates every phase product outside it), the hybrid's
approximate CT in the `data` family, and the four approximable comparator members leading-bit with
the policy's products (`a = −M` exact).

* `cmpStackedCore_error`: against `cfg.idealGate`, error `stepErr K η + (ctBound w t1 + 2 ctBound (d+1) t2 +
  ctBound w t5 + cmpAllowance ctx tW tD tA tL)` (work + data + comparator families).
* `cmpStackedLowCore` (`_gate`, `_err`): the same core as a `LowCore` (`lowRounds_dist_of_specs` consumes it unchanged).
* `cmpStackedCore_peak`: the provider's generic peak, `|hybridBase| + (cmpStackedTerms …).total`, with
  comparator-member walk terms `approxQftPeak L t` at each member's width (`cmpStacked_walks`).

## 2048 values (`standardLowerer`, odd `N`, `d = 2048`)

* `cmpApproxSitesFit_standard_iff` (lemma-14-style width reduction `cmpApproxSitesFit_iff_widthFit`):
  `CmpApproxSitesFit` at cutoffs `85` (`w = 2347`) needs pools `(1335, 1334)`, at `38` (`w = 2153`)
  `(320, 320)`; implied by `CoreSitesFit` (`cmpApproxSitesFit_of_coreSitesFit_2048`).
* `cmpAllowance_2347`, `cmpAllowance_2153`: `cmpAllowance` at all-`85` / all-`38` cutoffs is
  `4 ctBound 2050 t + 6 ctBound 2049 t + 2 ctBound w t`, in `(0, 2^-73]` / `(0, 2^-25]`; with the
  `work`/`data` terms at the same cutoffs the stacked allowance is `≤ 2^-73` / `≤ 2^-25`
  (kernel `decide` on a fuel form of `ctTail`, `ctTail_eq_fuel`).
* `cmpStackedCore_peak_standard_2347`: `4399 + 558`; `cmpStackedCore_peak_standard_2153`: `4205 + 358`
  (balanced roots/Step 4 products `2 + Rec.sitePeak`: 558 / 358 dominate every transform term;
  comparator members `approxQftPeak` 149, 149, 149, 156 / 112, 112, 112, 110).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The parameterised comparators are the two-slot constructions -/

theorem step3With_eq_step3G (m : Middle) {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ) (Fw Fd : LowGate) :
    ComparatorApprox.step3With m layout N Fw Fd = Step3.step3G m layout N Fw Fd := rfl

theorem streamedComparatorWith_eq_G (m : Middle) (l : Layout) (M : ℕ) (Fz Fa F1 : LowGate) :
    ComparatorApprox.streamedComparatorWith m l M Fz Fa F1 = streamedComparatorG m l M Fz Fa F1 :=
  rfl

/-! ## Code-keeping from the laws -/

section Laws
variable {code : Model.ModelBasis → Prop}

/-- A slot with the `a = 1` law keeps every outside-stable code, forward and adjoint. -/
theorem keeps_of_qftLaw {T : LowGate} {r : Reg} (hT : ScaledLaw Model.qs code T 1 r)
    (hout : OutsideStable r.qubits code) :
    ComparatorApprox.Keeps (retainedCode code) T ∧
      ComparatorApprox.Keeps (retainedCode code) T.adj := by
  have c := ctOn_of_law (ExtReg.ofReg r) hT (fun _ h => h) hout
  exact ⟨fun ψ hψ => c.preserves hψ, fun ψ hψ => c.adj_preserves hψ⟩

/-- A slot with the scaled law (any `a`) keeps a write-stable code. -/
theorem keeps_of_scaledLaw {T : LowGate} {a : ℤ} {r : Reg} (hT : ScaledLaw Model.qs code T a r)
    (hst : WriteStable r code) : ComparatorApprox.Keeps (retainedCode code) T :=
  ComparatorApprox.keeps_of_ket fun b hb => by
    change LowerGateClass.evalL (qs := Model.qs) T (Model.qs.ket b) ∈ _
    rw [hT b hb]
    unfold fourierKet
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro y _
    apply Submodule.smul_mem
    exact ComparatorApprox.ket_mem (hst r (fun _ h => h) y.val b y.isLt hb)

/-- A product slot with the site law keeps the code. -/
theorem keeps_of_siteLaw {site : Middle} {x z : Reg} (h : SiteLaw Model.qs code site x z)
    (θ : Angle) : ComparatorApprox.Keeps (retainedCode code) (site x z θ) :=
  ComparatorApprox.keeps_of_diag fun b hb => ⟨_, h θ b hb⟩

end Laws

/-! ## The hybrid argument for the two-slot comparators -/

section TwoSlotError
variable {code : Model.ModelBasis → Prop}

/-- **Step 3 with approximate transforms, two-slot form.** With the `wide` transform within `εW`
and the `data` transform within `εD` of law-abiding exact transforms, the two-slot Step 3 is within
`4 εW + 2 εD` of the exact one on the code (`step3With_error` with `MiddleExact` replaced by the
laws of the calls). -/
theorem step3G_error (site : Middle) {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ) (hN : N < ASize data)
    {Fw' Fw Fd' Fd : LowGate} {εw εd : ℚ}
    (hTw : ScaledLaw Model.qs code Fw 1 (Step3.wide layout)) (hTd : ScaledLaw Model.qs code Fd 1 data)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data)
    (wideOut : OutsideStable (Step3.wide layout).qubits code)
    (dataOut : OutsideStable data.qubits code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (hw : GateErrorOn (retainedCode code) Fw' Fw εw)
    (hd : GateErrorOn (retainedCode code) Fd' Fd εd) :
    GateErrorOn (retainedCode code) (Step3.step3G site layout N Fw' Fd')
      (Step3.step3G site layout N Fw Fd) (4 * εw + 2 * εd) := by
  obtain ⟨kW, kWa⟩ := keeps_of_qftLaw hTw wideOut
  obtain ⟨kD, kDa⟩ := keeps_of_qftLaw hTd dataOut
  have stable := ComparatorApprox.writeStable_of_outside wideOut
  have kA : ComparatorApprox.Keeps (retainedCode code)
      (constantTranslationG (Step3.wide layout) (-(N : ℤ)) Fw) :=
    kW.seq ((ComparatorApprox.keeps_phaseGradient _ _).seq kWa)
  have kCmp : ComparatorApprox.Keeps (retainedCode code) (Step3.comparisonG layout N Fw) :=
    ComparatorApprox.keeps_of_ket fun b hb => by
      change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ _
      rw [Step3.comparisonG_basis code layout hTw N hN stable flagStable b hb]
      exact ComparatorApprox.ket_mem (flagStable _ _ hb)
  have kPre : ComparatorApprox.Keeps (retainedCode code)
      (LowGate.CNOT helper flag ;; computeCopyUncompute
        (constantTranslationG (Step3.wide layout) (-(N : ℤ)) Fw) (LowGate.CNOT helper flag)) := by
    intro ψ hψ
    have h := ComparatorApprox.keeps_X_adj flagStable _ (kCmp ψ hψ)
    have e : evalLowCLM (LowGate.X flag).adj (evalLowCLM (Step3.comparisonG layout N Fw) ψ) =
        evalLowCLM (LowGate.CNOT helper flag ;; computeCopyUncompute
          (constantTranslationG (Step3.wide layout) (-(N : ℤ)) Fw) (LowGate.CNOT helper flag)) ψ :=
      evalLow_adj_left (LowGate.X flag) _
    rw [e] at h
    exact h
  have kT : ComparatorApprox.Keeps (retainedCode code)
      (scaledTranslationG site (-(N : ℤ)) (qubitReg flag) data Fd) :=
    kD.seq ((keeps_of_siteLaw hsite _).seq kDa)
  have hA := ComparatorApprox.fourierTranslate_error hw kW kA
  have hC := ComparatorApprox.ccu_error hA kA (ComparatorApprox.keeps_CNOT flagStable) kPre
  have hX := hC.seq_on (GateErrorOn.refl _ (LowGate.X flag)) kPre
  have hT := ComparatorApprox.fourierTranslate_error hd kD kT
  have h := hX.seq_on hT kCmp
  exact h.le (le_of_eq (by ring))

/-- **Step 4 with approximate transforms, two-slot form.** With the `accum` transform within `εA`,
the `a = −M` `lowWork` transform within `εM` and the `a = 1` `lowWork` transform within `εL` of
law-abiding exact transforms, the two-slot streamed comparator is within `4 εA + 2 εM + 2 εL` of
the exact one on the code (`streamedComparatorWith_error`, laws in place of `MiddleExact`). -/
theorem streamedComparatorG_error (site : Middle) (l : Layout) {N M : ℕ}
    (ad : StreamAdmission l N M) {Fz' Fz Fa' Fa F1' F1 : LowGate} {εz εa ε1 : ℚ}
    (laws : StreamLaws site code l M Fz Fa F1)
    (lowOut : OutsideStable l.lowWork.qubits code) (accumOut : OutsideStable l.accum.qubits code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (hz : GateErrorOn (retainedCode code) Fz' Fz εz)
    (ha : GateErrorOn (retainedCode code) Fa' Fa εa)
    (h1 : GateErrorOn (retainedCode code) F1' F1 ε1) :
    GateErrorOn (retainedCode code) (streamedComparatorG site l M Fz' Fa' F1')
      (streamedComparatorG site l M Fz Fa F1) (4 * εz + 2 * εa + 2 * ε1) := by
  obtain ⟨kZ, kZa⟩ := keeps_of_qftLaw laws.accum accumOut
  obtain ⟨-, k1a⟩ := keeps_of_qftLaw laws.low lowOut
  have kA := keeps_of_scaledLaw laws.lowM (ComparatorApprox.writeStable_of_outside lowOut)
  have hL : GateErrorOn (retainedCode code) (fourierMulG Fa' F1') (fourierMulG Fa F1) (εa + ε1) :=
    ha.seq_on (h1.adjoint_on k1a) kA
  have kL : ComparatorApprox.Keeps (retainedCode code) (fourierMulG Fa F1) := kA.seq k1a
  have kx := keeps_of_siteLaw laws.siteLow
  have hb : GateErrorOn (retainedCode code) (streamBodyG site l M Fz' Fa' F1')
        (streamBodyG site l M Fz Fa F1) (2 * εz + εa + ε1) ∧
      ComparatorApprox.Keeps (retainedCode code) (streamBodyG site l M Fz Fa F1) := by
    unfold streamBodyG splitTransferWithHighG
    split_ifs with h0
    · have hout : ComparatorApprox.Keeps (retainedCode code)
          (splitTransferG site (-(M : ℤ)) l.lowWork l.accum Fz Fa F1) :=
        kZ.seq ((kx _).seq (kL.seq ((kx _).seq kZa)))
      exact ⟨(ComparatorApprox.splitActions_error hz kZ (kx _) hL kL hout).le
        (le_of_eq (by ring)), hout⟩
    · have kh := keeps_of_siteLaw (laws.siteHigh h0)
      have hout : ComparatorApprox.Keeps (retainedCode code)
          (splitTransferRegionG site (-(M : ℤ)) l.lowWork l.highWork l.accum Fz Fa F1) :=
        kZ.seq (((kh _).seq (kx _)).seq (kL.seq ((kx _).seq kZa)))
      exact ⟨(ComparatorApprox.splitActions_error hz kZ ((kh _).seq (kx _)) hL kL hout).le
        (le_of_eq (by ring)), hout⟩
  have kS : ComparatorApprox.Keeps (retainedCode code) (streamedComparatorG site l M Fz Fa F1) :=
    ComparatorApprox.keeps_of_ket fun b hb => by
      change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ _
      rw [streamedComparatorG_basis laws ad (ComparatorApprox.writeStable_of_outside lowOut)
        (ComparatorApprox.writeStable_of_outside accumOut) flagStable b hb]
      exact ComparatorApprox.ket_mem (flagStable _ _ hb)
  have hc := ComparatorApprox.ccu_error hb.1 hb.2 (ComparatorApprox.keeps_maskedCopy l flagStable) kS
  exact hc.le (le_of_eq (by ring))

end TwoSlotError

/-! ## The `ε3`, `ε4` hypotheses of `withCmp` over any exact provider -/

theorem CorePools.not_wideOf {ctx : ArithmeticContext} {pl : PolicyPools} (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (wideOf ctx).qubits := by
  intro q hq hw
  rcases mem_wideOf hw with hw | hw
  · exact h.not_dataCarry q hq hw
  · exact (h.2.2 q hq).2.2.1 hw

namespace SiteProvider

section Stages
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **`ε3` from the members.** Replacing the `wide` and `dataCarry` members of an exact provider by
slots within `εW`, `εD` of the provider's own members moves Step 3 by at most `4 εW + 2 εD`. -/
theorem stage3_withCmp_error (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag)
    (hN : ctx.N < ASize (dataCarry ctx)) (fz f1 : QFTSlot) {fw fd : QFTSlot} {εw εd : ℚ}
    (hw : GateErrorOn (retainedCode pl.code) (fw (wideOf ctx)) (S.cmpWide (wideOf ctx)) εw)
    (hd : GateErrorOn (retainedCode pl.code) (fd (dataCarry ctx)) (S.cmpCarry (dataCarry ctx)) εd) :
    GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage3 ctx s) (S.stage3 ctx s)
      (4 * εw + 2 * εd) := by
  have hTw : ScaledLaw Model.qs pl.code (S.cmpWide (Step3.wide s)) 1 (Step3.wide s) := by
    rw [wide_eq_wideOf ctx s]
    exact hS.cmpWide
  have hw' : GateErrorOn (retainedCode pl.code) (fw (Step3.wide s)) (S.cmpWide (Step3.wide s)) εw := by
    rw [wide_eq_wideOf ctx s]
    exact hw
  exact step3G_error S.site3 s ctx.N hN hTw hS.cmpCarry hS.site3
    (pl.code_outside (hpl.not_wide s)) (pl.code_outside hpl.not_dataCarry)
    (poolCode_update pl hpl.ne_flag) hw' hd

/-- **`ε4` from the members.** Replacing the `accum` and `a = 1` `lowWork` members of an exact
provider by slots within `εA`, `εL` of its own members moves Step 4 by at most
`4 εA + 2·0 + 2 εL` (`withCmp` keeps the `a = −M` member, error `0`). -/
theorem stage4_withCmp_error (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) (fw fd : QFTSlot) {fz f1 : QFTSlot}
    {εz ε1 : ℚ}
    (hz : GateErrorOn (retainedCode pl.code) (fz (coreLayout ctx).accum)
      (S.cmpAccum (coreLayout ctx).accum) εz)
    (h1 : GateErrorOn (retainedCode pl.code) (f1 (coreLayout ctx).lowWork)
      (S.cmpLow (coreLayout ctx).lowWork) ε1) :
    GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 ctx) (S.stage4 ctx)
      (4 * εz + 2 * 0 + 2 * ε1) :=
  streamedComparatorG_error S.site4 (coreLayout ctx) ad
    ⟨hS.cmpAccum, hS.cmpLowM, hS.cmpLow, hS.site4Low, hS.site4High⟩
    (pl.code_outside hpl.not_lowWork) (pl.code_outside hpl.not_accum)
    (poolCode_update pl hpl.ne_flag) hz (GateErrorOn.refl _ _) h1

end Stages

/-! ### Leading-bit members with the policy's products -/

/-- The four approximable comparator members of `S` are the policy's exact transforms. -/
def PolicyCmp (S : SiteProvider) (L : PhaseProductLowerer) (pl : PolicyPools) : Prop :=
  S.cmpWide = scaledCT (policyMiddle L pl) 1 ∧ S.cmpCarry = scaledCT (policyMiddle L pl) 1 ∧
    S.cmpAccum = scaledCT (policyMiddle L pl) 1 ∧ S.cmpLow = scaledCT (policyMiddle L pl) 1

theorem PolicyCmp.withQFT {S : SiteProvider} {L : PhaseProductLowerer} {pl : PolicyPools}
    (h : S.PolicyCmp L pl) (q1 q2 q5 : QFTSlot) : (S.withQFT q1 q2 q5).PolicyCmp L pl := h

end SiteProvider

theorem policyProvider_policyCmp (L : PhaseProductLowerer) (pl : PolicyPools) {ctx : ArithmeticContext}
    (r : PolicyPhases L ctx pl) : (policyProvider L pl r).PolicyCmp L pl :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem balancedProvider_policyCmp (L : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)
    {ctx : ArithmeticContext} (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).PolicyCmp L pl :=
  ⟨rfl, rfl, rfl, rfl⟩

namespace CmpApproxSitesFit

variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools} {tW tD tA tL : ℕ}
  (h : CmpApproxSitesFit L ctx pl tW tD tA tL)
include h

theorem wide : ∀ p ∈ approxSplits tW (wideOf ctx), PoolFit L pl p.1 p.2 :=
  fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))

theorem carry : ∀ p ∈ approxSplits tD (dataCarry ctx), PoolFit L pl p.1 p.2 :=
  fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))

theorem accum : ∀ p ∈ approxSplits tA (coreLayout ctx).accum, PoolFit L pl p.1 p.2 :=
  fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp))

theorem low : ∀ p ∈ approxSplits tL (coreLayout ctx).lowWork, PoolFit L pl p.1 p.2 :=
  fun p hp => h p (List.mem_append_right _ hp)

end CmpApproxSitesFit

private theorem disjoint_of_off' {pl : PolicyPools} {r : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits) :
    r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
  fun q hr hp => h q hp hr

namespace SiteProvider

section Leading
variable {L : PhaseProductLowerer} {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **`ε3` for leading-bit members** (cutoffs `tW`, `tD`, retained terms the policy's products):
`4 ctBound (d+2) tW + 2 ctBound (d+1) tD`. -/
theorem stage3_leadingCmp_error (hP : L.policy.Admissible) (hS : S.Exact ctx pl) (hc : S.PolicyCmp L pl)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) {tW tD tA tL : ℕ}
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag)
    (hN : ctx.N < ASize (dataCarry ctx)) :
    GateErrorOn (retainedCode pl.code)
      ((S.withCmp (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL)).stage3 ctx s)
      (S.stage3 ctx s)
      (4 * ctBound (regSize (wideOf ctx)) tW + 2 * ctBound (regSize (dataCarry ctx)) tD) := by
  obtain ⟨cW, cD, -, -⟩ := hc
  refine stage3_withCmp_error hS hpl s hN _ _ ?_ ?_
  · rw [cW]
    exact approxCTWith_error_on L hP pl tW _ (disjoint_of_off' hpl.not_wideOf) hcfit.wide
      hfit.ct_wide
  · rw [cD]
    exact approxCTWith_error_on L hP pl tD _ (disjoint_of_off' hpl.not_dataCarry) hcfit.carry
      hfit.ct_carry

/-- **`ε4` for leading-bit members** (cutoffs `tA`, `tL`; `a = −M` exact):
`4 ctBound (d+1) tA + 2·0 + 2 ctBound (w−v) tL`. -/
theorem stage4_leadingCmp_error (hP : L.policy.Admissible) (hS : S.Exact ctx pl) (hc : S.PolicyCmp L pl)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) {tW tD tA tL : ℕ}
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL)
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) :
    GateErrorOn (retainedCode pl.code)
      ((S.withCmp (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL)).stage4 ctx)
      (S.stage4 ctx)
      (4 * ctBound (regSize (coreLayout ctx).accum) tA + 2 * 0 +
        2 * ctBound (regSize (coreLayout ctx).lowWork) tL) := by
  obtain ⟨-, -, cA, cL⟩ := hc
  refine stage4_withCmp_error hS hpl ad _ _ ?_ ?_
  · rw [cA]
    exact approxCTWith_error_on L hP pl tA _ (disjoint_of_off' hpl.not_accum) hcfit.accum
      hfit.ct_accum
  · rw [cL]
    exact approxCTWith_error_on L hP pl tL _ (disjoint_of_off' hpl.not_lowWork) hcfit.low
      hfit.ct_low

end Leading

end SiteProvider

/-! ## The policy provider: the stage errors literally from the comparator approximation's theorems -/

section PolicyL3
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

theorem approxStep3With_eq_stage3 (L : PhaseProductLowerer) (pl : PolicyPools)
    (ctx : ArithmeticContext) (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag)
    (r : PolicyPhases L ctx pl) (tW tD : ℕ) (fz f1 : QFTSlot) :
    approxStep3With ctx s (policyMiddle L pl) tW tD =
      ((policyProvider L pl r).withCmp (approxCTWith (policyMiddle L pl) tW)
        (approxCTWith (policyMiddle L pl) tD) fz f1).stage3 ctx s := by
  change _ = Step3.step3G (policyMiddle L pl) s ctx.N
    (approxCTWith (policyMiddle L pl) tW (Step3.wide s)) (approxCTWith (policyMiddle L pl) tD (dataCarry ctx))
  rw [wide_eq_wideOf ctx s]
  rfl

theorem approxStep4With_eq_stage4 (L : PhaseProductLowerer) (pl : PolicyPools)
    (ctx : ArithmeticContext) (r : PolicyPhases L ctx pl) (tA tL : ℕ) (fw fd : QFTSlot) :
    approxStep4With ctx (policyMiddle L pl) tA tL =
      ((policyProvider L pl r).withCmp fw fd (approxCTWith (policyMiddle L pl) tA)
        (approxCTWith (policyMiddle L pl) tL)).stage4 ctx := rfl

private theorem approxStep3With_fitMiddle {tW tD tA tL : ℕ} (hfit : CoreSitesFit L ctx pl)
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    approxStep3With ctx s (policyMiddle L pl) tW tD =
      approxStep3With ctx s (fitMiddle L pl coreFallback) tW tD :=
  approxStep3With_callsOnly ctx s tW tD _ _ fun p hp θ => by
    have hf : PoolFit L pl p.1 p.2 := by
      have hC : p ∈ cmpApproxSites ctx tW tD tA tL → PoolFit L pl p.1 p.2 := hcfit p
      have hE : p ∈ coreSites ctx → PoolFit L pl p.1 p.2 := hfit p
      simp only [cmpApproxSites, coreSites, coreCalls, rootSites, step3Sites, translationSites,
        streamSites, List.mem_append, List.mem_cons] at hC hE
      simp only [approxStep3Sites, List.mem_append, List.mem_singleton] at hp
      tauto
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

private theorem step3_fitMiddle (hfit : CoreSitesFit L ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    Step3.step3 (policyMiddle L pl) s ctx.N = Step3.step3 (fitMiddle L pl coreFallback) s ctx.N := by
  have h := step3_callsOnly s ctx.N
  rw [wide_eq_wideOf ctx s] at h
  exact h _ _ fun p hp θ => by
    have hf : PoolFit L pl p.1 p.2 := by
      have hE : p ∈ coreSites ctx → PoolFit L pl p.1 p.2 := hfit p
      simp only [coreSites, coreCalls, List.mem_append] at hE
      tauto
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

private theorem streamedComparator_fitMiddle (hfit : CoreSitesFit L ctx pl) :
    streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx) =
      streamedComparator (fitMiddle L pl coreFallback) (coreLayout ctx) (oddPart ctx) :=
  streamedComparator_callsOnly (coreLayout ctx) (oddPart ctx) _ _ fun p hp θ => by
    have hf : PoolFit L pl p.1 p.2 := by
      have hE : p ∈ coreSites ctx → PoolFit L pl p.1 p.2 := hfit p
      simp only [coreSites, coreCalls, List.mem_append] at hE
      tauto
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

/-- **`ε3` of the policy provider from `approxStep3With_error_on`** (hence
`ComparatorApprox.step3With_error`): the same bound as `stage3_leadingCmp_error`. -/
theorem policyStage3_error_L3 (hP : L.policy.Admissible) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {tW tD tA tL : ℕ} (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    GateErrorOn (retainedCode pl.code)
      (((policyProvider L pl r).withCmp (approxCTWith (policyMiddle L pl) tW)
        (approxCTWith (policyMiddle L pl) tD) (approxCTWith (policyMiddle L pl) tA)
        (approxCTWith (policyMiddle L pl) tL)).stage3 (configContext cfg) (coreStep3Layout cfg profile))
      ((policyProvider L pl r).stage3 (configContext cfg) (coreStep3Layout cfg profile))
      (4 * ctBound (regSize (wideOf (configContext cfg))) tW +
        2 * ctBound (regSize (dataCarry (configContext cfg))) tD) := by
  rw [← approxStep3With_eq_stage3]
  change GateErrorOn _ _ (Step3.step3 (policyMiddle L pl) (coreStep3Layout cfg profile)
    (configContext cfg).N) _
  rw [approxStep3With_fitMiddle hfit hcfit, step3_fitMiddle hfit]
  exact approxStep3With_error_on cfg profile pl hpl
    (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact) tW tD

include profile in
/-- **`ε4` of the policy provider from `approxStep4With_error_on`** (hence
`ComparatorApprox.streamedComparatorWith_error`). -/
theorem policyStage4_error_L3 (hP : L.policy.Admissible) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {tW tD tA tL : ℕ} (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    GateErrorOn (retainedCode pl.code)
      (((policyProvider L pl r).withCmp (approxCTWith (policyMiddle L pl) tW)
        (approxCTWith (policyMiddle L pl) tD) (approxCTWith (policyMiddle L pl) tA)
        (approxCTWith (policyMiddle L pl) tL)).stage4 (configContext cfg))
      ((policyProvider L pl r).stage4 (configContext cfg))
      (4 * ctBound (regSize (coreLayout (configContext cfg)).accum) tA + 2 * 0 +
        2 * ctBound (regSize (coreLayout (configContext cfg)).lowWork) tL) := by
  rw [← approxStep4With_eq_stage4]
  change GateErrorOn _ _ (streamedComparator (policyMiddle L pl) (coreLayout (configContext cfg))
    (oddPart (configContext cfg))) _
  rw [approxStep4With_eq_fitMiddle hfit hcfit, streamedComparator_fitMiddle hfit]
  exact approxStep4With_error_on cfg profile pl hpl
    (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact) tA tL

end PolicyL3

/-! ## The approximate-comparator core through the provider -/

theorem approxCmpCoreWithMid_eq_provider (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (pl : PolicyPools)
    (r : PolicyPhases L ctx pl) (t1 t2 t5 tW tD tA tL : ℕ) :
    approxCmpCoreWithMid ctx s r (policyMiddle L pl) t1 t2 t5 tW tD tA tL =
      (((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5)).withCmp
        (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL)).coreFor ctx s := by
  unfold approxCmpCoreWithMid
  rw [approxStep3With_eq_stage3 L pl ctx s r tW tD (approxCTWith (policyMiddle L pl) tA)
    (approxCTWith (policyMiddle L pl) tL)]
  rfl

/-- **The approximate-comparator core is the stacked policy provider's core.** -/
theorem approxCmpCoreWith_eq_provider (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (t1 t2 t5 tW tD tA tL : ℕ) :
    approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL =
      (((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5)).withCmp
        (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL)).core cfg profile :=
  approxCmpCoreWithMid_eq_provider L _ _ pl r t1 t2 t5 tW tD tA tL

/-- **`approxCmpCoreWith_error_exact` recovered through the provider**: same statement, same premises
(`CorePools`, `CoreSitesFit`, `ApproxSitesFit`, `CmpApproxSitesFit`), from
`SiteProvider.coreFor_error_stacked` with `ε3`, `ε4` from the comparator approximation's theorems (`policyStage3_error_L3`,
`policyStage4_error_L3`). -/
theorem approxCmpCoreWith_error_exact' {L : PhaseProductLowerer} (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    GateErrorOn (retainedCode pl.code)
      (approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL) (hybridCoreWith L cfg profile pl r)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5 +
       cmpAllowance (configContext cfg) tW tD tA tL) := by
  have hdW : (configContext cfg).work.active.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    disjoint_of_off' hpl.not_work
  have hdC : (dataCarry (configContext cfg)).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    disjoint_of_off' hpl.not_dataCarry
  have ha (p : Reg × Reg) (hp : p ∈ approxRetainedSites (configContext cfg) t1 t2 t5) := hafit p hp
  have e1 := approxCTWith_qftErrorOn hP pl t1 _ hdW
    (fun p hp => ha p (List.mem_append_left _ (List.mem_append_left _ hp))) hfit.ct_work
  have e2 := approxCTWith_qftErrorOn hP pl t2 _ hdC
    (fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp))) hfit.ct_carry
  have e5 := approxCTWith_qftErrorOn hP pl t5 _ hdW
    (fun p hp => ha p (List.mem_append_right _ hp)) hfit.ct_work
  have h := SiteProvider.coreFor_error_stacked
    (policyProvider_exact_cfg cfg profile pl r hP hpl hfit) hpl (coreStep3Layout cfg profile)
    (coreStep3_fits cfg profile) (coreLayout_admitted cfg profile) e1 e2
    (policyStage3_error_L3 cfg profile hP pl hpl hfit hcfit r)
    (policyStage4_error_L3 cfg profile hP pl hpl hfit hcfit r) e5
  rw [approxCmpCoreWith_eq_provider, hybridCoreWith_eq_provider]
  refine h.le (le_of_eq ?_)
  unfold cmpAllowance
  ring

/-! ## The fully stacked instance -/

/-- **Balanced core + ApproxQFT `work` + approximate-CT `data` + leading-bit comparator
members** (`a = −M` exact). -/
abbrev cmpStackedProvider (L : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)
    {ctx : ArithmeticContext} (r : PolicyPhases L ctx pl) (t1 t2 t5 tW tD tA tL : ℕ) :
    SiteProvider :=
  (stackedProvider L R pl r t1 t2 t5).withCmp (approxCTWith (policyMiddle L pl) tW)
    (approxCTWith (policyMiddle L pl) tD) (approxCTWith (policyMiddle L pl) tA)
    (approxCTWith (policyMiddle L pl) tL)

/-- Its terms: the stacked terms, and `approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t` at each approximate comparator member. -/
def cmpStackedTerms (P : ShorLoweringPolicy) (R : Balanced.Rule) (ctx : ArithmeticContext)
    (pl : PolicyPools) (t2 tW tD tA tL : ℕ) : CoreTerms :=
  { stackedTerms P R ctx pl t2 with
    cmpWide := approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) tW (regSize (wideOf ctx))
    cmpCarry := approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) tD (regSize (dataCarry ctx))
    cmpAccum := approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) tA (regSize (coreLayout ctx).accum)
    cmpLow := approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) tL (regSize (coreLayout ctx).lowWork) }

/-- Its terms: the stacked terms, and `Rec.qftPeakOf (truncPeak F.peak.need t)` at each approximate comparator member. -/
def cmpStackedTermsOf (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule) (ctx : ArithmeticContext)
    (pl : PolicyPools) (t2 tW tD tA tL : ℕ) : CoreTerms :=
  { stackedTermsOf L F R ctx pl t2 with
    cmpWide := Rec.qftPeakOf (truncPeak F.peak.need tW) (regSize (wideOf ctx))
    cmpCarry := Rec.qftPeakOf (truncPeak F.peak.need tD) (regSize (dataCarry ctx))
    cmpAccum := Rec.qftPeakOf (truncPeak F.peak.need tA) (regSize (coreLayout ctx).accum)
    cmpLow := Rec.qftPeakOf (truncPeak F.peak.need tL) (regSize (coreLayout ctx).lowWork) }


theorem cmpStackedTerms_eq_cmpStackedTermsOf (P : ShorLoweringPolicy) (R : Balanced.Rule)
    (ctx : ArithmeticContext) (pl : PolicyPools) (t2 tW tD tA tL : ℕ) :
    cmpStackedTerms P R ctx pl t2 tW tD tA tL =
      cmpStackedTermsOf (PhaseProductLowerer.ofPolicy P) (PhaseProductLowerer.ofPolicyFacts P) R ctx
        pl t2 tW tD tA tL := by
  unfold cmpStackedTerms cmpStackedTermsOf
  rw [stackedTerms_eq_stackedTermsOf]
  rfl

section CmpStacked
variable {L : PhaseProductLowerer} (R : Balanced.Rule) {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **Walks of the fully stacked provider**: the comparator members' terms are
`approxQftPeak L t` at the member's width (`approxCTWith_fact`). -/
theorem cmpStacked_walks (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl)
    {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry ctx), PoolFit L pl p.1 p.2)
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL) (r : PolicyPhases L ctx pl)
    (hw : 0 < ctx.work.width) :
    (cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL).Walks ctx L.policy.negation
      (cmpStackedTermsOf L F R ctx pl t2 tW tD tA tL) := by
  have hs := stackedProvider_walks R hP F hpl hfit (t1 := t1) (t5 := t5) hafit2 r hw
  have hpool := hybridBase_pools hpl
  exact
    { hs with
      cmpWide := approxCTWith_fact hP F pl hpool tW hcfit.wide (wideOf_sub_hybridBase hw)
      cmpCarry := approxCTWith_fact hP F pl hpool tD hcfit.carry dataCarry_sub_hybridBase
      cmpAccum := approxCTWith_fact hP F pl hpool tA hcfit.accum accum_sub_hybridBase
      cmpLow := approxCTWith_fact hP F pl hpool tL hcfit.low lowWork_sub_hybridBase }

theorem cmpStacked_foot (F : PhaseProductLowerer.Facts L) (r : PolicyPhases L ctx pl) (t1 t2 t5 tW tD tA tL : ℕ) :
    (cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL).Foot ctx pl.wires :=
  { stackedProvider_foot R F r t1 t2 t5 with
    cmpWide := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) tW _ _ le_rfl
    cmpCarry := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) tD _ _ le_rfl
    cmpAccum := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) tA _ _ le_rfl
    cmpLow := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) tL _ _ le_rfl }

end CmpStacked

set_option maxRecDepth 8192 in
/-- **The fully stacked core's error** against the ideal multiplier: `stepErr K η` plus the `work`
family (`ctBound w t1`, `ctBound w t5`), the `data` family (`2 ctBound (d+1) t2`) and the comparator
family (`cmpAllowance`). Premises: those of `stackedCore_error` and `CmpApproxSitesFit`. -/
theorem cmpStackedCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (L : PhaseProductLowerer), L.policy.Admissible → ∀ (R : Balanced.Rule) (pl : PolicyPools),
        CorePools (configContext cfg) pl → CoreSitesFit L (configContext cfg) pl →
        ∀ (t1 t2 t5 tW tD tA tL : ℕ), (∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)),
          PoolFit L pl p.1 p.2) →
        CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL →
        ∀ (r : PolicyPhases L (configContext cfg) pl),
        FullControlIsolated (configContext cfg) → P₀Capacity (configContext cfg) →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) →
        ‖evalLowCLM ((cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL).core cfg profile) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + ((ctBound (regSize (configContext cfg).work.active) t1 +
            2 * ctBound (regSize (dataCarry (configContext cfg))) t2 +
            ctBound (regSize (configContext cfg).work.active) t5 +
            cmpAllowance (configContext cfg) tW tD tA tL : ℚ) : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := SiteProvider.core_error_stacked
  refine ⟨K, hK, hmax, ?_⟩
  intro η cfg profile L hP R pl hpl hfit t1 t2 t5 tW tD tA tL hafit2 hcfit r iso hcap ψ hcode
  have hdC : (dataCarry (configContext cfg)).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    disjoint_of_off' hpl.not_dataCarry
  have hS := balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd
  have hc := balancedProvider_policyCmp L R pl r
  have h3 := SiteProvider.stage3_leadingCmp_error hP hS hc hpl hfit hcfit
    (coreStep3Layout cfg profile) (coreStep3_fits cfg profile)
  have h4 := SiteProvider.stage4_leadingCmp_error hP hS hc hpl hfit hcfit
    (coreLayout_admitted cfg profile)
  have hb := h η cfg profile pl hpl (balancedProvider L R pl r) hS iso hcap
    (aqftSlot t1) (approxCTWith (policyMiddle L pl) t2) (aqftSlot t5)
    (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
    (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL) _ _ _ _ _
    (aqftSlot_qftErrorOn _ t1 _) (approxCTWith_qftErrorOn hP pl t2 _ hdC hafit2 hfit.ct_carry)
    h3 h4 (aqftSlot_qftErrorOn _ t5 _) ψ hcode
  refine hb.trans (le_of_eq ?_)
  congr 1
  unfold cmpAllowance
  push_cast
  ring

/-- **The fully stacked core as a `LowCore`** (`SiteProvider.lowCoreStacked`), so the measured loop's
`lowRounds_dist_of_specs` applies: error `stepErr K η + ε1 + 2 ε2 + ε3 + ε4 + ε5` with the family
terms of `cmpStackedCore_error` (`cmpStackedLowCore_err`), term `cmpStackedTerms … |>.total`. -/
noncomputable def cmpStackedLowCore {L : PhaseProductLowerer} (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule)
    {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (t1 t5 : ℕ) {t2 tW tD tA tL : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)), PoolFit L pl p.1 p.2)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) : LowCore L.policy :=
  have hS := balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd
  have hc := balancedProvider_policyCmp L R pl r
  SiteProvider.lowCoreStacked (balancedProvider L R pl r) L.policy cfg profile pl hpl hS iso hcap
    (aqftSlot t1) (approxCTWith (policyMiddle L pl) t2) (aqftSlot t5)
    (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
    (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL) _ _ _ _ _
    (aqftSlot_qftErrorOn _ t1 _)
    (approxCTWith_qftErrorOn hP pl t2 _ (disjoint_of_off' hpl.not_dataCarry) hafit2 hfit.ct_carry)
    (SiteProvider.stage3_leadingCmp_error hP hS hc hpl hfit hcfit (coreStep3Layout cfg profile)
      (coreStep3_fits cfg profile))
    (SiteProvider.stage4_leadingCmp_error hP hS hc hpl hfit hcfit (coreLayout_admitted cfg profile))
    (aqftSlot_qftErrorOn _ t5 _) (cmpStackedTermsOf L F R (configContext cfg) pl t2 tW tD tA tL)
    (cmpStacked_walks R hP F hpl hfit hafit2 hcfit r (configContext_work_pos cfg profile))
    (cmpStacked_foot R F r t1 t2 t5 tW tD tA tL) hK

theorem cmpStackedLowCore_gate {L : PhaseProductLowerer} (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule)
    {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (t1 t5 : ℕ) {t2 tW tD tA tL : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)), PoolFit L pl p.1 p.2)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) :
    (cmpStackedLowCore hP F R cfg profile pl hpl hfit t1 t5 hafit2 hcfit r iso hcap hK).gate =
      (cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL).core cfg profile := rfl

theorem cmpStackedLowCore_err {L : PhaseProductLowerer} (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule)
    {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (t1 t5 : ℕ) {t2 tW tD tA tL : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)), PoolFit L pl p.1 p.2)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) :
    (cmpStackedLowCore hP F R cfg profile pl hpl hfit t1 t5 hafit2 hcfit r iso hcap hK).err =
      stepErr K η + ((ctBound (regSize (configContext cfg).work.active) t1 +
        2 * ctBound (regSize (dataCarry (configContext cfg))) t2 +
        ctBound (regSize (configContext cfg).work.active) t5 +
        cmpAllowance (configContext cfg) tW tD tA tL : ℚ) : ℝ) := by
  change stepErr K η + _ + 2 * _ + _ + _ + _ = _
  unfold cmpAllowance
  push_cast
  ring

/-- **The fully stacked core's peak** (equality, the provider's generic peak). -/
theorem cmpStackedCore_peak {L : PhaseProductLowerer} (R : Balanced.Rule) (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L)
    {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)), PoolFit L pl p.1 p.2)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    ((cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL).core cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (cmpStackedTermsOf L F R (configContext cfg) pl t2 tW tD tA tL).total
          (coreLayout (configContext cfg)).highWork :=
  SiteProvider.core_peak cfg profile
    (cmpStacked_walks R hP F hpl hfit hafit2 hcfit r (configContext_work_pos cfg profile))

/-! ## 2048: the comparator allowance

`ctTail` is defined by well-founded recursion; `ctTailF` is the same recursion on fuel, which the
kernel evaluates (`ctTail_eq_fuel`). -/

/-- `ctTail` on fuel. -/
def ctTailF : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | f + 1, n, t =>
    if 2 ≤ n then
      ctTailF f (n - n / 2) t +
        phaseResidual (n / 2) (n - n / 2) (min (n / 2) t) (min (n - n / 2) t) + ctTailF f (n / 2) t
    else 0

theorem ctTail_eq_fuel : ∀ (f n t : ℕ), n ≤ f → ctTail n t = ctTailF f n t
  | 0, n, t, h => by
    obtain rfl : n = 0 := by omega
    rw [ctTail]
    simp [ctTailF]
  | f + 1, n, t, h => by
    rw [ctTail, ctTailF]
    by_cases hn : 2 ≤ n
    · simp only [hn, dite_true, ite_true]
      rw [ctTail_eq_fuel f (n - n / 2) t (by omega), ctTail_eq_fuel f (n / 2) t (by omega)]
    · simp only [hn, dite_false, ite_false]

theorem ctBound_eq_fuel (n t : ℕ) : ctBound n t = min 2 (44 / 7 * ctTailF n n t) := by
  rw [ctBound, ctTail_eq_fuel n n t le_rfl]

section Allowance
variable {ctx : ArithmeticContext} (hb : Bench2048 ctx)
include hb

/-- **The comparator allowance at `w = 2347`, cutoffs `85`**: `4 ctBound 2050 85 + 6 ctBound 2049 85 +
2 ctBound 2347 85`, in `(0, 2^-73]`. -/
theorem cmpAllowance_2347 (hw : ctx.work.width = 2347) :
    cmpAllowance ctx 85 85 85 85 =
        4 * ctBound 2050 85 + 2 * ctBound 2049 85 + (4 * ctBound 2049 85 + 2 * 0 + 2 * ctBound 2347 85) ∧
      0 < cmpAllowance ctx 85 85 85 85 ∧ cmpAllowance ctx 85 85 85 85 ≤ 1 / 2 ^ 73 := by
  obtain ⟨-, -, e3, e4, e5, e6, -⟩ := widths_2347 hb hw
  have e : cmpAllowance ctx 85 85 85 85 =
      4 * ctBound 2050 85 + 2 * ctBound 2049 85 + (4 * ctBound 2049 85 + 2 * 0 + 2 * ctBound 2347 85) := by
    rw [cmpAllowance, e3, e4, e5, e6]
  refine ⟨e, ?_⟩
  rw [e]
  simp only [ctBound_eq_fuel]
  decide +kernel

/-- **The comparator allowance at `w = 2153`, cutoffs `38`**: `4 ctBound 2050 38 + 6 ctBound 2049 38 +
2 ctBound 2153 38`, in `(0, 2^-25]`. -/
theorem cmpAllowance_2153 (hw : ctx.work.width = 2153) :
    cmpAllowance ctx 38 38 38 38 =
        4 * ctBound 2050 38 + 2 * ctBound 2049 38 + (4 * ctBound 2049 38 + 2 * 0 + 2 * ctBound 2153 38) ∧
      0 < cmpAllowance ctx 38 38 38 38 ∧ cmpAllowance ctx 38 38 38 38 ≤ 1 / 2 ^ 25 := by
  obtain ⟨-, -, e3, e4, e5, e6, -⟩ := widths_2153 hb hw
  have e : cmpAllowance ctx 38 38 38 38 =
      4 * ctBound 2050 38 + 2 * ctBound 2049 38 + (4 * ctBound 2049 38 + 2 * 0 + 2 * ctBound 2153 38) := by
    rw [cmpAllowance, e3, e4, e5, e6]
  refine ⟨e, ?_⟩
  rw [e]
  simp only [ctBound_eq_fuel]
  decide +kernel

/-- **The fully stacked allowance at `w = 2347`**, every cutoff `85` (`work`, `data` and comparator
families): `≤ 2^-73`. -/
theorem cmpStacked_allowance_2347 (hw : ctx.work.width = 2347) :
    ctBound (regSize ctx.work.active) 85 + 2 * ctBound (regSize (dataCarry ctx)) 85 +
        ctBound (regSize ctx.work.active) 85 + cmpAllowance ctx 85 85 85 85 ≤ 1 / 2 ^ 73 := by
  obtain ⟨-, e2, e3, -, -, -, -⟩ := widths_2347 hb hw
  rw [(cmpAllowance_2347 hb hw).1, e2, e3]
  simp only [ctBound_eq_fuel]
  decide +kernel

/-- **The fully stacked allowance at `w = 2153`**, every cutoff `38`: `≤ 2^-25`. -/
theorem cmpStacked_allowance_2153 (hw : ctx.work.width = 2153) :
    ctBound (regSize ctx.work.active) 38 + 2 * ctBound (regSize (dataCarry ctx)) 38 +
        ctBound (regSize ctx.work.active) 38 + cmpAllowance ctx 38 38 38 38 ≤ 1 / 2 ^ 25 := by
  obtain ⟨-, e2, e3, -, -, -, -⟩ := widths_2153 hb hw
  rw [(cmpAllowance_2153 hb hw).1, e2, e3]
  simp only [ctBound_eq_fuel]
  decide +kernel

end Allowance

/-! ## 2048: `CmpApproxSitesFit` by widths (lemma-14 style) -/

/-- Operand widths of the comparator's retained terms: `wide` (`d+2`, cutoff `tW`), `dataCarry`
(`d+1`, `tD`), `accum` (`d+1`, `tA`), `lowWork` (`w−v`, `tL`). -/
def cmpSiteWidths (d w v tW tD tA tL : ℕ) : List (ℕ × ℕ) :=
  dedupInto []
    ((ctSplitWidthsFast (d + 2)).map (truncWidth tW) ++ (ctSplitWidthsFast (d + 1)).map (truncWidth tD) ++
      (ctSplitWidthsFast (d + 1)).map (truncWidth tA) ++ (ctSplitWidthsFast (w - v)).map (truncWidth tL))

section CmpWidths
variable {ctx : ArithmeticContext}

theorem mem_cmpSiteWidths (hw : 0 < ctx.work.width) {tW tD tA tL : ℕ} {p : ℕ × ℕ} :
    p ∈ cmpSiteWidths ctx.data.width ctx.work.width (valuation ctx) tW tD tA tL ↔
      p ∈ (cmpApproxSites ctx tW tD tA tL).map siteWidth := by
  simp only [cmpApproxSites, List.map_append, approxSplits_map_siteWidth, regSize_dataCarry,
    regSize_wideOf ctx hw, regSize_accum, regSize_lowWork]
  simp only [cmpSiteWidths, mem_dedupInto, List.not_mem_nil, false_or, List.mem_append,
    List.mem_map, mem_ctSplitWidthsFast]

private theorem live_dataCarry' {q : ℕ} (h : q ∈ (dataCarry ctx).qubits) : q ∈ coreLive ctx := by
  rw [dataCarry_qubits] at h
  rcases List.mem_append.mp h with h | h
  · simp [coreLive, h]
  · simp [coreLive, List.mem_singleton.mp h]

private theorem live_wideOf' {q : ℕ} (h : q ∈ (wideOf ctx).qubits) : q ∈ coreLive ctx := by
  rcases mem_wideOf h with h | h
  · exact live_dataCarry' h
  · simp [coreLive, h]

private theorem live_accum' {q : ℕ} (h : q ∈ (coreLayout ctx).accum.qubits) : q ∈ coreLive ctx := by
  rw [Layout.accum_qubits] at h
  rcases List.mem_append.mp h with h | h
  · have hd : q ∈ ctx.data.active.qubits := h
    simp [coreLive, hd]
  · simp [coreLive, List.mem_singleton.mp h, coreLayout]

private theorem live_lowWork' {q : ℕ} (h : q ∈ (coreLayout ctx).lowWork.qubits) :
    q ∈ coreLive ctx := by
  have hq : q ∈ ctx.work.active.qubits := List.mem_of_mem_take h
  simp [coreLive, hq]

private theorem approxSplits_live {t : ℕ} {r : Reg} (hr : ∀ q ∈ r.qubits, q ∈ coreLive ctx) :
    ∀ p ∈ approxSplits t r, LiveSite ctx p := by
  intro p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2, h3⟩ := ctSplits_sub r s hs
  have e1 : ∀ q ∈ (highReg s.1 t).qubits, q ∈ s.1.qubits := fun q hq => List.mem_of_mem_drop hq
  have e2 : ∀ q ∈ (highReg s.2 t).qubits, q ∈ s.2.qubits := fun q hq => List.mem_of_mem_drop hq
  refine ⟨?_, fun q hq => hr q (h2 q (e1 q hq)), fun q hq => hr q (h3 q (e2 q hq))⟩
  rw [Shor.Disjoint, List.disjoint_left]
  exact fun _ ha hb => h1 (e1 _ ha) (e2 _ hb)

theorem cmpApproxSites_live {tW tD tA tL : ℕ} :
    ∀ p ∈ cmpApproxSites ctx tW tD tA tL, LiveSite ctx p := by
  intro p hp
  simp only [cmpApproxSites, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · exact approxSplits_live (fun q hq => live_wideOf' hq) p hp
  · exact approxSplits_live (fun q hq => live_dataCarry' hq) p hp
  · exact approxSplits_live (fun q hq => live_accum' hq) p hp
  · exact approxSplits_live (fun q hq => live_lowWork' hq) p hp

/-- **Lemma 14 for the comparator's retained terms.** Under `CorePools`, `CmpApproxSitesFit` is
the width-only fit on `cmpSiteWidths d w v tW tD tA tL`. -/
theorem cmpApproxSitesFit_iff_widthFit {L : PhaseProductLowerer} {pl : PolicyPools}
    (hpl : CorePools ctx pl) (hw : 0 < ctx.work.width) (tW tD tA tL : ℕ) :
    CmpApproxSitesFit L ctx pl tW tD tA tL ↔
      WidthFit L (cmpSiteWidths ctx.data.width ctx.work.width (valuation ctx) tW tD tA tL)
        (regSize pl.X) (regSize pl.Z) := by
  unfold CmpApproxSitesFit WidthFit
  constructor
  · intro h p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((mem_cmpSiteWidths hw).mp hp)
    exact (poolFit_iff_of_live hpl (cmpApproxSites_live s hs)).mp (h s hs)
  · intro h s hs
    exact (poolFit_iff_of_live hpl (cmpApproxSites_live s hs)).mpr
      (h _ ((mem_cmpSiteWidths hw).mpr (List.mem_map_of_mem hs)))

end CmpWidths

theorem poolNeed_standard_cmp_2347 :
    poolNeed standardLowerer (cmpSiteWidths 2048 2347 0 85 85 85 85) = (1335, 1334) := by
  rw [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_standard_cmp_2153 :
    poolNeed standardLowerer (cmpSiteWidths 2048 2153 0 38 38 38 38) = (320, 320) := by
  rw [poolNeed_eq_budget]
  decide +kernel

section CmpFit2048
variable {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **`CmpApproxSitesFit` at 2048**: at cutoffs `85` (`w = 2347`) the pools need `(1335, 1334)`
qubits, at `38` (`w = 2153`) `(320, 320)`. -/
theorem cmpApproxSitesFit_standard_iff (hb : Bench2048 ctx) (hpl : CorePools ctx pl) :
    (ctx.work.width = 2347 →
      (CmpApproxSitesFit standardLowerer ctx pl 85 85 85 85 ↔
        1335 ≤ regSize pl.X ∧ 1334 ≤ regSize pl.Z)) ∧
    (ctx.work.width = 2153 →
      (CmpApproxSitesFit standardLowerer ctx pl 38 38 38 38 ↔
        320 ≤ regSize pl.X ∧ 320 ≤ regSize pl.Z)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [cmpApproxSitesFit_iff_widthFit hpl (by omega), hb.data, h,
      valuation_eq_zero_of_odd ctx hb.odd, widthFit_iff_poolNeed]
  · rw [poolNeed_standard_cmp_2347]
  · rw [poolNeed_standard_cmp_2153]

/-- Under the core's own fit `CoreSitesFit standardPolicy2` (pools `(43008, 43007)`), the
comparator's retained terms fit at the measured cutoffs, and so do the `data` family's. -/
theorem cmpApproxSitesFit_of_coreSitesFit_2048 (hb : Bench2048 ctx) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowerer ctx pl) :
    (ctx.work.width = 2347 → CmpApproxSitesFit standardLowerer ctx pl 85 85 85 85 ∧
      ApproxSitesFit standardLowerer ctx pl 85 85 85) ∧
    (ctx.work.width = 2153 → CmpApproxSitesFit standardLowerer ctx pl 38 38 38 38 ∧
      ApproxSitesFit standardLowerer ctx pl 38 38 38) := by
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  refine ⟨fun h => ⟨((cmpApproxSitesFit_standard_iff hb hpl).1 h).mpr ⟨by omega, by omega⟩,
      ((approxSitesFit_standard_iff hb hpl).1 h).mpr ⟨by omega, by omega⟩⟩,
    fun h => ⟨((cmpApproxSitesFit_standard_iff hb hpl).2 h).mpr ⟨by omega, by omega⟩,
      ((approxSitesFit_standard_iff hb hpl).2 h).mpr ⟨by omega, by omega⟩⟩⟩

end CmpFit2048

/-! ## 2048: the fully stacked core's peak -/

theorem approxQftPeak_standard_2050 :
    approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 85 2050 = 149 ∧ approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 38 2050 = 112 := by
  simp only [approxQftPeak_eq_fuel]
  decide +kernel

section Peaks
variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg)) (hb : Bench2048 (configContext cfg))
  (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
  (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
  (r : PolicyPhases standardLowerer (configContext cfg) pl)
include iso hb hpl hfit

/-- **The fully stacked core at 2048, `w = 2347`**: balanced roots and Step 4 products, ApproxQFT
`work` transforms (any cutoffs `t1`, `t5`), the approximate CT in the `data` family and the four
approximable comparator members at `t = 85` (`a = −M` exact): `4399 + 558`, under the premises of
the balanced peak theorem (the retained-term fits follow from `CoreSitesFit`). -/
theorem cmpStackedCore_peak_standard_2347 (hw : (configContext cfg).work.width = 2347) (t1 t5 : ℕ) :
    ((cmpStackedProvider standardLowerer Balanced.defaultRule pl r t1 85 t5 85 85 85 85).core cfg
        profile).peakQubitsFor standardLowerer.policy.negation (hybridBase (configContext cfg)) =
      4399 + 558 := by
  obtain ⟨hc, -⟩ := cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl hfit
  rw [cmpStackedCore_peak Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile
    pl hpl hfit (stacked_fit_2347 cfg hb hw pl hpl hfit) (hc hw).1 r, hybridBase_card iso, hb.data, hw,
    ← cmpStackedTerms_eq_cmpStackedTermsOf]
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
  simp only [CoreTerms.total, bodyTerm, cmpStackedTerms, stackedTerms, balancedTerms, policyTerms,
    e1, e2, e3, e4, e5, e6, e7, ef, Nat.reduceAdd, s1, s2, s5, q1, q2, q3, p3,
    approxQftPeak_standard_85.1, approxQftPeak_standard_85.2, approxQftPeak_standard_2050.1,
    ↓reduceIte]
  rfl

/-- **The fully stacked core at 2048, `w = 2153`**, every approximate member at `t = 38`:
`4205 + 358` (balanced root R1 `2 + 356`). -/
theorem cmpStackedCore_peak_standard_2153 (hw : (configContext cfg).work.width = 2153) (t1 t5 : ℕ) :
    ((cmpStackedProvider standardLowerer Balanced.defaultRule pl r t1 38 t5 38 38 38 38).core cfg
        profile).peakQubitsFor standardLowerer.policy.negation (hybridBase (configContext cfg)) =
      4205 + 358 := by
  obtain ⟨-, hc⟩ := cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl hfit
  have hafit2 : ∀ p ∈ approxSplits 38 (dataCarry (configContext cfg)),
      PoolFit standardLowerer pl p.1 p.2 :=
    fun p hp => (hc hw).2 p (List.mem_append_left _ (List.mem_append_right _ hp))
  rw [cmpStackedCore_peak Balanced.defaultRule (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile
    pl hpl hfit hafit2 (hc hw).1 r, hybridBase_card iso, hb.data, hw,
    ← cmpStackedTerms_eq_cmpStackedTermsOf]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2153 hb hw
  obtain ⟨-, q2, q3⟩ := qftPeak_standard_2048
  obtain ⟨-, -, c3, p3⟩ := standard_terms_2347
  obtain ⟨hX, hZ⟩ := (coreSitesFit_standard_iff hb hpl).mp hfit
  have s1 := sitePeak_2049_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s2 := sitePeak_2154_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have s5 := sitePeak_2050_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1) (by omega)
    (by omega)
  have ef : regSize (qubitReg (configContext cfg).flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, cmpStackedTerms, stackedTerms, balancedTerms, policyTerms,
    e1, e2, e3, e4, e5, e6, e7, ef, Nat.reduceAdd, s1, s2, s5, q2, q3, c3, p3,
    approxQftPeak_standard_38.1, approxQftPeak_standard_38.2, approxQftPeak_standard_2050.2,
    ↓reduceIte]
  rfl

end Peaks

#print axioms step3With_eq_step3G
#print axioms streamedComparatorWith_eq_G
#print axioms keeps_of_qftLaw
#print axioms keeps_of_scaledLaw
#print axioms keeps_of_siteLaw
#print axioms step3G_error
#print axioms streamedComparatorG_error
#print axioms SiteProvider.stage3_withCmp_error
#print axioms SiteProvider.stage4_withCmp_error
#print axioms SiteProvider.stage3_leadingCmp_error
#print axioms SiteProvider.stage4_leadingCmp_error
#print axioms policyProvider_policyCmp
#print axioms balancedProvider_policyCmp
#print axioms approxStep3With_eq_stage3
#print axioms approxStep4With_eq_stage4
#print axioms policyStage3_error_L3
#print axioms policyStage4_error_L3
#print axioms approxCmpCoreWithMid_eq_provider
#print axioms approxCmpCoreWith_eq_provider
#print axioms approxCmpCoreWith_error_exact'
#print axioms cmpStacked_walks
#print axioms cmpStacked_foot
#print axioms cmpStackedCore_error
#print axioms cmpStackedCore_peak
#print axioms cmpStackedLowCore
#print axioms cmpStackedLowCore_gate
#print axioms cmpStackedLowCore_err
#print axioms widths_2153
#print axioms ctTail_eq_fuel
#print axioms ctBound_eq_fuel
#print axioms cmpAllowance_2347
#print axioms cmpAllowance_2153
#print axioms cmpStacked_allowance_2347
#print axioms cmpStacked_allowance_2153
#print axioms mem_cmpSiteWidths
#print axioms cmpApproxSites_live
#print axioms cmpApproxSitesFit_iff_widthFit
#print axioms poolNeed_standard_cmp_2347
#print axioms poolNeed_standard_cmp_2153
#print axioms cmpApproxSitesFit_standard_iff
#print axioms cmpApproxSitesFit_of_coreSitesFit_2048
#print axioms approxQftPeak_standard_2050
#print axioms reserveNeed_standard_2154
#print axioms peakReserve_standard_2154
#print axioms sitePeak_2049_2154
#print axioms sitePeak_2154_2050
#print axioms sitePeak_2050_2154
#print axioms cmpStackedCore_peak_standard_2347
#print axioms cmpStackedCore_peak_standard_2153

end Hybrid
