import HybridCensus2048
import Hybrid.Step3Flag

/-!
# The flag-carry Step 3 in the provider core

`SiteProvider.coreForFlag S ctx s` is `SiteProvider.coreFor S ctx s` with Step 3 replaced by the
flag-carry Step 3 of `Hybrid/Step3Flag.lean`; nothing else changes. The `comparator`
member `cmpWide` is called at `flagWordOf ctx = dataCarry ++ [flag]` (width d+2) instead of
`wideOf ctx = dataCarry ++ [step3Helper]` (width d+2); the helper is never addressed by Step 3.

## The seam (side condition S1)

Step 2's output promise (the pool code `pl.code`, reached by `reached_pool_codes`) is the new Step 3's
input promise, and the `comparator` slot has the law the new register needs: `SiteProvider.FlagSlot`
(`ScaledLaw pl.code (S.cmpWide (flagWordOf ctx)) 1 (flagWordOf ctx)`), with its walk (`FlagWalk`) and
footprint (`FlagFoot`). For the policy and the balanced providers all three follow from the premises the
core already carries (`CorePools`, `CoreSitesFit`, `0 < w`): `flagWordOf` lies in `coreLive` and has the
width of `wideOf` (`regSize_flagWordOf_eq`), and `PoolFit` on a live site is width-only
(`poolFit_iff_of_live`), so `CoreSitesFit.ct_flagWord` transfers `ct_wide`
(`policyProvider_flagSlot`, `balancedProvider_flagSlot`, `policyProvider_flagWalk`, …). **No premise is
added to any theorem about the policy or balanced provider's flag core.**

## The swap (Theorem F, swap corollary)

* `coreFlag_eval`: the flag core is `cfg.approxGate` on `coreInputCode` (`core_eval` with Step 3
  replaced); `coreFlag_eq_core`: the flag core and the core are the same operator there.
* `coreForFlag_preserves_pools`, `coreForFlag_error_stacked` (stacked `work`/`data` slots and the
  approximable comparator members; the Step 3 stage term in the form of `step3FlagG_error`).
* `coreForFlag_walk` / `coreFlag_peak`: the same peak as `core_peak` (`|hybridBase| + t.total`).
* `coreForFlag_ownedFoot`, `coreFlag_reach`.
* `lowCoreFlag`, `lowCoreFlagExact`: the flag core as a `LowCore` (the whole-circuit bridges consume it unchanged).

## The grade with cut comparator members

`stage3Flag_withCmp_error` (`2 εW + 2 εD`), `stage3Flag_leadingCmp_error` (leading-bit members with the
policy's products: `2 ctBound (d+2) tW + 2 ctBound (d+1) tD`, the `flagWordOf` fits transferred from
`CmpApproxSitesFit`); `cmpAllowanceFlag` and `cmpAllowanceFlag_eq`:
`cmpAllowanceFlag = cmpAllowance − 2 ctBound (d+2) tW` (the `wide` coefficient 4 becomes 2).

## Census (lemma-15 form)

`callsFlag` (24 calls for odd `N`: `cmpWide` ×2 instead of ×4), `coreSkeletonFlag`
(`{h := 2w, x := 5, phase := d+2, toffoli := 2}`: one Step 3 phase gradient, no CNOT),
`census_coreForFlag`, `siteListFlag`, `hybridRowsFlag` (`siteListFlag_rows`), `siteListFlag_forShor`,
and the 2048 rows by the kernel (`policyRowsFlag_2347`, `balancedRowsFlag_2347`, `…_2153`).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The register -/

/-- `dataCarry ++ [flag]`, the register of the flag-carry comparison (width d+2), independent of the
layout proof. -/
def flagWordOf (ctx : ArithmeticContext) : Reg := mkReg ((dataCarry ctx).qubits ++ [ctx.flag])

section Register
variable {ctx : ArithmeticContext}

theorem flag_not_dataCarry (ctx : ArithmeticContext) : ctx.flag ∉ (dataCarry ctx).qubits := by
  rw [dataCarry_qubits]
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨(coreLayout ctx).flag_not_data, (coreLayout ctx).flag_ne_top⟩

theorem flagWordOf_qubits (ctx : ArithmeticContext) :
    (flagWordOf ctx).qubits = (dataCarry ctx).qubits ++ [ctx.flag] := by
  have hnd : ((dataCarry ctx).qubits ++ [ctx.flag]).Nodup := by
    refine List.Nodup.append (dataCarry ctx).nodup (List.nodup_singleton _) ?_
    rw [List.disjoint_singleton]
    exact flag_not_dataCarry ctx
  simp only [flagWordOf, mkReg, hnd, dite_true]

theorem flagWord_eq_flagWordOf (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside = flagWordOf ctx := by
  apply reg_ext'
  rw [flagWordOf_qubits]
  rfl

theorem regSize_flagWordOf (ctx : ArithmeticContext) :
    regSize (flagWordOf ctx) = ctx.data.width + 2 := by
  have h := regSize_dataCarry ctx
  change (flagWordOf ctx).qubits.length = ctx.data.width + 2
  change (dataCarry ctx).qubits.length = ctx.data.width + 1 at h
  rw [flagWordOf_qubits, List.length_append, h]
  rfl

/-- `flagWordOf` has the width of `wideOf` (both d+2). -/
theorem regSize_flagWordOf_eq (hw : 0 < ctx.work.width) :
    regSize (flagWordOf ctx) = regSize (wideOf ctx) := by
  rw [regSize_flagWordOf, regSize_wideOf ctx hw]

theorem mem_flagWordOf {q : ℕ} (h : q ∈ (flagWordOf ctx).qubits) :
    q ∈ (dataCarry ctx).qubits ∨ q = ctx.flag := by
  rw [flagWordOf_qubits] at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_singleton.mp h)

theorem CorePools.not_flagWordOf {pl : PolicyPools} (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (flagWordOf ctx).qubits := by
  intro q hq hf
  rcases mem_flagWordOf hf with hf | hf
  · exact h.not_dataCarry q hq hf
  · exact h.ne_flag q hq hf

theorem CorePools.flagWordOf_writeStable {pl : PolicyPools} (h : CorePools ctx pl) :
    WriteStable (flagWordOf ctx) pl.code :=
  poolCode_writeStable pl h.not_flagWordOf

theorem CorePools.flagWord_writeStable {pl : PolicyPools}
    (hpl : CorePools ctx pl) (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    WriteStable (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside) pl.code := by
  rw [flagWord_eq_flagWordOf ctx s]
  exact hpl.flagWordOf_writeStable

theorem flagWordOf_sub_hybridBase : regQubitSet (flagWordOf ctx) ⊆ hybridBase ctx := by
  intro q hq
  rcases mem_flagWordOf (QubitCount.mem_regQubitSet.mp hq) with h | h
  · exact dataCarry_sub_hybridBase (QubitCount.mem_regQubitSet.mpr h)
  · exact h ▸ flag_mem_hybridBase

end Register

/-! ## σ1: fits at the new register, transferred by width -/

section Seam
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem live_dataCarryF {q : ℕ} (h : q ∈ (dataCarry ctx).qubits) : q ∈ coreLive ctx := by
  rw [dataCarry_qubits] at h
  rcases List.mem_append.mp h with h | h
  · simp [coreLive, h]
  · simp [coreLive, List.mem_singleton.mp h]

private theorem live_flagWordOf {q : ℕ} (h : q ∈ (flagWordOf ctx).qubits) : q ∈ coreLive ctx := by
  rcases mem_flagWordOf h with h | h
  · exact live_dataCarryF h
  · simp [coreLive, h]

private theorem live_wideOfF {q : ℕ} (h : q ∈ (wideOf ctx).qubits) : q ∈ coreLive ctx := by
  rcases mem_wideOf h with h | h
  · exact live_dataCarryF h
  · simp [coreLive, h]

private theorem ctSplits_liveF {r : Reg} (hr : ∀ q ∈ r.qubits, q ∈ coreLive ctx) :
    ∀ p ∈ ctSplits r, LiveSite ctx p := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := ctSplits_sub r p hp
  exact ⟨h1, fun q hq => hr q (h2 q hq), fun q hq => hr q (h3 q hq)⟩

private theorem approxSplits_liveF {t : ℕ} {r : Reg} (hr : ∀ q ∈ r.qubits, q ∈ coreLive ctx) :
    ∀ p ∈ approxSplits t r, LiveSite ctx p := by
  intro p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2, h3⟩ := ctSplits_sub r s hs
  have e1 : ∀ q ∈ (highReg s.1 t).qubits, q ∈ s.1.qubits := fun q hq => List.mem_of_mem_drop hq
  have e2 : ∀ q ∈ (highReg s.2 t).qubits, q ∈ s.2.qubits := fun q hq => List.mem_of_mem_drop hq
  refine ⟨?_, fun q hq => hr q (h2 q (e1 q hq)), fun q hq => hr q (h3 q (e2 q hq))⟩
  rw [Shor.Disjoint, List.disjoint_left]
  exact fun _ ha hb => h1 (e1 _ ha) (e2 _ hb)

/-- `PoolFit` moves between two live site lists with the same widths. -/
private theorem fit_transfer (hpl : CorePools ctx pl) {A B : Sites}
    (hA : ∀ p ∈ A, LiveSite ctx p) (hB : ∀ p ∈ B, LiveSite ctx p)
    (hwid : ∀ p ∈ B, siteWidth p ∈ A.map siteWidth)
    (hfit : ∀ p ∈ A, PoolFit L pl p.1 p.2) : ∀ p ∈ B, PoolFit L pl p.1 p.2 := by
  intro p hp
  obtain ⟨q, hq, e⟩ := List.mem_map.mp (hwid p hp)
  rw [poolFit_iff_of_live hpl (hB p hp), ← e]
  exact (poolFit_iff_of_live hpl (hA q hq)).mp (hfit q hq)

/-- **The `flagWordOf` splits fit** wherever `wideOf`'s do (`CoreSitesFit`). -/
theorem CoreSitesFit.ct_flagWord (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl)
    (hw : 0 < ctx.work.width) : ∀ p ∈ ctSplits (flagWordOf ctx), PoolFit L pl p.1 p.2 :=
  fit_transfer hpl (ctSplits_liveF fun _ h => live_wideOfF h) (ctSplits_liveF fun _ h => live_flagWordOf h)
    (fun p hp => by
      rw [ctSplits_map_siteWidth, ← regSize_flagWordOf_eq hw, ← ctSplits_map_siteWidth]
      exact List.mem_map_of_mem hp)
    hfit.ct_wide

/-- **The retained `flagWordOf` splits at cutoff `tW` fit** wherever `wideOf`'s do
(`CmpApproxSitesFit`). -/
theorem CmpApproxSitesFit.flagWord {tW tD tA tL : ℕ} (hpl : CorePools ctx pl)
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL) (hw : 0 < ctx.work.width) :
    ∀ p ∈ approxSplits tW (flagWordOf ctx), PoolFit L pl p.1 p.2 :=
  fit_transfer hpl (approxSplits_liveF fun _ h => live_wideOfF h)
    (approxSplits_liveF fun _ h => live_flagWordOf h)
    (fun p hp => by
      rw [approxSplits_map_siteWidth, ← regSize_flagWordOf_eq hw, ← approxSplits_map_siteWidth]
      exact List.mem_map_of_mem hp)
    hcfit.wide

end Seam

/-! ## The flag core over a provider -/

namespace SiteProvider

/-- Step 3 of the core over `S`, flag-carry form (`cmpWide` at `flagWordOf`, `cmpCarry` at
`dataCarry`, P3 `flag × dataCarry`). -/
abbrev stage3Flag (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  Step3.step3FlagG S.site3 s ctx.N (S.cmpWide (flagWordOf ctx)) (S.cmpCarry (ctx.data.grow 1).active)

/-- **The hybrid core with the flag-carry Step 3.** `coreFor` with `stage3` replaced, nothing else. -/
def coreForFlag (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  load₂ S.qft1 S.load ctx.work.active ;;
  subtract₂ S.qft2 S.subtract (ctx.data.grow 1).active ;;
  S.stage3Flag ctx s ;;
  S.stage4 ctx ;;
  (load₂ S.qft5 S.unload ctx.work.active).adj

/-- The flag core of a configuration. -/
def coreFlag (S : SiteProvider) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) : LowGate :=
  S.coreForFlag (configContext cfg) (coreStep3Layout cfg profile)

/-- The one new slot obligation: the `comparator` family's `cmpWide` slot at `flagWordOf`. -/
structure FlagSlot (S : SiteProvider) (ctx : ArithmeticContext) (pl : PolicyPools) : Prop where
  law : ScaledLaw Model.qs pl.code (S.cmpWide (flagWordOf ctx)) 1 (flagWordOf ctx)

/-- Its walk fact, with the `cmpWide` term of the provider's `CoreTerms`. -/
structure FlagWalk (S : SiteProvider) (ctx : ArithmeticContext) (m : NegationMethod) (t : CoreTerms) :
    Prop where
  walk : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpWide (flagWordOf ctx)) t.cmpWide

/-- Its footprint. -/
structure FlagFoot (S : SiteProvider) (ctx : ArithmeticContext) (W : Finset ℕ) : Prop where
  foot : (S.cmpWide (flagWordOf ctx)).ownedFoot ⊆ (flagWordOf ctx).qubits.toFinset ∪ W

theorem FlagSlot.withQFT {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}
    (h : S.FlagSlot ctx pl) (q1 q2 q5 : QFTSlot) : (S.withQFT q1 q2 q5).FlagSlot ctx pl := ⟨h.law⟩

end SiteProvider

/-! ## σ1 for the policy and balanced providers (no new premise) -/

section Instances
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

theorem policyProvider_flagSlot (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width) (r : PolicyPhases L ctx pl) :
    (policyProvider L pl r).FlagSlot ctx pl :=
  ⟨policy_ct_law hP pl (by decide) (hfit.ct_flagWord hpl hw) hpl.flagWordOf_writeStable⟩

theorem balancedProvider_flagSlot (R : Balanced.Rule) (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width) (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).FlagSlot ctx pl :=
  ⟨policy_ct_law hP pl (by decide) (hfit.ct_flagWord hpl hw) hpl.flagWordOf_writeStable⟩

/-- The policy transform at `flagWordOf` walks with the `cmpWide` term `Rec.qftPeakOf F.peak.need (d+2)`. -/
theorem policyCT_flagWalk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width) :
    WalkFact (scratchFor L.policy.negation) (hybridBase ctx) (scaledCT (policyMiddle L pl) 1 (flagWordOf ctx))
      (Rec.qftPeakOf F.peak.need (regSize (wideOf ctx))) := by
  have h := scaledCT_fact' hP F pl (hybridBase_pools hpl) 1
    (ctSplitsFit_of_forall _ _ (hfit.ct_flagWord hpl hw)) (flagWordOf_sub_hybridBase (ctx := ctx))
  rwa [regSize_flagWordOf_eq hw] at h

theorem policyProvider_flagWalk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width) (r : PolicyPhases L ctx pl) :
    (policyProvider L pl r).FlagWalk ctx L.policy.negation (policyTermsOf F.peak.need ctx) :=
  ⟨policyCT_flagWalk hP F hpl hfit hw⟩

theorem balancedProvider_flagWalk (R : Balanced.Rule) (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width) (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).FlagWalk ctx L.policy.negation (balancedTermsOf L F R ctx pl) :=
  ⟨policyCT_flagWalk hP F hpl hfit hw⟩

theorem policyProvider_flagFoot (F : PhaseProductLowerer.Facts L) (r : PolicyPhases L ctx pl) :
    (policyProvider L pl r).FlagFoot ctx pl.wires :=
  ⟨scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _⟩

theorem balancedProvider_flagFoot (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule) (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).FlagFoot ctx pl.wires :=
  ⟨scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _⟩

end Instances

namespace SiteProvider

/-! ## The swap: eval -/

section Eval
variable {S : SiteProvider}

private theorem retainedCode_imageF (p : Model.ModelBasis → Prop) :
    retainedCode p = Submodule.span ℂ (Model.qs.ket '' {b | p b}) := by
  unfold retainedCode
  congr 1
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

/-- The law of `FlagSlot` at the layout's register. -/
theorem FlagSlot.lawAt {ctx : ArithmeticContext} {pl : PolicyPools} (hF : S.FlagSlot ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    ScaledLaw Model.qs pl.code (S.cmpWide (flagWordOf ctx)) 1
      (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside) := by
  rw [flagWord_eq_flagWordOf ctx s]
  exact hF.law

set_option maxRecDepth 8192 in
/-- **Exact equivalence of the flag core** (`core_eval` with Step 3 replaced by the flag-carry Step 3). -/
theorem coreFlag_eval {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hS : S.Exact (configContext cfg) pl)
    (hF : S.FlagSlot (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (S.coreFlag cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  let ctx := configContext cfg
  let s := coreStep3Layout cfg profile
  have hw := gateWorkspaceOK_P₀ cfg hcap
  have hres : PoolsInReserves ctx pl := hpl.poolsInReserves
  obtain ⟨hc1, hc2, hc5⟩ := reached_root_codes cfg iso hw pl hres hψ
  obtain ⟨_, _, hp2, _, _⟩ := reached_pool_codes cfg iso hw pl hres hψ
  obtain ⟨_, _, _, hs3, _⟩ := reached_core_codes_full cfg iso hw hψ
  have hc4 := clean_step4_pool_code ctx pl hres _ _ hs3
  have hflag : ∀ (b : Model.ModelBasis) (v : Bool), pl.code b →
      pl.code (Function.update b ctx.flag v) := poolCode_update pl hpl.ne_flag
  have hWorkOut : OutsideStable ctx.work.active.qubits pl.code := pl.code_outside hpl.not_work
  have hCarryOut : OutsideStable (ctx.data.grow 1).active.qubits pl.code :=
    pl.code_outside hpl.not_dataCarry
  -- Step 1
  have hH1 : OutsideStable ctx.work.active.qubits (step1PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and hWorkOut (workspace_outside ctx.hworkspace.step1Workspace)
  have h1 : evalLowCLM (load₂ S.qft1 S.load ctx.work.active) ψ = evalHighCLM (coreU1 ctx) ψ :=
    load₂_eval_on hS.load ctx.hworkspace.step1Workspace (fun _ h => h) hH1
      (ctOn_of_law ctx.hworkspace.step1Workspace.zExt hS.qft1 (fun _ h => h.1) hH1) ψ hc1
  -- Step 2
  have hH2 : OutsideStable (ctx.data.grow 1).active.qubits (step2PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and hCarryOut (workspace_outside ctx.hworkspace.step2Workspace)
  have h2 : evalLowCLM (subtract₂ S.qft2 S.subtract (ctx.data.grow 1).active)
      (Model.qs.eval (coreU1 ctx) ψ) = evalHighCLM (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ) :=
    subtract₂_eval_on hS.subtract ctx.hworkspace.step2Workspace (fun _ h => h)
    (ctOn_of_law ctx.hworkspace.step2Workspace.zExt hS.qft2 (fun _ h => h.1) hH2) _ hc2
  -- Step 3: the flag-carry Step 3, on the same promise
  rw [retainedCode_imageF] at hp2
  have h3 := Step3.step3FlagG_upstream_on_code S.site3 pl.code s (hF.lawAt s) hS.cmpCarry hS.site3
    ctx.N (coreStep3_fits cfg profile) (hpl.flagWord_writeStable s) (scratch := ctx.scratch) hp2
  -- Step 4
  rw [retainedCode_imageF] at hc4
  have h4 := streamedComparatorG_upstream_on_code
    (⟨hS.cmpAccum, hS.cmpLowM, hS.cmpLow, hS.site4Low, hS.site4High⟩ :
      StreamLaws S.site4 pl.code (coreLayout ctx) (oddPart ctx) _ _ _)
    (coreLayout_admitted cfg profile) (coreLayout_fullData ctx) (coreLayout_work ctx) ctx.hstep4
    hpl.lowWork_writeStable hpl.accum_writeStable hflag
    (pred := fun b => pl.code b ∧ Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b)
    (fun _ h => h) hc4
  change LowerGateClass.evalL (qs := Model.qs) (S.stage4 ctx)
    (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) =
    Model.qs.eval (coreU4 ctx)
      (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) at h4
  -- Step 5
  have hH5 : OutsideStable ctx.work.active.qubits (step5PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and hWorkOut (workspace_outside ctx.hworkspace.step5Workspace)
  have h5 : evalLowCLM (load₂ S.qft5 S.unload ctx.work.active).adj
      (Model.qs.eval (coreU4 ctx) (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx)
        (Model.qs.eval (coreU1 ctx) ψ)))) =
      evalHighCLM (Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace)
        (Model.qs.eval (coreU4 ctx) (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx)
          (Model.qs.eval (coreU1 ctx) ψ)))) :=
    load₂_adj_eval_on hS.unload ctx.hworkspace.step5Workspace (fun _ h => h) hH5
    (ctOn_of_law ctx.hworkspace.step5Workspace.zExt hS.qft5 (fun _ h => h.1) hH5) _ hc5
  change LowerGateClass.evalL (qs := Model.qs) _ _ = Model.qs.eval (coreU1 ctx ;; coreU2 ctx ;;
    coreU3 ctx ;; coreU4 ctx ;; Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) ψ
  simp only [evalLowCLM_apply, evalHighCLM_apply, QSemantics.eval] at h1 h2 h3 h4 h5
  simp only [SiteProvider.coreFlag, SiteProvider.coreForFlag, LowerGateClass.evalL_seq, QSemantics.eval,
    GateSemanticsCore.eval_seq]
  rw [h1, h2, h3, h4, h5]

/-- **Swap corollary, Lean form.** On the core input code the flag core is the core. -/
theorem coreFlag_eq_core {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hS : S.Exact (configContext cfg) pl)
    (hF : S.FlagSlot (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (S.coreFlag cfg profile) ψ =
      LowerGateClass.evalL (qs := Model.qs) (S.core cfg profile) ψ :=
  (coreFlag_eval cfg profile pl hpl hS hF iso hcap hψ).trans
    (core_eval cfg profile pl hpl hS iso hcap hψ).symm

end Eval

/-! ## Clean-out -/

section Pools
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem preserves_of_ketF {F : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) ∈ retainedCode Q) : Preserves F Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

theorem step3Flag_preserves (hS : S.Exact ctx pl) (hF : S.FlagSlot ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx)) :
    Preserves (evalLowCLM (S.stage3Flag ctx s)) pl.code := by
  apply preserves_of_ketF
  intro b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [Step3.step3FlagG_basis S.site3 pl.code s (hF.lawAt s) hS.cmpCarry hS.site3 ctx.N hN
    (hpl.flagWord_writeStable s) b hb]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [Step3.step3Basis_frame _ _ _ _ (hpl.not_dataCarry q hq) (hpl.ne_flag q hq)]
  exact hb q hq

/-- **Clean-out of the flag core.** -/
theorem coreForFlag_preserves_pools (hS : S.Exact ctx pl) (hF : S.FlagSlot ctx pl)
    (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx))
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) :
    Preserves (evalLowCLM (S.coreForFlag ctx s)) pl.code := by
  obtain ⟨c1, c5, c2⟩ := ctOn_work hS hpl
  have hW : OutsideStable ctx.work.active.qubits pl.code := pl.code_outside hpl.not_work
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode pl.code
  have a1 := load₂_preserves_on hS.load (fun _ h => h) hW c1 false hψ
  have a2 := subtract₂_preserves_on hS.subtract (fun _ h => h) c2 a1
  have a3 := step3Flag_preserves hS hF hpl s hN a2
  have a4 := step4_preserves hS hpl ad a3
  exact load₂_preserves_on hS.unload (fun _ h => h) hW c5 true a4

end Pools

/-! ## Errors -/

section Error
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

set_option maxRecDepth 8192 in
/-- **Stacking on the flag core** (`coreFor_error_stacked` with Step 3 replaced): `ε1 + 2 ε2 + ε3 +
ε4 + ε5`, `ε3` the flag Step 3 stage term. -/
theorem coreForFlag_error_stacked (hS : S.Exact ctx pl) (hF : S.FlagSlot ctx pl)
    (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx))
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) {q1 q2 q5 fw fd fz f1 : QFTSlot}
    {ε1 ε2 ε3 ε4 ε5 : ℚ} (h1 : QFTErrorOn pl.code (q1 ctx.work.active) ctx.work.active ε1)
    (h2 : QFTErrorOn pl.code (q2 (dataCarry ctx)) (dataCarry ctx) ε2)
    (h3 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage3Flag ctx s)
      (S.stage3Flag ctx s) ε3)
    (h4 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 ctx) (S.stage4 ctx) ε4)
    (h5 : QFTErrorOn pl.code (q5 ctx.work.active) ctx.work.active ε5) :
    GateErrorOn (retainedCode pl.code) (((S.withQFT q1 q2 q5).withCmp fw fd fz f1).coreForFlag ctx s)
      (S.coreForFlag ctx s) (ε1 + 2 * ε2 + ε3 + ε4 + ε5) := by
  let C := retainedCode pl.code
  obtain ⟨c1, c5, c2⟩ := ctOn_work hS hpl
  have hW : OutsideStable ctx.work.active.qubits pl.code := pl.code_outside hpl.not_work
  have hH : ∀ ψ ∈ C, evalLowCLM (retainedHadamards ctx.work.active.qubits) ψ ∈ C :=
    fun ψ hψ => hadamards_preserves _ false hW hψ
  have e1 := (h1.gateErrorOn hS.qft1).adjoint_on fun ψ hψ => c1.adj_preserves hψ
  have r1 : ∀ ψ ∈ C, evalLowCLM S.load ψ ∈ C := fun ψ hψ => hS.load.preserves (fun _ h => h) hψ
  have g1 := (GateErrorOn.refl C (retainedHadamards ctx.work.active.qubits)).seq_on
    ((GateErrorOn.refl C S.load).seq_on e1 r1) hH
  have e2 := h2.gateErrorOn hS.qft2
  have e2a := e2.adjoint_on fun ψ hψ => c2.adj_preserves hψ
  have r2 : ∀ ψ ∈ C, evalLowCLM S.subtract ψ ∈ C :=
    fun ψ hψ => hS.subtract.preserves (fun _ h => h) hψ
  have g2 := e2.seq_on ((GateErrorOn.refl C S.subtract).seq_on e2a r2) fun ψ hψ => c2.preserves hψ
  have e5 := (h5.gateErrorOn hS.qft5).adjoint_on fun ψ hψ => c5.adj_preserves hψ
  have r5 : ∀ ψ ∈ C, evalLowCLM S.unload ψ ∈ C := fun ψ hψ => hS.unload.preserves (fun _ h => h) hψ
  have g5' := (GateErrorOn.refl C (retainedHadamards ctx.work.active.qubits)).seq_on
    ((GateErrorOn.refl C S.unload).seq_on e5 r5) hH
  have g5 := g5'.adjoint_on fun ψ hψ => load₂_preserves_on hS.unload (fun _ h => h) hW c5 true hψ
  have p1 : ∀ ψ ∈ C, evalLowCLM (load₂ S.qft1 S.load ctx.work.active) ψ ∈ C :=
    fun ψ hψ => load₂_preserves_on hS.load (fun _ h => h) hW c1 false hψ
  have p2 : ∀ ψ ∈ C, evalLowCLM (subtract₂ S.qft2 S.subtract (dataCarry ctx)) ψ ∈ C :=
    fun ψ hψ => subtract₂_preserves_on hS.subtract (fun _ h => h) c2 hψ
  have p3 : ∀ ψ ∈ C, evalLowCLM (S.stage3Flag ctx s) ψ ∈ C :=
    fun ψ hψ => step3Flag_preserves hS hF hpl s hN hψ
  have p4 : ∀ ψ ∈ C, evalLowCLM (S.stage4 ctx) ψ ∈ C := fun ψ hψ => step4_preserves hS hpl ad hψ
  have h := g1.seq_on (g2.seq_on (h3.seq_on (h4.seq_on g5 p4) p3) p2) p1
  have e : 0 + (0 + ε1) + (ε2 + (0 + ε2) + (ε3 + (ε4 + (0 + (0 + ε5))))) =
      ε1 + 2 * ε2 + ε3 + ε4 + ε5 := by
    ring
  rw [e] at h
  exact h

/-- **`ε3` of the flag Step 3 from the members**: `2 εW + 2 εD` (the grade of `Hybrid/Step3Flag.lean`). -/
theorem stage3Flag_withCmp_error (hS : S.Exact ctx pl) (hF : S.FlagSlot ctx pl)
    (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (fz f1 : QFTSlot) {fw fd : QFTSlot}
    {εw εd : ℚ}
    (hw : GateErrorOn (retainedCode pl.code) (fw (flagWordOf ctx)) (S.cmpWide (flagWordOf ctx)) εw)
    (hd : GateErrorOn (retainedCode pl.code) (fd (dataCarry ctx)) (S.cmpCarry (dataCarry ctx)) εd) :
    GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage3Flag ctx s) (S.stage3Flag ctx s)
      (2 * εw + 2 * εd) := by
  have hout : OutsideStable (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside).qubits pl.code := by
    rw [flagWord_eq_flagWordOf ctx s]
    exact pl.code_outside hpl.not_flagWordOf
  exact Step3.step3FlagG_error S.site3 s ctx.N (hF.lawAt s) hS.cmpCarry hS.site3 hout
    (pl.code_outside hpl.not_dataCarry) hw hd

private theorem disjoint_of_offF {r : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits) :
    r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
  fun q hr hp => h q hp hr

/-- **`ε3` of the flag Step 3 for leading-bit members** with the policy's products:
`2 ctBound (d+2) tW + 2 ctBound (d+1) tD`. Premises: those of `stage3_leadingCmp_error` and `0 < w`. -/
theorem stage3Flag_leadingCmp_error {L : PhaseProductLowerer} (hP : L.policy.Admissible) (hS : S.Exact ctx pl)
    (hF : S.FlagSlot ctx pl) (hc : S.PolicyCmp L pl)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) {tW tD tA tL : ℕ}
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL) (hwp : 0 < ctx.work.width)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    GateErrorOn (retainedCode pl.code)
      ((S.withCmp (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL)).stage3Flag ctx s)
      (S.stage3Flag ctx s)
      (2 * ctBound (regSize (flagWordOf ctx)) tW + 2 * ctBound (regSize (dataCarry ctx)) tD) := by
  obtain ⟨cW, cD, -, -⟩ := hc
  refine stage3Flag_withCmp_error hS hF hpl s _ _ ?_ ?_
  · rw [cW]
    exact approxCTWith_error_on L hP pl tW _ (disjoint_of_offF hpl.not_flagWordOf)
      (hcfit.flagWord hpl hwp) (hfit.ct_flagWord hpl hwp)
  · rw [cD]
    exact approxCTWith_error_on L hP pl tD _ (disjoint_of_offF hpl.not_dataCarry) hcfit.carry
      hfit.ct_carry

end Error

end SiteProvider

/-- The comparator's share of the allowance under the flag-carry Step 3: the `wide` coefficient is 2
(two `flagWordOf` transforms per Step 3) instead of 4. -/
def cmpAllowanceFlag (ctx : ArithmeticContext) (tW tD tA tL : ℕ) : ℚ :=
  2 * ctBound (regSize (flagWordOf ctx)) tW + 2 * ctBound (regSize (dataCarry ctx)) tD +
    (4 * ctBound (regSize (coreLayout ctx).accum) tA + 2 * 0 +
      2 * ctBound (regSize (coreLayout ctx).lowWork) tL)

/-- **The flag allowance is the allowance less two `wide` terms.** -/
theorem cmpAllowanceFlag_eq {ctx : ArithmeticContext} (hw : 0 < ctx.work.width) (tW tD tA tL : ℕ) :
    cmpAllowanceFlag ctx tW tD tA tL =
      cmpAllowance ctx tW tD tA tL - 2 * ctBound (regSize (wideOf ctx)) tW := by
  unfold cmpAllowanceFlag cmpAllowance
  rw [regSize_flagWordOf_eq hw]
  ring

namespace SiteProvider

/-! ## Peak -/

section Peak
variable {S : SiteProvider} {ctx : ArithmeticContext} {m : NegationMethod} {t : CoreTerms}

/-- **The flag core's walk**: the same term as `coreFor_walk` (the Step 3 term `max cmpWide
(max cmpCarry site3)` is unchanged; `FlagWalk` gives the `cmpWide` term at `flagWordOf`). -/
theorem coreForFlag_walk (hW : S.Walks ctx m t) (hFW : S.FlagWalk ctx m t)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    WalkFact (scratchFor m) (hybridBase ctx) (S.coreForFlag ctx s) (t.total (coreLayout ctx).highWork) := by
  have hfL : regQubitSet (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside) ⊆ hybridBase ctx := by
    rw [flagWord_eq_flagWordOf ctx s]
    exact flagWordOf_sub_hybridBase
  have f1 := load₂_fact m work_sub_hybridBase hW.load hW.qft1
  have f2 := subtract₂_fact m (z := dataCarry ctx) hW.subtract hW.qft2
  have f3 := Step3.step3FlagG_fact m s ctx.N hFW.walk hW.cmpCarry hW.site3 hfL flag_mem_hybridBase
  have f4 := streamedComparatorG_fact m (M := oddPart ctx) hW.cmpAccum hW.site4Low hW.cmpLowM hW.cmpLow
    hW.site4High dataTop_mem_hybridBase step4Helper_mem_hybridBase flag_mem_hybridBase
  have f5 := (load₂_fact m work_sub_hybridBase hW.unload hW.qft5).adj
  exact f1.seq (f2.seq (f3.seq (f4.seq f5)))

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

theorem coreFlag_walk (hW : S.Walks (configContext cfg) m t) (hFW : S.FlagWalk (configContext cfg) m t) :
    WalkFact (scratchFor m) (hybridBase (configContext cfg)) (S.coreFlag cfg profile)
      (t.total (coreLayout (configContext cfg)).highWork) :=
  coreForFlag_walk hW hFW _

/-- **The flag core's peak** (equality): `core_peak`'s right-hand side, verbatim. -/
theorem coreFlag_peak (hW : S.Walks (configContext cfg) m t) (hFW : S.FlagWalk (configContext cfg) m t) :
    (S.coreFlag cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card + t.total (coreLayout (configContext cfg)).highWork :=
  ((coreFlag_walk cfg profile hW hFW) true).2.1

/-- **Peak unchanged by the swap.** -/
theorem coreFlag_peak_eq_core_peak (hW : S.Walks (configContext cfg) m t)
    (hFW : S.FlagWalk (configContext cfg) m t) :
    (S.coreFlag cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) =
      (S.core cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) := by
  rw [coreFlag_peak cfg profile hW hFW, core_peak cfg profile hW]

end Peak

/-! ## Footprint -/

section Footprint
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem toFinset_subF {l : List ℕ} {T : Finset ℕ} (h : ∀ q ∈ l, q ∈ T) : l.toFinset ⊆ T :=
  fun q hq => h q (List.mem_toFinset.mp hq)

/-- **`ownedFoot` of the flag core**: inside `coreOwned` (no premise on the Step 3 helper). -/
theorem coreForFlag_ownedFoot (hF : S.Foot ctx pl.wires) (hFF : S.FlagFoot ctx pl.wires)
    (hpl : CorePools ctx pl) (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    (S.coreForFlag ctx s).ownedFoot ⊆ (coreOwned ctx).toFinset := by
  let O := (coreOwned ctx).toFinset
  have hW : pl.wires ⊆ O := hpl.wires_subset
  have oD : ∀ q ∈ ctx.data.active.qubits, q ∈ O := fun _ h => List.mem_toFinset.mpr (mem_coreOwned_data h)
  have oW : ∀ q ∈ ctx.work.active.qubits, q ∈ O := fun _ h => List.mem_toFinset.mpr (mem_coreOwned_work h)
  have oC : ∀ q ∈ (dataCarry ctx).qubits, q ∈ O :=
    fun _ h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry h)
  have oFlag : ctx.flag ∈ O := List.mem_toFinset.mpr flag_mem_coreOwned'
  have oFW : ∀ q ∈ (flagWordOf ctx).qubits, q ∈ O := fun q h => by
    rcases mem_flagWordOf h with h | h
    · exact oC q h
    · exact h ▸ oFlag
  have oLow : ∀ q ∈ (coreLayout ctx).lowWork.qubits, q ∈ O :=
    fun q h => oW q (List.mem_of_mem_take h)
  have oHigh : ∀ q ∈ (coreLayout ctx).highWork.qubits, q ∈ O :=
    fun q h => oW q (List.mem_of_mem_drop h)
  have oAcc : ∀ q ∈ (coreLayout ctx).accum.qubits, q ∈ O := fun q h => by
    rw [Layout.accum_qubits] at h
    rcases List.mem_append.mp h with h | h
    · exact oD q h
    · rw [List.mem_singleton.mp h]; exact List.mem_toFinset.mpr step4Helper_mem_coreOwned
  have oCtrl : ctx.ctrl ∈ O := List.mem_toFinset.mpr ctrl_mem_coreOwned
  have u2 {A B : Finset ℕ} (hA : A ⊆ O) (hB : B ⊆ O) : A ∪ B ⊆ O := Finset.union_subset hA hB
  have oFlagReg : (qubitReg ctx.flag).qubits.toFinset ⊆ O := by
    simp [qubitReg, Reg.singleton, oFlag]
  have hwq : ∀ q ∈ (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside).qubits, q ∈ O := by
    rw [flagWord_eq_flagWordOf ctx s]; exact oFW
  simp only [SiteProvider.coreForFlag, LowGate.ownedFoot, Finset.union_subset_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact load₂_ownedFoot_sub oW (hF.qft1.trans (u2 (toFinset_subF oW) hW))
      (hF.load.trans (u2 (u2 (u2 (toFinset_subF oD) (toFinset_subF oW)) hW)
        (Finset.singleton_subset_iff.mpr oCtrl)))
  · exact subtract₂_ownedFoot_sub (hF.qft2.trans (u2 (toFinset_subF oC) hW))
      (hF.subtract.trans (u2 (u2 (toFinset_subF oW) (toFinset_subF oC)) hW))
  · exact Step3.step3FlagG_ownedFoot_sub s ctx.N (hFF.foot.trans (u2 (toFinset_subF oFW) hW)) hwq
      (hF.cmpCarry.trans (u2 (toFinset_subF oC) hW))
      (fun θ => (hF.site3 θ).trans (u2 (u2 oFlagReg (toFinset_subF oC)) hW)) oFlag
  · exact streamedComparatorG_ownedFoot_sub (hF.cmpAccum.trans (u2 (toFinset_subF oAcc) hW))
      (hF.cmpLowM.trans (u2 (toFinset_subF oLow) hW)) (hF.cmpLow.trans (u2 (toFinset_subF oLow) hW))
      (fun θ => (hF.site4Low θ).trans (u2 (u2 (toFinset_subF oLow) (toFinset_subF oAcc)) hW))
      (fun h θ => (hF.site4High h θ).trans (u2 (u2 (toFinset_subF oHigh) (toFinset_subF oAcc)) hW))
      (List.mem_toFinset.mpr dataTop_mem_coreOwned) (List.mem_toFinset.mpr step4Helper_mem_coreOwned)
      oFlag
  · exact load₂_ownedFoot_sub oW (hF.qft5.trans (u2 (toFinset_subF oW) hW))
      (hF.unload.trans (u2 (u2 (u2 (toFinset_subF oC) (toFinset_subF oW)) hW)
        (Finset.singleton_subset_iff.mpr oCtrl)))

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

theorem coreFlag_reach (hF : S.Foot (configContext cfg) pl.wires)
    (hFF : S.FlagFoot (configContext cfg) pl.wires) (hpl : CorePools (configContext cfg) pl) :
    reach (S.coreFlag cfg profile) ⊆ (coreOwned (configContext cfg)).toFinset :=
  (LowGate.reach_subset_ownedFoot _).trans (coreForFlag_ownedFoot hF hFF hpl _)

theorem coreFlag_excludes_scratch (hF : S.Foot (configContext cfg) pl.wires)
    (hFF : S.FlagFoot (configContext cfg) pl.wires) (hpl : CorePools (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (S.coreFlag cfg profile).usedQubits (configContext cfg).scratch.ownedQubits.toFinset := by
  apply Finset.disjoint_left.mpr
  intro q hq hs
  have hsup : (S.coreFlag cfg profile).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset :=
    ((LowGate.usedQubits_subset_lowFootprint _).trans (LowGate.lowFootprint_subset_ownedFoot _)).trans
      (coreForFlag_ownedFoot hF hFF hpl _)
  exact coreOwned_disjoint_scratch _ iso (List.mem_toFinset.mp (hsup hq)) (List.mem_toFinset.mp hs)

end Footprint

/-! ## The flag core as a `LowCore` -/

section LowCoreInst
variable (S : SiteProvider) (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (t : CoreTerms)
  (hW : S.Walks (configContext cfg) L.policy.negation t) (hFW : S.FlagWalk (configContext cfg) L.policy.negation t)
  (hF : S.Foot (configContext cfg) pl.wires) (hFF : S.FlagFoot (configContext cfg) pl.wires)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))

/-- **An exact provider's flag core as a `LowCore`** against ForShor's ideal multiplier (same error,
base, term and footprint as `lowCore`). -/
noncomputable def lowCoreFlag (hS : S.Exact (configContext cfg) pl)
    (hFl : S.FlagSlot (configContext cfg) pl) {K : ℝ} (hK : ArithConst K) : LowCore L.policy where
  gate := S.coreFlag cfg profile
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η
  error := fun ψ hψ => by
    have he := coreFlag_eq_core cfg profile pl hpl hS hFl iso hcap hψ
    change ‖evalLowCLM (S.coreFlag cfg profile) ψ - _‖ ≤ _
    rw [show evalLowCLM (S.coreFlag cfg profile) ψ = evalLowCLM (S.core cfg profile) ψ from he]
    exact core_error_of_exact hK cfg profile hpl hS iso hcap hψ
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := coreFlag_walk cfg profile hW hFW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := coreFlag_reach cfg profile hF hFF hpl

/-- The same against `cfg.approxGate`, error `0`. -/
noncomputable def lowCoreFlagExact (hS : S.Exact (configContext cfg) pl)
    (hFl : S.FlagSlot (configContext cfg) pl) : LowCore L.policy where
  gate := S.coreFlag cfg profile
  ideal := cfg.approxGate
  code := coreInputCode (configContext cfg)
  err := 0
  error := fun ψ hψ => by
    have he : evalLowCLM (S.coreFlag cfg profile) ψ = Model.qs.eval cfg.approxGate ψ :=
      coreFlag_eval cfg profile pl hpl hS hFl iso hcap hψ
    rw [he]
    simp
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := coreFlag_walk cfg profile hW hFW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := coreFlag_reach cfg profile hF hFF hpl

end LowCoreInst

/-! ## Census: the flag core as a site list -/

/-- **Every slot call of the flag core**, in execution order: as `calls`, with Step 3's block
`Fw, Fw†, Fd, P3, Fd†` (`cmpWide` at `flagWordOf` twice, P3 at angle `+2N/2^(d+1)`). -/
def callsFlag (S : SiteProvider) (ctx : ArithmeticContext) : List (Slot × Bool × LowGate) :=
  let W := ctx.work.active
  let D := (ctx.data.grow 1).active
  let l := coreLayout ctx
  let Fw := S.cmpWide (flagWordOf ctx)
  let Fd := S.cmpCarry D
  let Fz := S.cmpAccum l.accum
  let Fa := S.cmpScaled (-(oddPart ctx : ℤ)) l.lowWork
  let F1 := S.cmpLow l.lowWork
  let p3 := S.site3 (qubitReg ctx.flag) D (2 * ((ctx.N : ℤ) : ℚ) / (ASize D : ℚ))
  let pa := S.site4 l.lowWork l.accum
    (2 * ((-(oddPart ctx : ℤ) : ℤ) : ℚ) / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
  let pb := S.site4 l.lowWork l.accum (-2 / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
  let ph := S.site4 l.highWork l.accum (2 * ((-(oddPart ctx : ℤ) : ℤ) : ℚ) / (ASize l.accum : ℚ))
  let hi : Bool → List (Slot × Bool × LowGate) := fun b =>
    if regSize l.highWork = 0 then [] else [(.site4High, b, ph)]
  [(.load, false, S.load), (.qft1, true, S.qft1 W), (.qft2, false, S.qft2 D),
    (.subtract, false, S.subtract), (.qft2, true, S.qft2 D),
    (.cmpWide, false, Fw), (.cmpWide, true, Fw),
    (.cmpCarry, false, Fd), (.site3, false, p3), (.cmpCarry, true, Fd)] ++
  ((.cmpAccum, false, Fz) :: hi false ++
    [(.site4Low, false, pa), (.cmpLowM, false, Fa), (.cmpLow, true, F1), (.site4Low, false, pb),
      (.cmpAccum, true, Fz)]) ++
  ([(.cmpAccum, false, Fz), (.site4Low, true, pb), (.cmpLow, false, F1), (.cmpLowM, true, Fa),
      (.site4Low, true, pa)] ++ hi true ++ [(.cmpAccum, true, Fz)]) ++
  [(.qft5, false, S.qft5 W), (.unload, true, S.unload)]

end SiteProvider

/-- The primitive gates of the flag core outside its slot calls: Step 1/5 Hadamards, Step 3's one
phase gradient on `flagWordOf` and the flag flip, Step 4's two masked copies (no CNOT). -/
def coreSkeletonFlag (ctx : ArithmeticContext) : List LowGate :=
  [retainedHadamards ctx.work.active.qubits, phaseGradient (flagWordOf ctx) (-(ctx.N : ℤ)),
    .X ctx.flag, maskedCopy (coreLayout ctx), maskedCopy (coreLayout ctx),
    retainedHadamards ctx.work.active.qubits]

/-- **Site decomposition of the flag core** (any provider, any additive tally, no premise). -/
theorem lowTally_coreForFlag {α : Type*} [AddCommMonoid α] (f : LowGate → α) (S : SiteProvider)
    (ctx : ArithmeticContext) (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    lowTally f (S.coreForFlag ctx s) =
      ((S.callsFlag ctx).map fun c => lowTally f c.2.2).sum +
        ((coreSkeletonFlag ctx).map (lowTally f)).sum := by
  have hw : Step3.flagWord (ctx.data.grow 1).active ctx.flag s.flagOutside = flagWordOf ctx :=
    flagWord_eq_flagWordOf ctx s
  simp only [SiteProvider.coreForFlag, SiteProvider.stage3Flag, SiteProvider.stage4, load₂, subtract₂,
    Step3.step3FlagG, constantTranslationG, scaledTranslationG, fourierTranslate,
    computeCopyUncompute, streamedComparatorG, streamBodyG, splitTransferWithHighG, hw, lowTally_seq,
    lowTally_adj, SiteProvider.callsFlag, coreSkeletonFlag]
  by_cases h0 : regSize (coreLayout ctx).highWork = 0
  · simp only [h0, ↓reduceIte, splitTransferG, splitActions, fourierMulG, lowTally_seq, lowTally_adj,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
    abel
  · simp only [h0, ↓reduceIte, splitTransferRegionG, splitActions, fourierMulG, lowTally_seq,
      lowTally_adj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append]
    abel

/-- **The flag skeleton's census**: `2w` H, 5 X, `d+2` Phase, 0 CNOT, 2 Toffoli. -/
theorem census_coreSkeletonFlag (ctx : ArithmeticContext) :
    ((coreSkeletonFlag ctx).map census).sum =
      { h := 2 * ctx.work.width, x := 5, phase := ctx.data.width + 2, toffoli := 2 } := by
  have e : ctx.work.active.qubits.length = ctx.work.width := rfl
  simp only [coreSkeletonFlag, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    census_retainedHadamards, census_phaseGradient, census_maskedCopy, census_X,
    regSize_flagWordOf ctx, e]
  ext <;> simp
  omega

/-- The flag site list of a provider, labelled by `lab`. -/
def siteListFlag (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext) : List SiteEntry :=
  (S.callsFlag ctx).map fun c =>
    { slot := c.1, template := lab c.1, xw := (slotW ctx c.1).1, zw := (slotW ctx c.1).2,
      adj := c.2.1, gate := c.2.2 }

/-- **Lemma 15a for the flag core (census).** -/
theorem census_coreForFlag (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    census (S.coreForFlag ctx s) =
      ((siteListFlag S lab ctx).map fun e => census e.gate).sum +
        { h := 2 * ctx.work.width, x := 5, phase := ctx.data.width + 2, toffoli := 2 } := by
  rw [← census_coreSkeletonFlag ctx]
  have h := lowTally_coreForFlag censusAtom S ctx s
  rw [siteListFlag, List.map_map]
  exact h

/-- The slots of the flag core's calls. -/
def callSlotsFlag (hi : Bool) : List Slot :=
  [.load, .qft1, .qft2, .subtract, .qft2, .cmpWide, .cmpWide, .cmpCarry, .site3, .cmpCarry] ++
  (.cmpAccum :: (if hi then [.site4High] else []) ++
    [.site4Low, .cmpLowM, .cmpLow, .site4Low, .cmpAccum]) ++
  ([.cmpAccum, .site4Low, .cmpLow, .cmpLowM, .site4Low] ++ (if hi then [.site4High] else []) ++
    [.cmpAccum]) ++
  [.qft5, .unload]

theorem callsFlag_slots (S : SiteProvider) (ctx : ArithmeticContext) :
    (S.callsFlag ctx).map Prod.fst = callSlotsFlag (decide (regSize (coreLayout ctx).highWork ≠ 0)) := by
  by_cases h0 : regSize (coreLayout ctx).highWork = 0 <;>
    simp [SiteProvider.callsFlag, callSlotsFlag, h0]

/-- **The flag census rows in closed form** (`hybridRows` with `cmpWide` ×2 instead of ×4). -/
def hybridRowsFlag (lab : Slot → Template) (d w v : ℕ) : List (Slot × Template × ℕ × ℕ) :=
  (callSlotsFlag (decide (v ≠ 0))).map fun s => (s, lab s, (slotWidths d w v s).1, (slotWidths d w v s).2)

def hybridCallListFlag (lab : Slot → Template) (d w v : ℕ) : List (Template × ℕ × ℕ) :=
  (hybridRowsFlag lab d w v).map fun r => r.2

/-- **Lemma 15d for the flag core (rows).** -/
theorem siteListFlag_rows (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext)
    (hv : valuation ctx ≤ ctx.work.width) :
    (siteListFlag S lab ctx).map SiteEntry.row =
      hybridRowsFlag lab ctx.data.width ctx.work.width (valuation ctx) := by
  have e := callsFlag_slots S ctx
  rw [regSize_highWork ctx hv] at e
  rw [hybridRowsFlag, ← e, siteListFlag, List.map_map, List.map_map]
  rfl

/-- The `flagWordOf` slot certificate: the `cmpWide` call at the flag word is ForShor's object. -/
structure FlagForShor (S : SiteProvider) (lab : Slot → Template) (L : PhaseProductLowerer)
    (pl : PolicyPools) (ctx : ArithmeticContext) : Prop where
  cmpWide : ForShorSlot L pl lab ctx .cmpWide (S.cmpWide (flagWordOf ctx))

/-- **Lemma 15a for the flag core (objects).** -/
theorem siteListFlag_forShor {S : SiteProvider} {lab : Slot → Template} {L : PhaseProductLowerer}
    {pl : PolicyPools} {ctx : ArithmeticContext} (h : SlotsForShor S lab L pl ctx)
    (hf : FlagForShor S lab L pl ctx) :
    ∀ e ∈ siteListFlag S lab ctx, IsForShorAt L pl e.template e.xw e.zw e.gate := by
  suffices H : ∀ c ∈ S.callsFlag ctx, ForShorSlot L pl lab ctx c.1 c.2.2 by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact H c hc
  by_cases h0 : regSize (coreLayout ctx).highWork = 0
  · simp only [SiteProvider.callsFlag, h0, ↓reduceIte, List.forall_mem_cons,
      List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.load, h.qft1, h.qft2, h.subtract, h.qft2, hf.cmpWide, hf.cmpWide,
      h.cmpCarry, h.site3 _, h.cmpCarry, h.cmpAccum, h.site4Low _, h.cmpLowM, h.cmpLow, h.site4Low _,
      h.cmpAccum, h.cmpAccum, h.site4Low _, h.cmpLow, h.cmpLowM, h.site4Low _, h.cmpAccum, h.qft5,
      h.unload⟩
  · simp only [SiteProvider.callsFlag, h0, ↓reduceIte, List.forall_mem_cons,
      List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.load, h.qft1, h.qft2, h.subtract, h.qft2, hf.cmpWide, hf.cmpWide,
      h.cmpCarry, h.site3 _, h.cmpCarry, h.cmpAccum, h.site4High h0 _, h.site4Low _, h.cmpLowM,
      h.cmpLow, h.site4Low _, h.cmpAccum, h.cmpAccum, h.site4Low _, h.cmpLow, h.cmpLowM,
      h.site4Low _, h.site4High h0 _, h.cmpAccum, h.qft5, h.unload⟩

/-- The policy (and balanced) provider's `cmpWide` at the flag word is ForShor's `qft` (d+2). -/
theorem policyCT_flagForShor {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (hw : 0 < ctx.work.width)
    {S : SiteProvider} {lab : Slot → Template} (hS : S.cmpWide = scaledCT (policyMiddle L pl) 1)
    (hl : lab .cmpWide = .qft) : FlagForShor S lab L pl ctx := by
  refine ⟨?_⟩
  unfold ForShorSlot
  rw [hS, hl]
  exact qft_forShor (qftOK_of_pools hpl.not_flagWordOf (hfit.ct_flagWord hpl hw))
    (by rw [regSize_flagWordOf]; rfl)

/-! ## 2048 rows (kernel) -/

/-- **Policy provider, flag Step 3, `w = 2347`**: `cmpWide (2050)` ×2 (was ×4); every other row as
`policyRows_2347`. -/
theorem policyRowsFlag_2347 :
    tabulate (hybridRowsFlag policyLabels 2048 2347 0) =
      [((.load, .cphaseProduct, 2049, 2348), 1), ((.qft1, .qft, 2347, 0), 1),
        ((.qft2, .qft, 2049, 0), 2), ((.subtract, .phaseProduct, 2348, 2050), 1),
        ((.cmpWide, .qft, 2050, 0), 2), ((.cmpCarry, .qft, 2049, 0), 2),
        ((.site3, .phaseProduct, 2, 2050), 1), ((.cmpAccum, .qft, 2049, 0), 4),
        ((.site4Low, .phaseProduct, 2348, 2050), 4), ((.cmpLowM, .scaledQft, 2347, 0), 2),
        ((.cmpLow, .qft, 2347, 0), 2), ((.qft5, .qft, 2347, 0), 1),
        ((.unload, .cphaseProduct, 2050, 2348), 1)] := by decide

theorem balancedRowsFlag_2347 :
    tabulate (hybridRowsFlag balancedLabels 2048 2347 0) =
      [((.load, .balancedCPhaseProduct, 2049, 2348), 1), ((.qft1, .qft, 2347, 0), 1),
        ((.qft2, .qft, 2049, 0), 2), ((.subtract, .balancedPhaseProduct, 2348, 2050), 1),
        ((.cmpWide, .qft, 2050, 0), 2), ((.cmpCarry, .qft, 2049, 0), 2),
        ((.site3, .phaseProduct, 2, 2050), 1), ((.cmpAccum, .qft, 2049, 0), 4),
        ((.site4Low, .balancedPhaseProduct, 2348, 2050), 4), ((.cmpLowM, .scaledQft, 2347, 0), 2),
        ((.cmpLow, .qft, 2347, 0), 2), ((.qft5, .qft, 2347, 0), 1),
        ((.unload, .balancedCPhaseProduct, 2050, 2348), 1)] := by decide

theorem balancedRowsFlag_2153 :
    tabulate (hybridRowsFlag balancedLabels 2048 2153 0) =
      [((.load, .balancedCPhaseProduct, 2049, 2154), 1), ((.qft1, .qft, 2153, 0), 1),
        ((.qft2, .qft, 2049, 0), 2), ((.subtract, .balancedPhaseProduct, 2154, 2050), 1),
        ((.cmpWide, .qft, 2050, 0), 2), ((.cmpCarry, .qft, 2049, 0), 2),
        ((.site3, .phaseProduct, 2, 2050), 1), ((.cmpAccum, .qft, 2049, 0), 4),
        ((.site4Low, .balancedPhaseProduct, 2154, 2050), 4), ((.cmpLowM, .scaledQft, 2153, 0), 2),
        ((.cmpLow, .qft, 2153, 0), 2), ((.qft5, .qft, 2153, 0), 1),
        ((.unload, .balancedCPhaseProduct, 2050, 2154), 1)] := by decide

/-- 24 calls per round for odd `N` (26 for `hybridRows`). -/
theorem hybridRowsFlag_length (lab : Slot → Template) (d w : ℕ) :
    (hybridRowsFlag lab d w 0).length = 24 ∧ (hybridRows lab d w 0).length = 26 := by
  simp [hybridRowsFlag, hybridRows, callSlotsFlag, callSlots]

#print axioms flagWord_eq_flagWordOf
#print axioms CoreSitesFit.ct_flagWord
#print axioms CmpApproxSitesFit.flagWord
#print axioms policyProvider_flagSlot
#print axioms balancedProvider_flagSlot
#print axioms policyProvider_flagWalk
#print axioms balancedProvider_flagWalk
#print axioms policyProvider_flagFoot
#print axioms SiteProvider.coreFlag_eval
#print axioms SiteProvider.coreFlag_eq_core
#print axioms SiteProvider.coreForFlag_preserves_pools
#print axioms SiteProvider.coreForFlag_error_stacked
#print axioms SiteProvider.stage3Flag_withCmp_error
#print axioms SiteProvider.stage3Flag_leadingCmp_error
#print axioms cmpAllowanceFlag_eq
#print axioms SiteProvider.coreForFlag_walk
#print axioms SiteProvider.coreFlag_peak
#print axioms SiteProvider.coreFlag_peak_eq_core_peak
#print axioms SiteProvider.coreForFlag_ownedFoot
#print axioms SiteProvider.coreFlag_reach
#print axioms SiteProvider.coreFlag_excludes_scratch
#print axioms SiteProvider.lowCoreFlag
#print axioms SiteProvider.lowCoreFlagExact
#print axioms lowTally_coreForFlag
#print axioms census_coreSkeletonFlag
#print axioms census_coreForFlag
#print axioms siteListFlag_rows
#print axioms siteListFlag_forShor
#print axioms policyCT_flagForShor
#print axioms policyRowsFlag_2347
#print axioms balancedRowsFlag_2347
#print axioms balancedRowsFlag_2153
#print axioms hybridRowsFlag_length

end Hybrid
