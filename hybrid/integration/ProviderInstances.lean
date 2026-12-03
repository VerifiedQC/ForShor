import ProviderCore
import ApproxPolicyPeakCore
import Hybrid.BalancedMiddle
import Hybrid.PolicyQFT

/-!
# Instances of the site provider

(a) **Policy** (`policyProvider L pl r`): every slot is the policy middle's (`scaledCT pm 1`,
    `scaledCT pm`, `pm` with `pm = policyMiddle L pl`) and the roots are `PolicyRoot.circuit`.
    `hybridCoreWithFor … = (policyProvider L pl r).coreFor …` **by `rfl`**. From `CoreSitesFit`
    the obligations are discharged (`policyProvider_exact`, `_foot`, `_walks`) and today's
    theorems are recovered from the generic ones: `hybridCoreWith_eval'`, `_pools_clean'`,
    `_peak'` (with `policyTerms_total`: the generic term is `hybridPhasePeaks`), `_support'`,
    `_excludes_scratch'`, `_reach'`, `_walk_frame'`, and `hybridLowCore'`. The old policy-free
    `hybridCoreFor` (CorePhases) is the diagonal instance too (`hybridCoreFor_eq_provider`).

(b) **Balanced** (`balancedProvider L R pl r`): `balancedPolicyMiddle L R pl`
    in the Step 4 product slot and `PolicyRoot.balancedCircuit R` in the three roots; the
    transforms and P3 stay on `policyMiddle` (lemma 10 and the P3 choice of `Hybrid/BalancedMiddle.lean`). Exact, foot and
    walks discharged from the components of `Hybrid/BalancedMiddle.lean` under the **same** premises as (a); the product and root
    terms are `2 + Rec.sitePeak L R …` at the grown widths and the pool capacities.

(c) **QFT providers** for the `work` / `data` families:
    * ForShor's policy QFT `scaledCT pm 1` (lemma 10: it *is* `lowerQFTPlan (Policy.qftPlan …)`,
      `policyQFT_eq_lowerQFTPlan`), exact;
    * the hybrid's approximate CT `approxCTWith pm t` (lemma 8): `QFTErrorOn` with
      `ctBound (regSize r) t` (`approxCTWith_qftErrorOn`), walk `approxQftPeak L t`;
    * ApproxQFT's lowered leading-bit transform `aqftSlot t r = lowerPlan (leadingPlan r t)`
      (direct `CPhase` rotations, no workspace): `QFTErrorOn` with `ctBound` on **every** code
      (`ct_error`), `ownedFoot ⊆ r`, walk term `0`.
    The `comparator` family has per-member slots (`cmpWide`, `cmpCarry`, `cmpAccum`, `cmpLow`,
    `cmpScaled`). The first four may be replaced (`SiteProvider.withCmp`) by any slots whose stage
    is within a `GateErrorOn` bound of the exact stage (the per-member form;
    `SiteProvider.coreFor_error_stacked`); the scaled `a = -M` member `cmpScaled` is never replaced
    and stays exact.

Stacking is `S.withQFT q1 q2 q5`, the error the per-family sum (`SiteProvider.core_error`).
`approxHybridCoreWithFor … = ((policyProvider L pl r).withQFT (approxCTWith pm t1) …).coreFor …`
by `rfl`, and lemma 8's error theorem is recovered (`approxHybridCoreWith_error'`).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Fit of the core's calls, from `CoreSitesFit` -/

namespace CoreSitesFit

variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
  (hfit : CoreSitesFit L ctx pl)
include hfit

private theorem call {p : Reg × Reg} (hp : p ∈ coreCalls ctx) : PoolFit L pl p.1 p.2 :=
  hfit p (List.mem_append_right _ hp)

private theorem stream {p : Reg × Reg} (hp : p ∈ streamSites (coreLayout ctx)) :
    PoolFit L pl p.1 p.2 :=
  call hfit (List.mem_append_left _ (List.mem_append_right _ hp))

theorem ct_work : ∀ p ∈ ctSplits ctx.work.active, PoolFit L pl p.1 p.2 :=
  fun _ hp => call hfit (List.mem_append_right _ hp)

theorem ct_carry : ∀ p ∈ ctSplits (dataCarry ctx), PoolFit L pl p.1 p.2 :=
  fun _ hp => call hfit (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hp))))

theorem ct_wide : ∀ p ∈ ctSplits (wideOf ctx), PoolFit L pl p.1 p.2 :=
  fun _ hp => call hfit (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_left _ hp))))

theorem ct_accum : ∀ p ∈ ctSplits (coreLayout ctx).accum, PoolFit L pl p.1 p.2 :=
  fun _ hp => stream hfit (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))

theorem ct_low : ∀ p ∈ ctSplits (coreLayout ctx).lowWork, PoolFit L pl p.1 p.2 :=
  fun _ hp => stream hfit (List.mem_append_left _ (List.mem_append_right _ hp))

theorem p3 : PoolFit L pl (qubitReg ctx.flag) (dataCarry ctx) :=
  call hfit (p := (qubitReg ctx.flag, dataCarry ctx)) (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton_self _))))))

theorem pLow : PoolFit L pl (coreLayout ctx).lowWork (coreLayout ctx).accum :=
  stream hfit (p := ((coreLayout ctx).lowWork, (coreLayout ctx).accum)) (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))

theorem pHigh : regSize (coreLayout ctx).highWork ≠ 0 →
    PoolFit L pl (coreLayout ctx).highWork (coreLayout ctx).accum := fun h =>
  stream hfit (p := ((coreLayout ctx).highWork, (coreLayout ctx).accum))
    (List.mem_append_right _ (by simp only [h, ↓reduceIte]; exact List.mem_singleton_self _))

end CoreSitesFit

/-! ## The policy transform satisfies the law -/

/-- `scaledCT (policyMiddle L pl) a r` is the scaled DFT `a` (odd) on the pool code wherever its
splits fit (via `fitMiddle`, lemma 2). -/
theorem policy_ct_law {L : PhaseProductLowerer} (hP : L.policy.Admissible) (pl : PolicyPools) {a : ℤ}
    (ha : Odd a) {r : Reg} (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2)
    (hst : WriteStable r pl.code) :
    ScaledLaw Model.qs pl.code (scaledCT (policyMiddle L pl) a r) a r := by
  rw [scaledCT_policy_eq L pl a r hfit coreFallback]
  exact scaledCT_law Model.qs (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact)
    ha hst

theorem QFTErrorOn.of_gateErrorOn {code : Model.ModelBasis → Prop} {q T : LowGate} {r : Reg}
    {ε : ℚ} (h : GateErrorOn (retainedCode code) q T ε) (hT : ScaledLaw Model.qs code T 1 r) :
    QFTErrorOn code q r ε := by
  intro ψ hψ
  rw [← law_forward_on (ExtReg.ofReg r) hT (fun _ h => h) ψ hψ]
  exact h ψ hψ

/-! ## Base-set facts -/

section Base
variable {ctx : ArithmeticContext}

theorem wideOf_sub_hybridBase (hw : 0 < ctx.work.width) :
    regQubitSet (wideOf ctx) ⊆ hybridBase ctx := by
  intro q hq
  rcases mem_wideOf (QubitCount.mem_regQubitSet.mp hq) with h | h
  · exact dataCarry_sub_hybridBase (QubitCount.mem_regQubitSet.mpr h)
  · exact h ▸ work_mem_hybridBase (step3Helper_mem_work ctx hw)

theorem flagReg_sub_hybridBase : regQubitSet (qubitReg ctx.flag) ⊆ hybridBase ctx := by
  intro q hq
  rw [QubitCount.mem_regQubitSet] at hq
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
  exact hq ▸ flag_mem_hybridBase

end Base

/-! ## (a) The policy provider -/

/-- **Today's policy core as a provider.** -/
def policyProvider (L : PhaseProductLowerer) (pl : PolicyPools) {ctx : ArithmeticContext}
    (r : PolicyPhases L ctx pl) : SiteProvider where
  qft1 := scaledCT (policyMiddle L pl) 1
  qft2 := scaledCT (policyMiddle L pl) 1
  qft5 := scaledCT (policyMiddle L pl) 1
  cmpWide := scaledCT (policyMiddle L pl) 1
  cmpCarry := scaledCT (policyMiddle L pl) 1
  cmpAccum := scaledCT (policyMiddle L pl) 1
  cmpLow := scaledCT (policyMiddle L pl) 1
  cmpScaled := scaledCT (policyMiddle L pl)
  site3 := policyMiddle L pl
  site4 := policyMiddle L pl
  load := r.load.circuit
  subtract := r.subtract.circuit
  unload := r.unload.circuit

/-- The old policy-free core (`CorePhases` roots, one middle) as a provider: the diagonal. -/
def diagonalProvider (middle : Middle) {ctx : ArithmeticContext} (p : CorePhases ctx) :
    SiteProvider where
  qft1 := scaledCT middle 1
  qft2 := scaledCT middle 1
  qft5 := scaledCT middle 1
  cmpWide := scaledCT middle 1
  cmpCarry := scaledCT middle 1
  cmpAccum := scaledCT middle 1
  cmpLow := scaledCT middle 1
  cmpScaled := scaledCT middle
  site3 := middle
  site4 := middle
  load := p.load.circuit
  subtract := p.subtract.circuit
  unload := p.unload.circuit

section PolicyRfl
variable (L : PhaseProductLowerer) (ctx : ArithmeticContext)
  (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (pl : PolicyPools)
  (r : PolicyPhases L ctx pl)

theorem hybridCoreWithFor_eq_provider :
    hybridCoreWithFor L ctx s pl r = (policyProvider L pl r).coreFor ctx s := rfl

theorem hybridCoreWith_eq_provider {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (r : PolicyPhases L (configContext cfg) pl) :
    hybridCoreWith L cfg profile pl r = (policyProvider L pl r).core cfg profile := rfl

theorem approxHybridCoreWithFor_eq_provider (t1 t2 t5 : ℕ) :
    approxHybridCoreWithFor L ctx s pl r t1 t2 t5 =
      ((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5)).coreFor ctx s :=
  rfl

theorem approxHybridCoreWith_eq_provider {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (r : PolicyPhases L (configContext cfg) pl)
    (t1 t2 t5 : ℕ) :
    approxHybridCoreWith L cfg profile pl r t1 t2 t5 =
      ((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5)).core cfg profile :=
  rfl

theorem hybridCoreFor_eq_provider (middle : Middle) (p : CorePhases ctx) :
    hybridCoreFor ctx s middle p = (diagonalProvider middle p).coreFor ctx s := rfl

end PolicyRfl

section Policy
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **Exactness of the policy provider** from `CoreSitesFit` (`hodd` is the stream admission's
oddness of `M`, a theorem for every configuration). -/
theorem policyProvider_exact (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) (hodd : Odd (oddPart ctx : ℤ)) :
    (policyProvider L pl r).Exact ctx pl where
  qft1 := policy_ct_law hP pl (by decide) hfit.ct_work hpl.work_writeStable
  qft2 := policy_ct_law hP pl (by decide) hfit.ct_carry hpl.dataCarry_writeStable
  qft5 := policy_ct_law hP pl (by decide) hfit.ct_work hpl.work_writeStable
  cmpWide := policy_ct_law hP pl (by decide) hfit.ct_wide hpl.wideOf_writeStable
  cmpCarry := policy_ct_law hP pl (by decide) hfit.ct_carry hpl.dataCarry_writeStable
  cmpAccum := policy_ct_law hP pl (by decide) hfit.ct_accum hpl.accum_writeStable
  cmpLow := policy_ct_law hP pl (by decide) hfit.ct_low hpl.lowWork_writeStable
  cmpLowM := policy_ct_law hP pl hodd.neg hfit.ct_low hpl.lowWork_writeStable
  site3 := policyMiddle_exact L hP pl _ _ hfit.p3
  site4Low := policyMiddle_exact L hP pl _ _ hfit.pLow
  site4High := fun h => policyMiddle_exact L hP pl _ _ (hfit.pHigh h)
  load := r.load.rootLaw hP
  subtract := r.subtract.rootLaw hP
  unload := r.unload.rootLaw hP

private theorem rootFoot_some {A : Finset ℕ} {x z : Reg} {c : ℕ}
    (h : A ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset ∪
      (some c).toFinset) : A ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.wires ∪ {c} := by
  intro q hq
  have h' := h hq
  simp only [Finset.mem_union, List.mem_toFinset, Option.toFinset_some, Finset.mem_singleton,
    PolicyPools.mem_wires] at h' ⊢
  tauto

private theorem rootFoot_none {A : Finset ℕ} {x z : Reg}
    (h : A ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset ∪
      (none : Option ℕ).toFinset) : A ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.wires := by
  intro q hq
  have h' := h hq
  simp only [Finset.mem_union, List.mem_toFinset, Option.toFinset_none, Finset.notMem_empty,
    or_false, PolicyPools.mem_wires] at h' ⊢
  tauto

/-- **Footprint of the policy provider** (no premise). -/
theorem policyProvider_foot (F : PhaseProductLowerer.Facts L) (r : PolicyPhases L ctx pl) : (policyProvider L pl r).Foot ctx pl.wires where
  qft1 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  qft2 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  qft5 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpWide := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpCarry := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpAccum := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpLow := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpLowM := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) _ _
  site3 := policyMiddle_ownedFootIn L F pl _ _
  site4Low := policyMiddle_ownedFootIn L F pl _ _
  site4High := fun _ => policyMiddle_ownedFootIn L F pl _ _
  load := rootFoot_some (r.load.circuit_ownedFoot F)
  subtract := rootFoot_none (r.subtract.circuit_ownedFoot F)
  unload := rootFoot_some (r.unload.circuit_ownedFoot F)

/-- The policy provider's terms: `pp = need` at the grown widths for every product and
root, `Rec.qftPeakOf need` for every transform. -/
def policyTermsOf (need : ℕ → ℕ → ℕ) (ctx : ArithmeticContext) : CoreTerms where
  load := 2 + need (regSize ctx.data.active + 1) (regSize ctx.work.active + 1)
  qft1 := Rec.qftPeakOf need (regSize ctx.work.active)
  qft2 := Rec.qftPeakOf need (regSize (dataCarry ctx))
  subtract := 2 + need (regSize ctx.work.active + 1) (regSize (dataCarry ctx) + 1)
  cmpWide := Rec.qftPeakOf need (regSize (wideOf ctx))
  cmpCarry := Rec.qftPeakOf need (regSize (dataCarry ctx))
  site3 := 2 + need (regSize (qubitReg ctx.flag) + 1) (regSize (dataCarry ctx) + 1)
  cmpAccum := Rec.qftPeakOf need (regSize (coreLayout ctx).accum)
  site4Low := 2 + need (regSize (coreLayout ctx).lowWork + 1)
    (regSize (coreLayout ctx).accum + 1)
  cmpLowM := Rec.qftPeakOf need (regSize (coreLayout ctx).lowWork)
  cmpLow := Rec.qftPeakOf need (regSize (coreLayout ctx).lowWork)
  site4High := 2 + need (regSize (coreLayout ctx).highWork + 1)
    (regSize (coreLayout ctx).accum + 1)
  unload := 2 + need (regSize (dataCarry ctx) + 1) (regSize ctx.work.active + 1)
  qft5 := Rec.qftPeakOf need (regSize ctx.work.active)


/-- The policy provider's terms (band D-form; `policyTermsOf (Rec.peakReserve P)`): `pp = Rec.peakReserve P` at the grown widths for every product and
root, `Rec.qftPeak P` for every transform. -/
def policyTerms (P : ShorLoweringPolicy) (ctx : ArithmeticContext) : CoreTerms where
  load := 2 + Rec.peakReserve P (regSize ctx.data.active + 1) (regSize ctx.work.active + 1)
  qft1 := Rec.qftPeak P (regSize ctx.work.active)
  qft2 := Rec.qftPeak P (regSize (dataCarry ctx))
  subtract := 2 + Rec.peakReserve P (regSize ctx.work.active + 1) (regSize (dataCarry ctx) + 1)
  cmpWide := Rec.qftPeak P (regSize (wideOf ctx))
  cmpCarry := Rec.qftPeak P (regSize (dataCarry ctx))
  site3 := 2 + Rec.peakReserve P (regSize (qubitReg ctx.flag) + 1) (regSize (dataCarry ctx) + 1)
  cmpAccum := Rec.qftPeak P (regSize (coreLayout ctx).accum)
  site4Low := 2 + Rec.peakReserve P (regSize (coreLayout ctx).lowWork + 1)
    (regSize (coreLayout ctx).accum + 1)
  cmpLowM := Rec.qftPeak P (regSize (coreLayout ctx).lowWork)
  cmpLow := Rec.qftPeak P (regSize (coreLayout ctx).lowWork)
  site4High := 2 + Rec.peakReserve P (regSize (coreLayout ctx).highWork + 1)
    (regSize (coreLayout ctx).accum + 1)
  unload := 2 + Rec.peakReserve P (regSize (dataCarry ctx) + 1) (regSize ctx.work.active + 1)
  qft5 := Rec.qftPeak P (regSize ctx.work.active)


theorem policyTerms_eq_policyTermsOf (P : ShorLoweringPolicy) (ctx : ArithmeticContext) :
    policyTerms P ctx = policyTermsOf (Rec.peakReserve P) ctx := rfl

/-- **Walks of the policy provider** (`scaledCT_fact'`, `policyMiddle_fact`, `circuit_fact`). -/
theorem policyProvider_walks (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) (hw : 0 < ctx.work.width) :
    (policyProvider L pl r).Walks ctx L.policy.negation (policyTermsOf F.peak.need ctx) := by
  have hpool := hybridBase_pools hpl
  have ct := fun {r'} (h : ∀ p ∈ ctSplits r', PoolFit L pl p.1 p.2) (hr : regQubitSet r' ⊆ hybridBase ctx)
      (a : ℤ) => scaledCT_fact' hP F pl hpool a (ctSplitsFit_of_forall _ _ h) hr
  exact
    { qft1 := ct hfit.ct_work work_sub_hybridBase 1
      qft2 := ct hfit.ct_carry dataCarry_sub_hybridBase 1
      qft5 := ct hfit.ct_work work_sub_hybridBase 1
      cmpWide := ct hfit.ct_wide (wideOf_sub_hybridBase hw) 1
      cmpCarry := ct hfit.ct_carry dataCarry_sub_hybridBase 1
      cmpAccum := ct hfit.ct_accum accum_sub_hybridBase 1
      cmpLowM := ct hfit.ct_low lowWork_sub_hybridBase _
      cmpLow := ct hfit.ct_low lowWork_sub_hybridBase 1
      site3 := fun θ => policyMiddle_fact hP F pl hfit.p3 θ flagReg_sub_hybridBase
        dataCarry_sub_hybridBase hpool
      site4Low := fun θ => policyMiddle_fact hP F pl hfit.pLow θ lowWork_sub_hybridBase
        accum_sub_hybridBase hpool
      site4High := fun h θ => policyMiddle_fact hP F pl (hfit.pHigh h) θ highWork_sub_hybridBase
        accum_sub_hybridBase hpool
      load := PolicyRoot.circuit_fact hP F r.load (fun _ h => Option.some.inj h ▸ ctrl_mem_hybridBase)
        data_sub_hybridBase work_sub_hybridBase hpool
      subtract := PolicyRoot.circuit_fact hP F r.subtract (fun _ h => absurd h (by simp))
        work_sub_hybridBase dataCarry_sub_hybridBase hpool
      unload := PolicyRoot.circuit_fact hP F r.unload (fun _ h => Option.some.inj h ▸ ctrl_mem_hybridBase)
        dataCarry_sub_hybridBase work_sub_hybridBase hpool }

/-- **The generic term of the policy provider is `hybridPhasePeaks`.** -/
theorem policyTerms_total (need : ℕ → ℕ → ℕ) (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width) :
    (policyTermsOf need ctx).total (coreLayout ctx).highWork =
      (hybridPhasePeaksOf need ctx.data.width ctx.work.width (valuation ctx)).foldr max 0 := by
  have e1 : regSize ctx.data.active = ctx.data.width := rfl
  have e2 : regSize ctx.work.active = ctx.work.width := rfl
  have e3 : regSize (dataCarry ctx) = ctx.data.width + 1 := regSize_dataCarry ctx
  have e4 : regSize (wideOf ctx) = ctx.data.width + 2 := regSize_wideOf ctx hw
  have e5 := regSize_accum ctx
  have e6 := regSize_lowWork ctx
  have e7 := regSize_highWork ctx hv
  have e8 : regSize (qubitReg ctx.flag) = 1 := rfl
  simp only [CoreTerms.total, bodyTerm, policyTermsOf, e1, e2, e3, e4, e5, e6, e7, e8,
    hybridPhasePeaksOf, siteTermsOf, List.cons_append, List.nil_append, List.foldr, Nat.add_assoc,
    Nat.reduceAdd]
  by_cases hv0 : valuation ctx = 0
  · simp only [hv0, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    apply le_antisymm <;> simp only [max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]
  · have hv' : 0 < valuation ctx := Nat.pos_of_ne_zero hv0
    simp only [hv0, hv', ↓reduceIte]
    apply le_antisymm <;> simp only [max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

end Policy

/-! ### Today's theorems, recovered from the generic ones -/

theorem policyProvider_exact_cfg {L : PhaseProductLowerer} {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hP : L.policy.Admissible)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl) :
    (policyProvider L pl r).Exact (configContext cfg) pl :=
  policyProvider_exact hP hpl hfit r (coreLayout_admitted cfg profile).odd

section Recover
variable {L : PhaseProductLowerer} (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP hpl hfit


/-- `hybridCoreWith_eval` (lemma 7) from `SiteProvider.core_eval`, same premises. -/
theorem hybridCoreWith_eval' (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  rw [hybridCoreWith_eq_provider]
  exact SiteProvider.core_eval cfg profile pl hpl (policyProvider_exact_cfg cfg profile pl r hP hpl hfit)
    iso hcap hψ

theorem hybridCoreWith_pools_clean' (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ ∈
      retainedCode pl.code := by
  rw [hybridCoreWith_eq_provider]
  exact SiteProvider.core_pools_clean cfg profile (policyProvider_exact_cfg cfg profile pl r hP hpl hfit)
    hpl iso hcap hψ

end Recover

section RecoverPeak
variable {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit

/-- `hybridCoreWith_peak` (lemma 12) from `SiteProvider.core_peak`, same premises. -/
theorem hybridCoreWith_peak' :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg))).foldr max 0 := by
  rw [hybridCoreWith_eq_provider, SiteProvider.core_peak cfg profile
    (policyProvider_walks hP F hpl hfit r (configContext_work_pos cfg profile)),
    policyTerms_total F.peak.need (configContext_work_pos cfg profile) (configContext_valuation_le cfg)]

theorem hybridCoreWith_walk_frame' {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (hybridCoreWith L cfg profile pl r)
      ((hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg))).foldr max 0) := by
  rw [← policyTerms_total F.peak.need (configContext_work_pos cfg profile) (configContext_valuation_le cfg),
    hybridCoreWith_eq_provider]
  exact SiteProvider.core_walk_frame cfg profile
    (policyProvider_walks hP F hpl hfit r (configContext_work_pos cfg profile))
    (policyProvider_foot F r) hpl hL

/-- `hybridLowCore` as the generic `SiteProvider.lowCore`; same gate, error and term. -/
noncomputable def hybridLowCore' (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) : LowCore L.policy :=
  SiteProvider.lowCore (policyProvider L pl r) L.policy cfg profile pl hpl (policyTermsOf F.peak.need (configContext cfg))
    (policyProvider_walks hP F hpl hfit r (configContext_work_pos cfg profile))
    (policyProvider_foot F r) iso hcap (policyProvider_exact_cfg cfg profile pl r hP hpl hfit) hK

theorem hybridLowCore'_gate (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) :
    (hybridLowCore' hP F cfg profile pl hpl hfit r iso hcap hK).gate = hybridCoreWith L cfg profile pl r :=
  rfl

theorem hybridLowCore'_term (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) :
    (hybridLowCore' hP F cfg profile pl hpl hfit r iso hcap hK).term =
      (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg))).foldr max 0 :=
  policyTerms_total F.peak.need (configContext_work_pos cfg profile) (configContext_valuation_le cfg)

omit hP hfit in
theorem hybridCoreWith_support' :
    (hybridCoreWith L cfg profile pl r).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset := by
  rw [hybridCoreWith_eq_provider]
  exact SiteProvider.core_support cfg profile (policyProvider_foot F r) hpl

omit hP hfit in
theorem hybridCoreWith_reach' :
    reach (hybridCoreWith L cfg profile pl r) ⊆ (coreOwned (configContext cfg)).toFinset := by
  rw [hybridCoreWith_eq_provider]
  exact SiteProvider.core_reach cfg profile (policyProvider_foot F r) hpl

omit hP hfit in
theorem hybridCoreWith_excludes_scratch' (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (hybridCoreWith L cfg profile pl r).usedQubits
      (configContext cfg).scratch.ownedQubits.toFinset := by
  rw [hybridCoreWith_eq_provider]
  exact SiteProvider.core_excludes_scratch cfg profile (policyProvider_foot F r) hpl iso

end RecoverPeak

/-! ## (b) The balanced provider -/

/-- **The balanced-aware core as a provider**: the balanced middle in the Step 4 product slot and
the balanced roots; transforms and P3 on `policyMiddle`. -/
def balancedProvider (L : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)
    {ctx : ArithmeticContext} (r : PolicyPhases L ctx pl) : SiteProvider where
  qft1 := scaledCT (policyMiddle L pl) 1
  qft2 := scaledCT (policyMiddle L pl) 1
  qft5 := scaledCT (policyMiddle L pl) 1
  cmpWide := scaledCT (policyMiddle L pl) 1
  cmpCarry := scaledCT (policyMiddle L pl) 1
  cmpAccum := scaledCT (policyMiddle L pl) 1
  cmpLow := scaledCT (policyMiddle L pl) 1
  cmpScaled := scaledCT (policyMiddle L pl)
  site3 := policyMiddle L pl
  site4 := balancedPolicyMiddle L R pl
  load := r.load.balancedCircuit R
  subtract := r.subtract.balancedCircuit R
  unload := r.unload.balancedCircuit R

section Balanced
variable {L : PhaseProductLowerer} (R : Balanced.Rule) {ctx : ArithmeticContext} {pl : PolicyPools}

/-- On equal-width sites the balanced provider's root is the policy root (`Hybrid/BalancedMiddle.lean`,
`balancedCircuit_eq_circuit_of_width`); the transforms are literally the policy provider's. -/
theorem balancedProvider_cmpScaled (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).cmpScaled = (policyProvider L pl r).cmpScaled := rfl

theorem balancedProvider_exact (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) (hodd : Odd (oddPart ctx : ℤ)) :
    (balancedProvider L R pl r).Exact ctx pl where
  qft1 := policy_ct_law hP pl (by decide) hfit.ct_work hpl.work_writeStable
  qft2 := policy_ct_law hP pl (by decide) hfit.ct_carry hpl.dataCarry_writeStable
  qft5 := policy_ct_law hP pl (by decide) hfit.ct_work hpl.work_writeStable
  cmpWide := policy_ct_law hP pl (by decide) hfit.ct_wide hpl.wideOf_writeStable
  cmpCarry := policy_ct_law hP pl (by decide) hfit.ct_carry hpl.dataCarry_writeStable
  cmpAccum := policy_ct_law hP pl (by decide) hfit.ct_accum hpl.accum_writeStable
  cmpLow := policy_ct_law hP pl (by decide) hfit.ct_low hpl.lowWork_writeStable
  cmpLowM := policy_ct_law hP pl hodd.neg hfit.ct_low hpl.lowWork_writeStable
  site3 := policyMiddle_exact L hP pl _ _ hfit.p3
  site4Low := balancedPolicyMiddle_exact L R pl hP _ _ hfit.pLow
  site4High := fun h => balancedPolicyMiddle_exact L R pl hP _ _ (hfit.pHigh h)
  load := fun _ hb => r.load.balancedCircuit_ket hP R hb
  subtract := fun _ hb => r.subtract.balancedCircuit_ket hP R hb
  unload := fun _ hb => r.unload.balancedCircuit_ket hP R hb

theorem balancedProvider_foot (F : PhaseProductLowerer.Facts L) (r : PolicyPhases L ctx pl) :
    (balancedProvider L R pl r).Foot ctx pl.wires where
  qft1 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  qft2 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  qft5 := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpWide := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpCarry := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpAccum := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpLow := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) 1 _
  cmpLowM := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) _ _
  site3 := policyMiddle_ownedFootIn L F pl _ _
  site4Low := balancedPolicyMiddle_ownedFootIn L R pl F _ _
  site4High := fun _ => balancedPolicyMiddle_ownedFootIn L R pl F _ _
  load := rootFoot_some (r.load.balancedCircuit_ownedFoot F R)
  subtract := rootFoot_none (r.subtract.balancedCircuit_ownedFoot F R)
  unload := rootFoot_some (r.unload.balancedCircuit_ownedFoot F R)

/-- The balanced provider's terms: `2 + sitePeakL F R` (ForShor's balanced site budget at the
grown widths and the pool capacities) at the roots and the Step 4 products, the policy terms
elsewhere. -/
def balancedTermsOf (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L)
    (R : Balanced.Rule) (ctx : ArithmeticContext) (pl : PolicyPools) : CoreTerms :=
  { policyTermsOf F.peak.need ctx with
    load := 2 + sitePeakL F R (regSize ctx.data.active + 1) (regSize pl.X - 1)
      (regSize ctx.work.active + 1) (regSize pl.Z - 1)
    subtract := 2 + sitePeakL F R (regSize ctx.work.active + 1) (regSize pl.X - 1)
      (regSize (dataCarry ctx) + 1) (regSize pl.Z - 1)
    site4Low := 2 + sitePeakL F R (regSize (coreLayout ctx).lowWork + 1) (regSize pl.X - 1)
      (regSize (coreLayout ctx).accum + 1) (regSize pl.Z - 1)
    site4High := 2 + sitePeakL F R (regSize (coreLayout ctx).highWork + 1) (regSize pl.X - 1)
      (regSize (coreLayout ctx).accum + 1) (regSize pl.Z - 1)
    unload := 2 + sitePeakL F R (regSize (dataCarry ctx) + 1) (regSize pl.X - 1)
      (regSize ctx.work.active + 1) (regSize pl.Z - 1) }


/-- The balanced provider's terms: `2 + Rec.sitePeak P R` (ForShor's balanced site budget at the
grown widths and the pool capacities) at the roots and the Step 4 products, the policy terms
elsewhere. -/
def balancedTerms (P : ShorLoweringPolicy) (R : Balanced.Rule) (ctx : ArithmeticContext)
    (pl : PolicyPools) : CoreTerms :=
  { policyTerms P ctx with
    load := 2 + Rec.sitePeak P R (regSize ctx.data.active + 1) (regSize pl.X - 1)
      (regSize ctx.work.active + 1) (regSize pl.Z - 1)
    subtract := 2 + Rec.sitePeak P R (regSize ctx.work.active + 1) (regSize pl.X - 1)
      (regSize (dataCarry ctx) + 1) (regSize pl.Z - 1)
    site4Low := 2 + Rec.sitePeak P R (regSize (coreLayout ctx).lowWork + 1) (regSize pl.X - 1)
      (regSize (coreLayout ctx).accum + 1) (regSize pl.Z - 1)
    site4High := 2 + Rec.sitePeak P R (regSize (coreLayout ctx).highWork + 1) (regSize pl.X - 1)
      (regSize (coreLayout ctx).accum + 1) (regSize pl.Z - 1)
    unload := 2 + Rec.sitePeak P R (regSize (dataCarry ctx) + 1) (regSize pl.X - 1)
      (regSize ctx.work.active + 1) (regSize pl.Z - 1) }


theorem balancedTerms_eq_balancedTermsOf (P : ShorLoweringPolicy) (R : Balanced.Rule)
    (ctx : ArithmeticContext) (pl : PolicyPools) :
    balancedTerms P R ctx pl =
      balancedTermsOf (PhaseProductLowerer.ofPolicy P) (PhaseProductLowerer.ofPolicyFacts P) R ctx pl := by
  simp only [balancedTerms, balancedTermsOf, sitePeakL, Rec.sitePeak_eq_sitePeakOf]
  rfl

theorem balancedProvider_walks (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl) (hw : 0 < ctx.work.width) :
    (balancedProvider L R pl r).Walks ctx L.policy.negation (balancedTermsOf L F R ctx pl) := by
  have hpool := hybridBase_pools hpl
  have hp := policyProvider_walks hP F hpl hfit r hw
  exact
    { qft1 := hp.qft1
      qft2 := hp.qft2
      qft5 := hp.qft5
      cmpWide := hp.cmpWide
      cmpCarry := hp.cmpCarry
      cmpAccum := hp.cmpAccum
      cmpLowM := hp.cmpLowM
      cmpLow := hp.cmpLow
      site3 := hp.site3
      site4Low := fun θ => balancedPolicyMiddle_fact L R pl hP F hfit.pLow θ lowWork_sub_hybridBase
        accum_sub_hybridBase hpool
      site4High := fun h θ => balancedPolicyMiddle_fact L R pl hP F (hfit.pHigh h) θ
        highWork_sub_hybridBase accum_sub_hybridBase hpool
      load := PolicyRoot.balancedCircuit_fact hP F R r.load
        (fun _ h => Option.some.inj h ▸ ctrl_mem_hybridBase) data_sub_hybridBase work_sub_hybridBase
        hpool
      subtract := PolicyRoot.balancedCircuit_fact hP F R r.subtract (fun _ h => absurd h (by simp))
        work_sub_hybridBase dataCarry_sub_hybridBase hpool
      unload := PolicyRoot.balancedCircuit_fact hP F R r.unload
        (fun _ h => Option.some.inj h ▸ ctrl_mem_hybridBase) dataCarry_sub_hybridBase
        work_sub_hybridBase hpool }

end Balanced

section BalancedCore
variable {L : PhaseProductLowerer} (R : Balanced.Rule) (hP : L.policy.Admissible) {η : ℝ}
  (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP hpl hfit

/-- **The balanced-aware core is `cfg.approxGate`** on the core input code, under exactly the
premises of `hybridCoreWith_eval`. -/
theorem balancedCore_eval (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) ((balancedProvider L R pl r).core cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ :=
  SiteProvider.core_eval cfg profile pl hpl
    (balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd) iso hcap hψ

theorem balancedCore_pools_clean (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM ((balancedProvider L R pl r).core cfg profile) ψ ∈ retainedCode pl.code :=
  SiteProvider.core_pools_clean cfg profile
    (balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd) hpl iso hcap hψ

end BalancedCore

section BalancedCorePeak
variable {L : PhaseProductLowerer} (R : Balanced.Rule) (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {η : ℝ}
  (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit
/-- **The balanced-aware core's peak** (equality): `|hybridBase| + max` of the balanced terms. -/
theorem balancedCore_peak :
    ((balancedProvider L R pl r).core cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (balancedTermsOf L F R (configContext cfg) pl).total (coreLayout (configContext cfg)).highWork :=
  SiteProvider.core_peak cfg profile
    (balancedProvider_walks R hP F hpl hfit r (configContext_work_pos cfg profile))

theorem balancedCore_walk_frame {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls ((balancedProvider L R pl r).core cfg profile)
      ((balancedTermsOf L F R (configContext cfg) pl).total (coreLayout (configContext cfg)).highWork) :=
  SiteProvider.core_walk_frame cfg profile
    (balancedProvider_walks R hP F hpl hfit r (configContext_work_pos cfg profile))
    (balancedProvider_foot R F r) hpl hL

/-- **The balanced-aware core as a `LowCore`.** -/
noncomputable def balancedLowCore (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {K : ℝ} (hK : ArithConst K) : LowCore L.policy :=
  SiteProvider.lowCore (balancedProvider L R pl r) L.policy cfg profile pl hpl
    (balancedTermsOf L F R (configContext cfg) pl)
    (balancedProvider_walks R hP F hpl hfit r (configContext_work_pos cfg profile))
    (balancedProvider_foot R F r) iso hcap
    (balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd) hK

omit hP hfit in
theorem balancedCore_support :
    ((balancedProvider L R pl r).core cfg profile).usedQubits ⊆
      (coreOwned (configContext cfg)).toFinset :=
  SiteProvider.core_support cfg profile (balancedProvider_foot R F r) hpl

omit hP hfit in
theorem balancedCore_excludes_scratch (iso : FullControlIsolated (configContext cfg)) :
    Disjoint ((balancedProvider L R pl r).core cfg profile).usedQubits
      (configContext cfg).scratch.ownedQubits.toFinset :=
  SiteProvider.core_excludes_scratch cfg profile (balancedProvider_foot R F r) hpl iso

end BalancedCorePeak

/-! ## (c) QFT providers for the `work` and `data` families -/

/-- (c1) **ForShor's policy QFT** (lemma 10): the policy provider's `work`/`data` slot is, as a
`LowGate`, ForShor's lowered QFT plan on the explicit pools. -/
theorem policyQFT_eq_lowerQFTPlan (L : PhaseProductLowerer) (pl : PolicyPools) (r : Reg)
    (h : L.QFTWorkspaceOK r pl.X pl.Z) :
    scaledCT (policyMiddle L pl) 1 r = lowerQFTPlan (L.qftPlan r pl.X pl.Z h) :=
  scaledCT_policy_eq_lowerQFTPlan L pl r h

/-- (c2) **The hybrid's approximate CT** (lemma 8): within `ctBound (regSize r) t` of ForShor's QFT
on the pool code. Premises: `r` off the pools, `PoolFit` at the retained terms and at the exact
transform's splits (lemma 8's). -/
theorem approxCTWith_qftErrorOn {L : PhaseProductLowerer} (hP : L.policy.Admissible) (pl : PolicyPools)
    (t : ℕ) (r : Reg) (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits))
    (hafit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2)
    (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) :
    QFTErrorOn pl.code (approxCTWith (policyMiddle L pl) t r) r (ctBound (regSize r) t) :=
  QFTErrorOn.of_gateErrorOn (approxCTWith_error_on L hP pl t r hd hafit hfit)
    (policy_ct_law hP pl (by decide) hfit (poolCode_writeStable pl fun _ hq hr => hd hr hq))

/-- (c3) **ApproxQFT's lowered leading-bit transform** (direct `CPhase` rotations, no workspace,
no policy product). -/
def aqftSlot (t : ℕ) : QFTSlot := fun r => lowerPlan (leadingPlan r t)

/-- Its error certificate holds on **every** code (`ct_error`, every state). -/
theorem aqftSlot_qftErrorOn (code : Model.ModelBasis → Prop) (t : ℕ) (r : Reg) :
    QFTErrorOn code (aqftSlot t r) r (ctBound (regSize r) t) :=
  fun ψ _ => ct_error r t ψ

theorem phaseProgram_ownedFoot {r : Reg} (pairs : List (CrossPair r)) :
    (phaseProgram pairs).ownedFoot ⊆ r.qubits.toFinset := by
  intro p hp
  apply List.mem_toFinset.mpr
  refine Readout.foot_sequenceO {q | q ∈ r.qubits} _ ?_ p hp
  intro g hg q hq
  simp only [List.mem_map] at hg
  obtain ⟨c, _, rfl⟩ := hg
  rcases Readout.foot_CPhaseO _ _ _ q hq with h | h
  · exact h ▸ c.control_mem
  · exact h ▸ c.target_mem

theorem lowerPlan_ownedFoot {r : Reg} (p : QFTPlan r) :
    (lowerPlan p).ownedFoot ⊆ r.qubits.toFinset := by
  induction p with
  | empty => simp [lowerPlan, QFTPlan.lowerWith, LowGate.ownedFoot]
  | singleton r h =>
    simp only [lowerPlan, QFTPlan.lowerWith, LowGate.ownedFoot, Finset.singleton_subset_iff,
      List.mem_toFinset]
    exact List.get_mem _ _
  | split r h right pairs left ihr ihl =>
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    exact Finset.union_subset (ihr.trans hr) (Finset.union_subset (phaseProgram_ownedFoot pairs)
      (Finset.union_subset (ihl.trans hl) (Finset.Subset.refl _)))

theorem aqftSlot_ownedFoot (W : Finset ℕ) (t : ℕ) (r : Reg) :
    (aqftSlot t r).ownedFoot ⊆ r.qubits.toFinset ∪ W :=
  (lowerPlan_ownedFoot _).trans Finset.subset_union_left

section AQFTWalk
variable (m : NegationMethod) {L : Finset ℕ}

theorem cphase_fact {a b : ℕ} (θ : Angle) (ha : a ∈ L) (hb : b ∈ L) :
    WalkFact (scratchFor m) L (LowGate.CPhase a b θ) 0 := by
  unfold LowGate.CPhase
  split_ifs
  · exact WalkFact.Phase m _ ha
  · exact ((WalkFact.Phase m _ ha).seq ((WalkFact.Phase m _ hb).seq ((WalkFact.CNOT m ha hb).seq
      ((WalkFact.Phase m _ hb).seq (WalkFact.CNOT m ha hb))))).congr (by simp)

theorem sequence_fact : ∀ (l : List LowGate), (∀ g ∈ l, WalkFact (scratchFor m) L g 0) →
    WalkFact (scratchFor m) L (LowGate.sequence l) 0
  | [], _ => WalkFact.id
  | g :: l, h => ((h g List.mem_cons_self).seq
      (sequence_fact l fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))).congr (max_self 0)

theorem phaseProgram_fact {r : Reg} (pairs : List (CrossPair r)) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor m) L (phaseProgram pairs) 0 := by
  apply sequence_fact
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨c, _, rfl⟩ := hg
  exact cphase_fact m _ (hr (QubitCount.mem_regQubitSet.mpr c.control_mem))
    (hr (QubitCount.mem_regQubitSet.mpr c.target_mem))

/-- **Walk of ApproxQFT's lowered transform**: with `r` live it returns to `L` with no extra qubit
(term `0`), in either direction. -/
theorem lowerPlan_fact {r : Reg} (p : QFTPlan r) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor m) L (lowerPlan p) 0 := by
  induction p with
  | empty => exact WalkFact.id
  | singleton r h =>
    apply WalkFact.H
    apply hr
    rw [QubitCount.mem_regQubitSet]
    exact List.get_mem _ _
  | split r h right pairs left ihr ihl =>
    have fR := ihr ((regQubitSet_rightReg r).trans hr)
    have fL := ihl ((regQubitSet_leftReg r).trans hr)
    exact (fR.seq ((phaseProgram_fact m pairs hr).seq (fL.seq
      (WalkFact.RadixReverse m (regSize r / 2) hr)))).congr (by simp)

theorem aqftSlot_fact (t : ℕ) {r : Reg} (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor m) L (aqftSlot t r) 0 :=
  lowerPlan_fact m _ hr

end AQFTWalk

/-! ## Stacking -/

section Stacking
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

/-- The hybrid's approximate core recovered: lemma 8's error theorem from the generic
`SiteProvider.core_error`, with the same premises (`CorePools`, `CoreSitesFit`,
`ApproxSitesFit`, `FullControlIsolated`, `P₀Capacity`). -/
theorem approxHybridCoreWith_error' :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (L : PhaseProductLowerer), L.policy.Admissible → ∀ (pl : PolicyPools),
        CorePools (configContext cfg) pl → CoreSitesFit L (configContext cfg) pl →
        ∀ (t1 t2 t5 : ℕ), ApproxSitesFit L (configContext cfg) pl t1 t2 t5 →
        ∀ (r : PolicyPhases L (configContext cfg) pl),
        FullControlIsolated (configContext cfg) → P₀Capacity (configContext cfg) →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) → cfg.ValidState Model.qs ψ →
        ‖evalLowCLM (approxHybridCoreWith L cfg profile pl r t1 t2 t5) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
           2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := SiteProvider.core_error
  refine ⟨K, hK, hmax, ?_⟩
  intro η cfg profile L hP pl hpl hfit t1 t2 t5 hafit r iso hcap ψ hcode _
  have hdW : (configContext cfg).work.active.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    fun _ hw hq => hpl.not_work _ hq hw
  have hdC : (dataCarry (configContext cfg)).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    fun _ hw hq => hpl.not_dataCarry _ hq hw
  have ha (p : Reg × Reg) (hp : p ∈ approxRetainedSites (configContext cfg) t1 t2 t5) :=
    hafit p hp
  have e1 := approxCTWith_qftErrorOn hP pl t1 _ hdW
    (fun p hp => ha p (List.mem_append_left _ (List.mem_append_left _ hp))) hfit.ct_work
  have e2 := approxCTWith_qftErrorOn hP pl t2 _ hdC
    (fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp))) hfit.ct_carry
  have e5 := approxCTWith_qftErrorOn hP pl t5 _ hdW
    (fun p hp => ha p (List.mem_append_right _ hp)) hfit.ct_work
  rw [approxHybridCoreWith_eq_provider]
  exact h η cfg profile pl hpl (policyProvider L pl r)
    (policyProvider_exact_cfg cfg profile pl r hP hpl hfit) iso hcap _ _ _ _ _ _ e1 e2 e5 ψ hcode

/-- **A stacked configuration**: the balanced-aware core, ApproxQFT's lowered transform in
the `work` family (cutoffs `t1`, `t5`), the hybrid's approximate CT in the `data` family (cutoff
`t2`), the comparator family exact. -/
abbrev stackedProvider (L : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)
    {ctx : ArithmeticContext} (r : PolicyPhases L ctx pl) (t1 t2 t5 : ℕ) : SiteProvider :=
  (balancedProvider L R pl r).withQFT (aqftSlot t1) (approxCTWith (policyMiddle L pl) t2) (aqftSlot t5)

/-- Its terms: `0` for the ApproxQFT transforms, `approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t2 (d+1)` for Step 2 (band D-form). -/
def stackedTerms (P : ShorLoweringPolicy) (R : Balanced.Rule) (ctx : ArithmeticContext)
    (pl : PolicyPools) (t2 : ℕ) : CoreTerms :=
  { balancedTerms P R ctx pl with
    qft1 := 0
    qft2 := approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t2 (regSize (dataCarry ctx))
    qft5 := 0 }

/-- `stackedTerms` through the facts of a lowerer. -/
def stackedTermsOf (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule)
    (ctx : ArithmeticContext) (pl : PolicyPools) (t2 : ℕ) : CoreTerms :=
  { balancedTermsOf L F R ctx pl with
    qft1 := 0
    qft2 := Rec.qftPeakOf (truncPeak F.peak.need t2) (regSize (dataCarry ctx))
    qft5 := 0 }

theorem stackedTerms_eq_stackedTermsOf (P : ShorLoweringPolicy) (R : Balanced.Rule)
    (ctx : ArithmeticContext) (pl : PolicyPools) (t2 : ℕ) :
    stackedTerms P R ctx pl t2 =
      stackedTermsOf (PhaseProductLowerer.ofPolicy P) (PhaseProductLowerer.ofPolicyFacts P) R ctx pl t2 := by
  unfold stackedTerms stackedTermsOf
  rw [balancedTerms_eq_balancedTermsOf]
  rfl

variable (R : Balanced.Rule)

theorem stackedProvider_walks (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) {t1 t2 t5 : ℕ}
    (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry ctx), PoolFit L pl p.1 p.2)
    (r : PolicyPhases L ctx pl) (hw : 0 < ctx.work.width) :
    (stackedProvider L R pl r t1 t2 t5).Walks ctx L.policy.negation (stackedTermsOf L F R ctx pl t2) := by
  have hb := balancedProvider_walks R hP F hpl hfit r hw
  exact
    { hb with
      qft1 := aqftSlot_fact L.policy.negation t1 work_sub_hybridBase
      qft2 := approxCTWith_fact hP F pl (hybridBase_pools hpl) t2 hafit2 dataCarry_sub_hybridBase
      qft5 := aqftSlot_fact L.policy.negation t5 work_sub_hybridBase }

theorem stackedProvider_foot (F : PhaseProductLowerer.Facts L) (r : PolicyPhases L ctx pl) (t1 t2 t5 : ℕ) :
    (stackedProvider L R pl r t1 t2 t5).Foot ctx pl.wires :=
  { balancedProvider_foot R F r with
    qft1 := aqftSlot_ownedFoot _ t1 _
    qft2 := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) t2 _ _ le_rfl
    qft5 := aqftSlot_ownedFoot _ t5 _ }

set_option maxRecDepth 8192 in
/-- **The stacked core's error** against the ideal multiplier: the inherited `stepErr K η` plus the
`work` family's ApproxQFT terms and the `data` family's approximate-CT term. -/
theorem stackedCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (L : PhaseProductLowerer), L.policy.Admissible → ∀ (R : Balanced.Rule) (pl : PolicyPools),
        CorePools (configContext cfg) pl → CoreSitesFit L (configContext cfg) pl →
        ∀ (t1 t2 t5 : ℕ), (∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)),
          PoolFit L pl p.1 p.2) →
        ∀ (r : PolicyPhases L (configContext cfg) pl),
        FullControlIsolated (configContext cfg) → P₀Capacity (configContext cfg) →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) →
        ‖evalLowCLM ((stackedProvider L R pl r t1 t2 t5).core cfg profile) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
           2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := SiteProvider.core_error
  refine ⟨K, hK, hmax, ?_⟩
  intro η cfg profile L hP R pl hpl hfit t1 t2 t5 hafit2 r iso hcap ψ hcode
  have hdC : (dataCarry (configContext cfg)).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    fun _ hw hq => hpl.not_dataCarry _ hq hw
  exact h η cfg profile pl hpl (balancedProvider L R pl r)
    (balancedProvider_exact R hP hpl hfit r (coreLayout_admitted cfg profile).odd) iso hcap
    (aqftSlot t1) (approxCTWith (policyMiddle L pl) t2) (aqftSlot t5) _ _ _
    (aqftSlot_qftErrorOn _ t1 _) (approxCTWith_qftErrorOn hP pl t2 _ hdC hafit2 hfit.ct_carry)
    (aqftSlot_qftErrorOn _ t5 _) ψ hcode

theorem stackedCore_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 : ℕ} (hafit2 : ∀ p ∈ approxSplits t2 (dataCarry (configContext cfg)), PoolFit L pl p.1 p.2)
    (r : PolicyPhases L (configContext cfg) pl) :
    ((stackedProvider L R pl r t1 t2 t5).core cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (stackedTermsOf L F R (configContext cfg) pl t2).total (coreLayout (configContext cfg)).highWork :=
  SiteProvider.core_peak cfg profile
    (stackedProvider_walks R hP F hpl hfit hafit2 r (configContext_work_pos cfg profile))

end Stacking

#print axioms policy_ct_law
#print axioms hybridCoreWithFor_eq_provider
#print axioms approxHybridCoreWithFor_eq_provider
#print axioms hybridCoreFor_eq_provider
#print axioms policyProvider_exact
#print axioms policyProvider_foot
#print axioms policyProvider_walks
#print axioms policyTerms_total
#print axioms hybridCoreWith_eval'
#print axioms hybridCoreWith_pools_clean'
#print axioms hybridCoreWith_peak'
#print axioms hybridCoreWith_walk_frame'
#print axioms hybridCoreWith_support'
#print axioms hybridCoreWith_reach'
#print axioms hybridCoreWith_excludes_scratch'
#print axioms hybridLowCore'
#print axioms balancedProvider_exact
#print axioms balancedProvider_foot
#print axioms balancedProvider_walks
#print axioms balancedCore_eval
#print axioms balancedCore_pools_clean
#print axioms balancedCore_peak
#print axioms balancedCore_support
#print axioms balancedCore_excludes_scratch
#print axioms balancedCore_walk_frame
#print axioms balancedLowCore
#print axioms policyQFT_eq_lowerQFTPlan
#print axioms approxCTWith_qftErrorOn
#print axioms aqftSlot_qftErrorOn
#print axioms aqftSlot_ownedFoot
#print axioms aqftSlot_fact
#print axioms approxHybridCoreWith_error'
#print axioms stackedProvider_walks
#print axioms stackedProvider_foot
#print axioms stackedCore_error
#print axioms stackedCore_peak

end Hybrid
