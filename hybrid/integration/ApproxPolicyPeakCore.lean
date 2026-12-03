import LowCore
import Premises2048
import Hybrid.ApproxPolicyPeak

/-!
# The peak of the approximate policy core

ForShor's qubit-count model (`LowGate.peakQubitsFor`, `QubitCount/Statement.lean`) with the same
charge `scratchFor P.negation` as `hybridCoreWith_peak` (`integration/PolicyPeakCore.lean`), for
the approximate policy core `approxHybridCoreWith` (`integration/ApproxPolicyCore.lean`): Steps 1,
2 and 5 run the leading-bit transforms `approxCTWith (policyMiddle P pl) t`, Steps 3 and 4 and the
three roots are the exact core's.

* `approxCTWith_fact` / `approxCTWith_adj_fact` (**equality**): from a live set holding `r` and
  not the pools, with `PoolFit` at the retained terms (`approxSplits t r`), the transform returns
  to `L` and peaks at `L.card + approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t (regSize r)` (`Hybrid/ApproxPolicyPeak.lean`).
* `approxPhasePeaks P d w v t1 t2 t5`: the term list (rows of `hybridPhasePeaks` with the C1, C2
  and C5 entries `qp(w)`, `qp(d+1)`, `qp(w)` replaced by `aqp t1 w`, `aqp t2 (d+1)`, `aqp t5 w`,
  and the C3b/C4a entry `qp(d+1)` kept).
* `approxHybridCoreWith_peak` (**equality**), `_after`, `_wellFormed`, `_peak_card`; premises
  `hP`, `CorePools`, `CoreSitesFit`, `ApproxSitesFit` (those of `approxHybridCoreWith_error_exact`).
* `approxHybridCoreWith_ownedFoot` / `_reach` (⊆ `coreOwned`) and the frame versions
  `approxHybridCoreWith_walk_frame` / `_peak_frame` from any `HybridSpace`.
* `approxHybridLowCore`: the `LowCore` instance (upgrading `approxHybridLowSpec`).
* **Relation to the exact core** (`approxPhasePeaks_foldr_zero`, `approxHybridCoreWith_peak_eq_max`):
  for odd `N` the approximate term is `max (exact term) (aqp t1 w, aqp t2 (d+1), aqp t5 w)`, so the
  approximate core never peaks **below** the exact one (`hybridCoreWith_peak_le_approx`): Steps 3
  and 4 keep exact transforms of the same widths `w` (C4b/C4c) and `d + 1` (C3b/C4a). They are
  equal iff the three leading-bit terms are at most the exact term.
* 2048 instances: `standardPolicy2` at `(w, t) = (2347, 85)`: `4399 + 1154`, `(2153, 38)`:
  `4205 + 574`, equal to the exact core (`aqp` values 156, 149 / 110, 112 against root R1 = 1154 / 574);
  `P₀` at every cutoff: `4399 + 2`, `4205 + 2`. Both on `Bench2048` contexts and on `cfg2048`
  for every odd 2048-bit `N`.

Scope as `hybridCoreWith_peak`: the controlled modular-multiplication core only.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The approximate transform -/

theorem approxCTWith_eq_leading (m : Middle) (t : ℕ) (r : Reg) :
    approxCTWith m t r = leadingCTWith m t r := rfl

/-- `PoolFit` on the retained-term list is the recursive fit predicate of the walk. -/
theorem leadingFit_of_approxSplits {L : PhaseProductLowerer} {pl : PolicyPools} {t : ℕ} {r : Reg}
    (h : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2) :
    CTSplitsFit (LeadingFit L pl t) (regSize r) r :=
  ctSplitsFit_of_forall _ _ fun p hp =>
    h (highReg p.1 t, highReg p.2 t) (List.mem_map_of_mem (f := fun p => (highReg p.1 t, highReg p.2 t)) hp)

section Steps

variable {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) {Ls : Finset ℕ}
  (hpool : _root_.Disjoint Ls (regQubitSet pl.X ∪ regQubitSet pl.Z))
include hP F hpool

/-- **The approximate transform with the policy middle** (equality). -/
theorem approxCTWith_fact (t : ℕ) {r : Reg} (hfit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2)
    (hr : regQubitSet r ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (approxCTWith (policyMiddle L pl) t r)
      (Rec.qftPeakOf (truncPeak F.peak.need t) (regSize r)) :=
  leadingCTWith_fact' hP F pl t hpool (leadingFit_of_approxSplits hfit) hr

/-- Its adjoint: the same walk fact. -/
theorem approxCTWith_adj_fact (t : ℕ) {r : Reg}
    (hfit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2) (hr : regQubitSet r ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (approxCTWith (policyMiddle L pl) t r).adj
      (Rec.qftPeakOf (truncPeak F.peak.need t) (regSize r)) :=
  (approxCTWith_fact hP F pl hpool t hfit hr).adj

/-- `approxPolicyLoad` (Steps 1 and 5): Hadamards, the controlled root, the approximate `CT†`. -/
theorem approxPolicyLoad_fact (t : ℕ) {x z : Reg} {c : ℕ} {φ : Angle}
    (r : PolicyRoot L x z (some c) φ pl) (hz : ∀ p ∈ approxSplits t z, PoolFit L pl p.1 p.2)
    (hc : c ∈ Ls) (hxL : regQubitSet x ⊆ Ls) (hzL : regQubitSet z ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (approxPolicyLoad (policyMiddle L pl) t r)
      (max (2 + F.peak.need (regSize x + 1) (regSize z + 1)) (Rec.qftPeakOf (truncPeak F.peak.need t) (regSize z))) := by
  have hH := retainedHadamards_fact L.policy.negation (l := z.qubits)
    (fun q hq => hzL (QubitCount.mem_regQubitSet.mpr hq))
  have hR := PolicyRoot.circuit_fact hP F r (fun _ h => Option.some.inj h ▸ hc) hxL hzL hpool
  have hF := approxCTWith_adj_fact hP F pl hpool t hz hzL
  exact (hH.seq (hR.seq hF)).congr (by simp)

/-- `approxPolicyStep2`: the approximate `CT`, the uncontrolled root, the approximate `CT†`. -/
theorem approxPolicyStep2_fact (t : ℕ) {x z : Reg} {φ : Angle} (r : PolicyRoot L x z none φ pl)
    (hz : ∀ p ∈ approxSplits t z, PoolFit L pl p.1 p.2) (hxL : regQubitSet x ⊆ Ls)
    (hzL : regQubitSet z ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (approxPolicyStep2 (policyMiddle L pl) t r)
      (max (Rec.qftPeakOf (truncPeak F.peak.need t) (regSize z)) (2 + F.peak.need (regSize x + 1) (regSize z + 1))) := by
  have hF := approxCTWith_fact hP F pl hpool t hz hzL
  have hR := PolicyRoot.circuit_fact hP F r (fun _ h => absurd h (by simp)) hxL hzL hpool
  exact (hF.seq (hR.seq hF.adj)).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

end Steps

/-! ## The term list -/

/-- The approximate core's per-site peak terms: R1, C1 `aqp t1 w`, C2 `aqp t2 (d+1)`, R2, C3a,
C3b/C4a `qp(d+1)`, P3, P4a/b, P4c, R5, C5 `aqp t5 w`, C4b/C4c `qp(w - v)`, with
`pp = need`, `qp = Rec.qftPeakOf need`, `aqp = approxQftPeak (PhaseProductLowerer.ofPolicyFacts P)`. -/
def approxPhasePeaksOf (need : ℕ → ℕ → ℕ) (d w v t1 t2 t5 : ℕ) : List ℕ :=
  [ 2 + need (d + 1) (w + 1), Rec.qftPeakOf (truncPeak need t1) w, Rec.qftPeakOf (truncPeak need t2) (d + 1),
    2 + need (w + 1) (d + 2), Rec.qftPeakOf need (d + 2), Rec.qftPeakOf need (d + 1),
    2 + need 2 (d + 2), 2 + need (w - v + 1) (d + 2),
    if 0 < v then 2 + need (v + 1) (d + 2) else 0,
    2 + need (d + 2) (w + 1), Rec.qftPeakOf (truncPeak need t5) w, Rec.qftPeakOf need (w - v) ]

/-- **Relation to the exact core's terms** (odd `N`): the approximate term is the exact term and
the three leading-bit transform terms. -/
theorem approxPhasePeaksOf_foldr_zero (need : ℕ → ℕ → ℕ) (d w t1 t2 t5 : ℕ) :
    (approxPhasePeaksOf need d w 0 t1 t2 t5).foldr max 0 =
      max ((hybridPhasePeaksOf need d w 0).foldr max 0)
        (max (Rec.qftPeakOf (truncPeak need t1) w) (max (Rec.qftPeakOf (truncPeak need t2) (d + 1)) (Rec.qftPeakOf (truncPeak need t5) w))) := by
  simp only [approxPhasePeaksOf, hybridPhasePeaksOf, siteTermsOf, List.cons_append, List.nil_append,
    List.foldr, Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte]
  apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

/-- The core's term as the five steps produce it, in the widths of the context. -/
private theorem approx_term_eq (need : ℕ → ℕ → ℕ) (d w v t1 t2 t5 : ℕ) (hlo hhigh : ℕ)
    (hh : hhigh = if v = 0 then 0 else 2 + need (v + 1) (d + 2)) (hl : hlo = w - v) :
    max (max (2 + need (d + 1) (w + 1)) (Rec.qftPeakOf (truncPeak need t1) w))
      (max (max (Rec.qftPeakOf (truncPeak need t2) (d + 1)) (2 + need (w + 1) (d + 2)))
        (max (max (Rec.qftPeakOf need (d + 2))
            (max (Rec.qftPeakOf need (d + 1)) (2 + need 2 (d + 2))))
          (max (max (Rec.qftPeakOf need (d + 1))
              (max (2 + need (hlo + 1) (d + 2)) (max (Rec.qftPeakOf need hlo) hhigh)))
            (max (2 + need (d + 2) (w + 1)) (Rec.qftPeakOf (truncPeak need t5) w)))))
      = (approxPhasePeaksOf need d w v t1 t2 t5).foldr max 0 := by
  subst hh hl
  simp only [approxPhasePeaksOf, List.foldr]
  by_cases hv : v = 0
  · subst hv
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]
  · have hv' : 0 < v := Nat.pos_of_ne_zero hv
    simp only [hv, hv', ↓reduceIte]
    apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]


/-- The approximate core's per-site peak terms: R1, C1 `aqp t1 w`, C2 `aqp t2 (d+1)`, R2, C3a,
C3b/C4a `qp(d+1)`, P3, P4a/b, P4c, R5, C5 `aqp t5 w`, C4b/C4c `qp(w - v)`, with
`pp = Rec.peakReserve P`, `qp = Rec.qftPeak P`, `aqp = approxQftPeak (PhaseProductLowerer.ofPolicyFacts P)`. -/
def approxPhasePeaks (P : ShorLoweringPolicy) (d w v t1 t2 t5 : ℕ) : List ℕ :=
  [ 2 + Rec.peakReserve P (d + 1) (w + 1), approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t1 w, approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t2 (d + 1),
    2 + Rec.peakReserve P (w + 1) (d + 2), Rec.qftPeak P (d + 2), Rec.qftPeak P (d + 1),
    2 + Rec.peakReserve P 2 (d + 2), 2 + Rec.peakReserve P (w - v + 1) (d + 2),
    if 0 < v then 2 + Rec.peakReserve P (v + 1) (d + 2) else 0,
    2 + Rec.peakReserve P (d + 2) (w + 1), approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t5 w, Rec.qftPeak P (w - v) ]


theorem approxPhasePeaks_eq_approxPhasePeaksOf (P : ShorLoweringPolicy) (d w v t1 t2 t5 : ℕ) :
    approxPhasePeaks P d w v t1 t2 t5 = approxPhasePeaksOf (Rec.peakReserve P) d w v t1 t2 t5 := rfl

/-- **Relation to the exact core's terms** (odd `N`): the approximate term is the exact term and
the three leading-bit transform terms. -/
theorem approxPhasePeaks_foldr_zero (P : ShorLoweringPolicy) (d w t1 t2 t5 : ℕ) :
    (approxPhasePeaks P d w 0 t1 t2 t5).foldr max 0 =
      max ((hybridPhasePeaks P d w 0).foldr max 0)
        (max (approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t1 w) (max (approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t2 (d + 1)) (approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t5 w))) := by
  simp only [approxPhasePeaks, hybridPhasePeaks, siteTerms, List.cons_append, List.nil_append,
    List.foldr, Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte]
  apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

/-! ## The core walk -/

section Core

variable {L : PhaseProductLowerer}

/-- **The approximate core walk.** From `hybridBase ctx`, in either direction, the approximate
policy core returns to `hybridBase ctx`, peaks at exactly
`|hybridBase ctx| + max (approxPhasePeaksOf F.peak.need d w v t1 t2 t5)` and is well formed. -/
theorem approxHybridCoreWithFor_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (pl : PolicyPools)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L ctx pl t1 t2 t5) (r : PolicyPhases L ctx pl)
    (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width) :
    WalkFact (scratchFor L.policy.negation) (hybridBase ctx) (approxHybridCoreWithFor L ctx s pl r t1 t2 t5)
      ((approxPhasePeaksOf F.peak.need ctx.data.width ctx.work.width (valuation ctx) t1 t2 t5).foldr max 0) := by
  have hpool := hybridBase_pools hpl
  have hct : ∀ r' : Reg, (∀ p ∈ ctSplits r', p ∈ coreSites ctx) →
      CTSplitsFit (PoolFit L pl) (regSize r') r' := fun r' h =>
    ctSplitsFit_of_forall _ _ fun p hp => hfit p (h p hp)
  have hcall : ∀ p, p ∈ coreCalls ctx → p ∈ coreSites ctx := fun p hp => List.mem_append_right _ hp
  have hstream : ∀ p, p ∈ streamSites (coreLayout ctx) → p ∈ coreSites ctx := fun p hp =>
    hcall p (List.mem_append_left _ (List.mem_append_right _ hp))
  have a1 : ∀ p ∈ approxSplits t1 ctx.work.active, PoolFit L pl p.1 p.2 := fun p hp =>
    hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)
  have a2 : ∀ p ∈ approxSplits t2 (dataCarry ctx), PoolFit L pl p.1 p.2 := fun p hp =>
    hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)
  have a5 : ∀ p ∈ approxSplits t5 ctx.work.active, PoolFit L pl p.1 p.2 := fun p hp =>
    hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)
  have fD := hct (dataCarry ctx) fun p hp => hcall p
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hp))))
  have fWide : CTSplitsFit (PoolFit L pl) (regSize (Step3.wide s)) (Step3.wide s) := by
    rw [wide_eq_wideOf ctx s]
    exact hct _ fun p hp => hcall p (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ hp))))
  have fAcc := hct (coreLayout ctx).accum fun p hp => hstream p
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  have fLow := hct (coreLayout ctx).lowWork fun p hp => hstream p
    (List.mem_append_left _ (List.mem_append_right _ hp))
  have pP3 : PoolFit L pl (qubitReg ctx.flag) (dataCarry ctx) :=
    hfit (qubitReg ctx.flag, dataCarry ctx) (hcall _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_singleton_self _)))))))
  have pLow : PoolFit L pl (coreLayout ctx).lowWork (coreLayout ctx).accum :=
    hfit ((coreLayout ctx).lowWork, (coreLayout ctx).accum) (hstream _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _)))))
  have pHigh : regSize (coreLayout ctx).highWork ≠ 0 →
      PoolFit L pl (coreLayout ctx).highWork (coreLayout ctx).accum := fun h =>
    hfit ((coreLayout ctx).highWork, (coreLayout ctx).accum) (hstream _
      (List.mem_append_right _ (by simp only [h, ↓reduceIte]; exact List.mem_singleton_self _)))
  have f1 := approxPolicyLoad_fact hP F pl hpool t1 r.load a1 ctrl_mem_hybridBase
    data_sub_hybridBase work_sub_hybridBase
  have f2 := approxPolicyStep2_fact hP F pl hpool t2 r.subtract a2 work_sub_hybridBase
    dataCarry_sub_hybridBase
  have f3 := Step3.step3_fact hP F pl hpool s ctx.N fWide fD pP3 (wide_sub_hybridBase hw s)
    dataCarry_sub_hybridBase (work_mem_hybridBase (step3Helper_mem_work ctx hw))
    flag_mem_hybridBase
  have f4 := streamedComparator_fact hP F pl hpool (coreLayout ctx) (oddPart ctx) pLow pHigh fAcc
    fLow lowWork_sub_hybridBase highWork_sub_hybridBase accum_sub_hybridBase
    dataTop_mem_hybridBase step4Helper_mem_hybridBase flag_mem_hybridBase
  have f5 := (approxPolicyLoad_fact hP F pl hpool t5 r.unload a5 ctrl_mem_hybridBase
    dataCarry_sub_hybridBase work_sub_hybridBase).adj
  refine (f1.seq (f2.seq (f3.seq (f4.seq f5)))).congr ?_
  have e1 : regSize ctx.data.active = ctx.data.width := rfl
  have e2 : regSize ctx.work.active = ctx.work.width := rfl
  have e3 : regSize (ctx.data.grow 1).active = ctx.data.width + 1 := regSize_dataCarry ctx
  have e4 : regSize (Step3.wide s) = ctx.data.width + 2 := by
    rw [wide_eq_wideOf ctx s]; exact regSize_wideOf ctx hw
  have e5 := regSize_accum ctx
  have e6 := regSize_lowWork ctx
  have e7 := regSize_highWork ctx hv
  simp only [highTerm, e1, e2, e3, e4, e5, e6, e7, Nat.add_assoc, Nat.reduceAdd]
  exact approx_term_eq F.peak.need _ _ _ _ _ _ _ _ rfl rfl

variable {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit hafit

theorem approxHybridCoreWith_walk :
    WalkFact (scratchFor L.policy.negation) (hybridBase (configContext cfg))
      (approxHybridCoreWith L cfg profile pl r t1 t2 t5)
      ((approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg)) t1 t2 t5).foldr max 0) :=
  approxHybridCoreWithFor_walk hP F _ _ pl hpl hfit hafit r (configContext_work_pos cfg profile)
    (configContext_valuation_le cfg)

/-- **The peak of the approximate policy core**, an equality, from `hybridBase`. -/
theorem approxHybridCoreWith_peak :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg)) t1 t2 t5).foldr max 0 :=
  ((approxHybridCoreWith_walk hP F cfg profile pl hpl hfit hafit r) true).2.1

/-- The walk ends where it started. -/
theorem approxHybridCoreWith_after :
    after (approxHybridCoreWith L cfg profile pl r t1 t2 t5) true (hybridBase (configContext cfg)) =
      hybridBase (configContext cfg) :=
  ((approxHybridCoreWith_walk hP F cfg profile pl hpl hfit hafit r) true).1

/-- The walk never misuses a qubit. -/
theorem approxHybridCoreWith_wellFormed :
    WellFormed (approxHybridCoreWith L cfg profile pl r t1 t2 t5) true
      (hybridBase (configContext cfg)) :=
  ((approxHybridCoreWith_walk hP F cfg profile pl hpl hfit hafit r) true).2.2

/-- The same with the base counted: `d + w + 4` plus the largest term. -/
theorem approxHybridCoreWith_peak_card (iso : FullControlIsolated (configContext cfg)) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 +
        (approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg)) t1 t2 t5).foldr max 0 := by
  rw [approxHybridCoreWith_peak hP F cfg profile pl hpl hfit hafit r, hybridBase_card iso]

/-- **Relation to the exact core** (odd `N`, valuation `0`): the approximate peak is the exact
peak or the base plus the largest leading-bit transform term, whichever is larger. -/
theorem approxHybridCoreWith_peak_eq_max (hv : valuation (configContext cfg) = 0) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      max ((hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation
          (hybridBase (configContext cfg)))
        ((hybridBase (configContext cfg)).card +
          max (Rec.qftPeakOf (truncPeak F.peak.need t1) (configContext cfg).work.width)
            (max (Rec.qftPeakOf (truncPeak F.peak.need t2) ((configContext cfg).data.width + 1))
              (Rec.qftPeakOf (truncPeak F.peak.need t5) (configContext cfg).work.width))) := by
  rw [approxHybridCoreWith_peak hP F cfg profile pl hpl hfit hafit r,
    hybridCoreWith_peak hP F cfg profile pl hpl hfit r, hv, approxPhasePeaksOf_foldr_zero,
    max_add_add_left]

/-- **The approximate core never peaks below the exact one** (odd `N`). -/
theorem hybridCoreWith_peak_le_approx (hv : valuation (configContext cfg) = 0) :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) ≤
      (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) := by
  rw [approxHybridCoreWith_peak_eq_max hP F cfg profile pl hpl hfit hafit r hv]
  exact le_max_left _ _

/-- **Equality with the exact core** when the three leading-bit terms are at most the exact term. -/
theorem approxHybridCoreWith_peak_eq_exact (hv : valuation (configContext cfg) = 0)
    (hle : max (Rec.qftPeakOf (truncPeak F.peak.need t1) (configContext cfg).work.width)
        (max (Rec.qftPeakOf (truncPeak F.peak.need t2) ((configContext cfg).data.width + 1))
          (Rec.qftPeakOf (truncPeak F.peak.need t5) (configContext cfg).work.width)) ≤
      (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width 0).foldr
        max 0) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) := by
  rw [approxHybridCoreWith_peak hP F cfg profile pl hpl hfit hafit r,
    hybridCoreWith_peak hP F cfg profile pl hpl hfit r, hv, approxPhasePeaksOf_foldr_zero,
    max_eq_left hle]

end Core

/-! ## `ownedFoot`, reach and the frame -/

section Foot
variable {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (r : PolicyPhases L (configContext cfg) pl)
include F

/-- The approximate core's `ownedFoot` lies in `coreOwned`: its Hadamards, roots and Steps 3/4
are the exact core's components (`hybridCoreWith_ownedFoot`), and the leading-bit transforms stay
in their register and the pools. -/
theorem approxHybridCoreWith_ownedFoot (hpl : CorePools (configContext cfg) pl) (t1 t2 t5 : ℕ) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).ownedFoot ⊆
      (coreOwned (configContext cfg)).toFinset := by
  let ctx := configContext cfg
  have hex := hybridCoreWith_ownedFoot F cfg profile pl r hpl
  simp only [hybridCoreWith, hybridCoreWithFor, policyStep1, policyStep2, policyStep5, policyLoad,
    LowGate.ownedFoot, Finset.union_subset_iff] at hex
  obtain ⟨⟨h1H, h1R, -⟩, ⟨-, h2R, -⟩, h3, h4, h5H, h5R, -⟩ := hex
  have hW := hpl.wires_subset
  have hT (t : ℕ) (z : Reg) := leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) t _ z
    le_rfl
  have work {q : ℕ} (h : q ∈ ctx.work.active.qubits) : q ∈ coreOwned ctx :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ h)))
  have dataCarry {q : ℕ} (h : q ∈ (ctx.data.grow 1).active.qubits) : q ∈ coreOwned ctx := by
    have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at hh
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))
  have ctW : ∀ t, (leadingCTWith (policyMiddle L pl) t ctx.work.active).ownedFoot ⊆
      (coreOwned ctx).toFinset := fun t =>
    (hT t _).trans (Finset.union_subset
      (fun q h => List.mem_toFinset.mpr (work (List.mem_toFinset.mp h))) hW)
  have ctD : ∀ t, (leadingCTWith (policyMiddle L pl) t (ctx.data.grow 1).active).ownedFoot ⊆
      (coreOwned ctx).toFinset := fun t =>
    (hT t _).trans (Finset.union_subset
      (fun q h => List.mem_toFinset.mpr (dataCarry (List.mem_toFinset.mp h))) hW)
  simp only [approxHybridCoreWith, approxHybridCoreWithFor, approxPolicyLoad, approxPolicyStep2,
    approxCTWith_eq_leading, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨⟨h1H, h1R, ctW t1⟩, ⟨ctD t2, h2R, ctD t2⟩, h3, h4, h5H, h5R, ctW t5⟩

/-- **Reach of the approximate core**: every qubit its walk can make live is in `coreOwned`. -/
theorem approxHybridCoreWith_reach (hpl : CorePools (configContext cfg) pl) (t1 t2 t5 : ℕ) :
    reach (approxHybridCoreWith L cfg profile pl r t1 t2 t5) ⊆
      (coreOwned (configContext cfg)).toFinset :=
  (LowGate.reach_subset_ownedFoot _).trans
    (approxHybridCoreWith_ownedFoot F cfg profile pl r hpl t1 t2 t5)

end Foot

section Frame
variable {L : PhaseProductLowerer} {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit hafit

/-- **The frame lemma for the approximate core.** From every `HybridSpace` live set `L`, in either direction,
the approximate core returns to `L`, peaks at `|L| + max (approxPhasePeaks …)`, well formed. -/
theorem approxHybridCoreWith_walk_frame {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (approxHybridCoreWith L cfg profile pl r t1 t2 t5)
      ((approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg)) t1 t2 t5).foldr max 0) :=
  (approxHybridCoreWith_walk hP F cfg profile pl hpl hfit hafit r).of_superset_of_reach hL.base_sub
    (approxHybridCoreWith_reach F cfg profile pl r hpl t1 t2 t5) fun q hq ho =>
      hL.owned_live q hq (List.mem_toFinset.mp ho)

/-- The peak from a `HybridSpace` live set. -/
theorem approxHybridCoreWith_peak_frame {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation Ls =
      Ls.card + (approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg)) t1 t2 t5).foldr max 0 :=
  ((approxHybridCoreWith_walk_frame hP F cfg profile pl hpl hfit hafit r hL) true).2.1

end Frame

/-! ## The approximate core as a `LowCore` -/

section Instance
variable {L : PhaseProductLowerer} {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
include hP F hpl hfit iso hcap

/-- **The approximate policy core as a `LowCore`**: `approxHybridLowSpec` (error
`stepErr K η + ctBound w t1 + 2·ctBound (d+1) t2 + ctBound w t5` against `cfg.idealGate` on the
core input code) with base `hybridBase`, term `max (approxPhasePeaks …)` and foot `coreOwned`. -/
noncomputable def approxHybridLowCore {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5) {K : ℝ} (hK : ArithConst K) :
    LowCore L.policy where
  toLowCoreSpec := approxHybridLowSpec hP cfg profile pl hpl hfit r iso hcap hafit hK
  base := hybridBase (configContext cfg)
  term := (approxPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
    (valuation (configContext cfg)) t1 t2 t5).foldr max 0
  walk := approxHybridCoreWith_walk hP F cfg profile pl hpl hfit hafit r
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := approxHybridCoreWith_reach F cfg profile pl r hpl t1 t2 t5

@[simp] theorem approxHybridLowCore_gate {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5) {K : ℝ} (hK : ArithConst K) :
    (approxHybridLowCore hP F cfg profile pl hpl hfit r iso hcap hafit hK).gate =
      approxHybridCoreWith L cfg profile pl r t1 t2 t5 := rfl

@[simp] theorem approxHybridLowCore_toLowCoreSpec {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5) {K : ℝ} (hK : ArithConst K) :
    (approxHybridLowCore hP F cfg profile pl hpl hfit r iso hcap hafit hK).toLowCoreSpec =
      approxHybridLowSpec hP cfg profile pl hpl hfit r iso hcap hafit hK := rfl

end Instance

/-! ## Values of the leading-bit budget at the 2048 widths -/

/-- `approxQftPeak` by ForShor's fuel recursions (`qftPeakF`, `peakReserveD`), which the kernel
evaluates. -/
theorem approxQftPeak_eq_fuel (P : ShorLoweringPolicy) (t n : ℕ) :
    approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t n =
      qftPeakF (truncPeak (peakReserveD P.negation P.widthRule (Policy.compile P)) t) (n + 1) n n := by
  rw [peakReserveD_eq, qftPeakF_eq _ _ _ _ (Nat.lt_succ_self n) le_rfl (Nat.le_succ n), max_self]
  rfl

theorem approxQftPeak_standard_85 :
    approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 85 2347 = 156 ∧ approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 85 2049 = 149 := by
  simp only [approxQftPeak_eq_fuel]
  decide +kernel

theorem approxQftPeak_standard_38 :
    approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 38 2153 = 110 ∧ approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2) 38 2049 = 112 := by
  simp only [approxQftPeak_eq_fuel]
  decide +kernel

/-- For comparison: the exact transforms at the same widths (`qp(2347) = 238`, `qp(2049) = 212`,
`qp(2153) = 240`), from `siteTerms`. -/
theorem qftPeak_standard_2048 :
    Rec.qftPeak standardPolicy2 2347 = 238 ∧ Rec.qftPeak standardPolicy2 2049 = 212 ∧
      Rec.qftPeak standardPolicy2 2153 = 240 := by
  have a := congrArg (fun l => l[1]?) siteTerms_standard_2347
  have b := congrArg (fun l => l[2]?) siteTerms_standard_2347
  have c := congrArg (fun l => l[1]?) siteTerms_standard_2153
  simp only [siteTerms] at a b c
  simp_all

theorem foldr_approx_standard_2347 :
    (approxPhasePeaks standardPolicy2 2048 2347 0 85 85 85).foldr max 0 = 1154 := by
  rw [approxPhasePeaks_foldr_zero, foldr_max_standard_2347, approxQftPeak_standard_85.1,
    approxQftPeak_standard_85.2]
  rfl

theorem foldr_approx_standard_2153 :
    (approxPhasePeaks standardPolicy2 2048 2153 0 38 38 38).foldr max 0 = 574 := by
  rw [approxPhasePeaks_foldr_zero, foldr_max_standard_2153, approxQftPeak_standard_38.1,
    approxQftPeak_standard_38.2]
  rfl

theorem foldr_approx_standard_2347_facts :
    (approxPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 2048 2347 0 85 85
      85).foldr max 0 = 1154 :=
  foldr_approx_standard_2347

theorem foldr_approx_standard_2153_facts :
    (approxPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 2048 2153 0 38 38
      38).foldr max 0 = 574 :=
  foldr_approx_standard_2153

/-! ### `P₀` at every cutoff -/

theorem peakReserve_P₀ (wx wz : ℕ) : Rec.peakReserve P₀ wx wz = 0 := by
  rw [Rec.peakReserve]
  rfl

theorem peakReserve_P₀_facts (wx wz : ℕ) :
    (PhaseProductLowerer.ofPolicyFacts P₀).peak.need wx wz = 0 := peakReserve_P₀ wx wz

/-- Under `P₀` every split costs the two sign bits: `aqp = 2` on two or more qubits. -/
theorem approxQftPeak_P₀ (t : ℕ) : ∀ n, approxQftPeak (PhaseProductLowerer.ofPolicyFacts P₀) t n = if 2 ≤ n then 2 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : 2 ≤ n
    · rw [approxQftPeak_split (PhaseProductLowerer.ofPolicyFacts P₀) t h2, peakReserve_P₀_facts, ih (n / 2) (by omega),
        ih (n - n / 2) (by omega)]
      simp only [h2, ↓reduceIte]
      split_ifs <;> omega
    · rw [approxQftPeak_lt_two (PhaseProductLowerer.ofPolicyFacts P₀) t (by omega)]
      simp [h2]

theorem foldr_approx_P₀_2048 {w : ℕ} (hw : w = 2347 ∨ w = 2153) (t1 t2 t5 : ℕ) :
    (approxPhasePeaks P₀ 2048 w 0 t1 t2 t5).foldr max 0 = 2 := by
  rw [approxPhasePeaks_foldr_zero, foldr_max_P₀_2048 hw, approxQftPeak_P₀, approxQftPeak_P₀,
    approxQftPeak_P₀]
  rcases hw with rfl | rfl <;> rfl

theorem foldr_approx_P₀_2048_facts {w : ℕ} (hw : w = 2347 ∨ w = 2153) (t1 t2 t5 : ℕ) :
    (approxPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts P₀).peak.need 2048 w 0 t1 t2 t5).foldr max 0
      = 2 :=
  foldr_approx_P₀_2048 hw t1 t2 t5

/-! ## The 2048-bit instances -/

section Bench

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg)) (hb : Bench2048 (configContext cfg))
include profile iso hb

/-- The approximate peak on a 2048-bit context: `(2048 + w + 4) + max`. -/
theorem approxHybridCoreWith_peak_bench (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
    {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases L (configContext cfg) pl) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      2048 + (configContext cfg).work.width + 4 +
        (approxPhasePeaksOf F.peak.need 2048 (configContext cfg).work.width 0 t1 t2 t5).foldr max 0 := by
  rw [approxHybridCoreWith_peak_card hP F cfg profile pl hpl hfit hafit r iso, hb.data,
    valuation_eq_zero_of_odd _ hb.odd]

/-- **`standardPolicy2`, `w = 2347`, `t = 85`: `4399 + 1154 = 5553`**, the exact core's value. -/
theorem approxHybridCoreWith_peak_standard_2347 (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (hafit : ApproxSitesFit standardLowerer (configContext cfg) pl 85 85 85)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    (approxHybridCoreWith standardLowerer cfg profile pl r 85 85 85).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4399 + 1154 := by
  rw [approxHybridCoreWith_peak_bench cfg profile iso hb pl hpl
    (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
    hfit hafit r, hw, foldr_approx_standard_2347_facts]

/-- **`standardPolicy2`, `w = 2153`, `t = 38`: `4205 + 574 = 4779`**, the exact core's value. -/
theorem approxHybridCoreWith_peak_standard_2153 (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2153)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (hafit : ApproxSitesFit standardLowerer (configContext cfg) pl 38 38 38)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    (approxHybridCoreWith standardLowerer cfg profile pl r 38 38 38).peakQubitsFor
        standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4205 + 574 := by
  rw [approxHybridCoreWith_peak_bench cfg profile iso hb pl hpl
    (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
    hfit hafit r, hw, foldr_approx_standard_2153_facts]

/-- **`P₀`, every cutoff: `4399 + 2` (`w = 2347`) and `4205 + 2` (`w = 2153`).** -/
theorem approxHybridCoreWith_peak_P₀ (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
    (hfit : CoreSitesFit P₀Lowerer (configContext cfg) pl) {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit P₀Lowerer (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases P₀Lowerer (configContext cfg) pl) :
    ((configContext cfg).work.width = 2347 →
      (approxHybridCoreWith P₀Lowerer cfg profile pl r t1 t2 t5).peakQubitsFor P₀Lowerer.policy.negation
        (hybridBase (configContext cfg)) = 4399 + 2) ∧
    ((configContext cfg).work.width = 2153 →
      (approxHybridCoreWith P₀Lowerer cfg profile pl r t1 t2 t5).peakQubitsFor P₀Lowerer.policy.negation
        (hybridBase (configContext cfg)) = 4205 + 2) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩ <;>
    rw [approxHybridCoreWith_peak_bench cfg profile iso hb pl hpl P₀_admissible
      (PhaseProductLowerer.ofPolicyFacts P₀) hfit hafit r, hw, foldr_approx_P₀_2048_facts (by omega)]

/-- **Side by side** (`standardPolicy2`, both levels): the approximate core at the measured cutoff
and the exact core have the same peak. -/
theorem approx_exact_peak_standard (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    ((configContext cfg).work.width = 2347 →
      ApproxSitesFit standardLowerer (configContext cfg) pl 85 85 85 →
      (approxHybridCoreWith standardLowerer cfg profile pl r 85 85 85).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4399 + 1154 ∧
        (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4399 + 1154) ∧
    ((configContext cfg).work.width = 2153 →
      ApproxSitesFit standardLowerer (configContext cfg) pl 38 38 38 →
      (approxHybridCoreWith standardLowerer cfg profile pl r 38 38 38).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4205 + 574 ∧
        (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (configContext cfg)) = 4205 + 574) :=
  ⟨fun hw ha => ⟨approxHybridCoreWith_peak_standard_2347 cfg profile iso hb pl hpl hw hfit ha r,
      hybridCoreWith_peak_standard_2347 cfg profile iso hb pl hpl hw hfit r⟩,
    fun hw ha => ⟨approxHybridCoreWith_peak_standard_2153 cfg profile iso hb pl hpl hw hfit ha r,
      hybridCoreWith_peak_standard_2153 cfg profile iso hb pl hpl hw hfit r⟩⟩

end Bench

/-! ## At every odd 2048-bit modulus (`cfg2048`) -/

section Every
open HybridLayout

variable {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
  (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl)

/-- **`standardPolicy2` at the measured cutoffs, every odd 2048-bit `N`**, on the canonical
`(43008, 43007)` pools: `4399 + 1154` at `η = 2⁻¹⁵⁰` (`t = 85`), `4205 + 574` at `η = 2⁻⁵³`
(`t = 38`). -/
theorem approxHybridCore2048_peak_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
      (pools2048 hN hR hc hctrl 43008 43007)) :
    (ℓ = Reference.m2048 →
      (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r 85 85 85).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 + 1154) ∧
    (ℓ = m53 →
      (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r 38 38 38).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) = 4205 + 574) := by
  have h := fit2048_standard hN hR hc hctrl hodd hℓ hx hz
  have ha := approxFit2048_standard hN hR hc hctrl hodd hℓ hx hz
  have hb := bench2048 hN hR hc hctrl hodd hℓ
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact approxHybridCoreWith_peak_standard_2347 _ _ (iso2048 hN hR hc hctrl) hb _ h.1
      (by rw [configContext_work_width, e, workWidth_m2048 hN]) h.2 (ha.1 e) r
  · exact approxHybridCoreWith_peak_standard_2153 _ _ (iso2048 hN hR hc hctrl) hb _ h.1
      (by rw [configContext_work_width, e, workWidth_m53 hN]) h.2 (ha.2 e) r

/-- `P₀`'s approximate retained terms fit the canonical `(1, 1)` pools at every cutoff. -/
theorem approxFit2048_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) (t1 t2 t5 : ℕ) :
    ApproxSitesFit P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1) t1 t2 t5 := by
  have h := fit2048_P₀ hN hR hc hctrl hodd hℓ
  rw [approxSitesFit_iff_widthFit h.1,
    regSize_canonicalPools_X _ (by rw [configContext_data_capacity]; have := hR.data; omega),
    regSize_canonicalPools_Z _ (by rw [configContext_work_capacity]; exact hR.work)]
  intro p _
  show 1 + (Policy.reserveNeed P₀ (p.1 + 1) (p.2 + 1)).1 ≤ 1 ∧ 1 + (Policy.reserveNeed P₀ (p.1 + 1) (p.2 + 1)).2 ≤ 1
  rw [reserveNeed_P₀]
  exact ⟨le_rfl, le_rfl⟩

/-- **`P₀`, every cutoff, every odd 2048-bit `N`**: `4399 + 2` / `4205 + 2`. -/
theorem approxHybridCore2048_peak_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) (t1 t2 t5 : ℕ)
    (r : PolicyPhases P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1)) :
    (ℓ = Reference.m2048 →
      (approxHybridCoreWith P₀Lowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 1 1) r t1 t2 t5).peakQubitsFor P₀Lowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 + 2) ∧
    (ℓ = m53 →
      (approxHybridCoreWith P₀Lowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 1 1) r t1 t2 t5).peakQubitsFor P₀Lowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4205 + 2) := by
  have h := fit2048_P₀ hN hR hc hctrl hodd hℓ
  have hp := approxHybridCoreWith_peak_P₀ _ (profile2048 hN hR hc hctrl) (iso2048 hN hR hc hctrl)
    (bench2048 hN hR hc hctrl hodd hℓ) _ h.1 h.2 (approxFit2048_P₀ hN hR hc hctrl hodd hℓ t1 t2 t5) r
  refine ⟨fun e => hp.1 ?_, fun e => hp.2 ?_⟩
  · rw [configContext_work_width, e, workWidth_m2048 hN]
  · rw [configContext_work_width, e, workWidth_m53 hN]

/-- **Exact vs approximate at every odd 2048-bit `N`** (`standardPolicy2`): equal peaks at both
levels. -/
theorem approx_exact_peak2048_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
      (pools2048 hN hR hc hctrl 43008 43007)) :
    (ℓ = Reference.m2048 →
      (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r 85 85 85).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) =
        (hybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl))) ∧
    (ℓ = m53 →
      (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r 38 38 38).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl)) =
        (hybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r).peakQubitsFor
          standardLowerer.policy.negation (hybridBase (ctx2048 hN hR hc hctrl))) := by
  have a := approxHybridCore2048_peak_standard hN hR hc hctrl hodd hℓ hx hz r
  have e := hybridCore2048_peak_standard hN hR hc hctrl hodd hℓ hx hz r
  exact ⟨fun h => (a.1 h).trans (e.1 h).symm, fun h => (a.2 h).trans (e.2 h).symm⟩

end Every

#print axioms approxCTWith_fact
#print axioms approxCTWith_adj_fact
#print axioms approxPolicyLoad_fact
#print axioms approxPolicyStep2_fact
#print axioms approxPhasePeaks_foldr_zero
#print axioms approxHybridCoreWithFor_walk
#print axioms approxHybridCoreWith_walk
#print axioms approxHybridCoreWith_peak
#print axioms approxHybridCoreWith_after
#print axioms approxHybridCoreWith_wellFormed
#print axioms approxHybridCoreWith_peak_card
#print axioms approxHybridCoreWith_peak_eq_max
#print axioms hybridCoreWith_peak_le_approx
#print axioms approxHybridCoreWith_peak_eq_exact
#print axioms approxHybridCoreWith_ownedFoot
#print axioms approxHybridCoreWith_reach
#print axioms approxHybridCoreWith_walk_frame
#print axioms approxHybridCoreWith_peak_frame
#print axioms approxHybridLowCore
#print axioms approxQftPeak_eq_fuel
#print axioms approxQftPeak_standard_85
#print axioms approxQftPeak_standard_38
#print axioms qftPeak_standard_2048
#print axioms foldr_approx_standard_2347
#print axioms foldr_approx_standard_2153
#print axioms approxQftPeak_P₀
#print axioms foldr_approx_P₀_2048
#print axioms approxHybridCoreWith_peak_bench
#print axioms approxHybridCoreWith_peak_standard_2347
#print axioms approxHybridCoreWith_peak_standard_2153
#print axioms approxHybridCoreWith_peak_P₀
#print axioms approx_exact_peak_standard
#print axioms approxHybridCore2048_peak_standard
#print axioms approxFit2048_P₀
#print axioms approxHybridCore2048_peak_P₀
#print axioms approx_exact_peak2048_standard

end Hybrid
