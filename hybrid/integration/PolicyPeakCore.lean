import PolicyHybridCore
import PolicyNumerals
import ReducedCore
import Hybrid.PolicyPeak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMul
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.LowererWalk
import ForShor.ShorVerification.Implementation.Lowerer.Facts

/-!
# The peak of the policy-taking hybrid core (adapter lemma 12)

ForShor's qubit-count model (`LowGate.peakQubitsFor`, `QubitCount/Statement.lean`), the same
`anc = scratchFor P.negation` charge as ForShor's `core_fact` (`QubitCount/Proofs/ModMul.lean`).

* `hybridPhasePeaks P d w v`: the per-site list (`siteTerms`, kernel-evaluated in
  `PolicyNumerals.lean`) followed by `qp(w - v)`, the C4b/C4c `lowWork` CTs. For odd `N`
  (`v = 0`) the extra entry equals the C1/C5 entry `qp(w)` and the maximum is unchanged
  (`hybridPhasePeaks_foldr_zero`); for even `N` the `lowWork` CTs have width `w - v`, not `w`.
* `hybridBase ctx = {ctrl, flag} ∪ data.active ∪ {dataTop} ∪ work.active ∪ {step4Helper}`.
  The Step-4 helper `work.reserve[0]` is the top bit of the accumulator; it is **included** in
  the base (either choice is sound; this one makes the walk return to its start set).
* `hybridCoreWith_peak` (**equality**): for every admissible `P`, under `CorePools` and
  `CoreSitesFit`,
  `peakQubitsFor P.negation (hybridBase ctx) = |hybridBase ctx| + max (hybridPhasePeaks P d w v)`,
  with `hybridCoreWith_after` (the walk ends at `hybridBase ctx`) and `hybridCoreWith_wellFormed`.
  No premise beyond those of `hybridCoreWith_eval`'s gate (`0 < w`, `v ≤ w` follow from the
  config and profile). `hybridBase_card` (`= d + w + 4`) needs `FullControlIsolated`.
* `referenceCore_peak`: ForShor's own reference core (`Policy.lowerGate P ctx.coreGate`) from any
  `MulSpace` set `L`, `= L.card + Rec.modMulPeakWith P (Rec.ppPeak P) …` (`core_fact` +
  `lower_walk`), and `referenceBase_mulSpace` / `referenceBase_card` for the minimal such set.
* 2048 instances (`Bench2048`, `standardPolicy2` and `P₀`), `peak_side_by_side_2347`.

## Scope

This is the controlled modular-multiplication **core** only, exactly as ForShor's `core_fact`:
the measured-readout loop, the QFTs on the exponent and on the recycled control, and the
classical control flow are outside both theorems.

## The base-set numbers, from the definitions (d = 2048, w = 2347)

* **4,399** `= (hybridBase ctx).card = d + w + 4`: control, flag, `data.active` (d), the carry bit
  `dataTop = data.reserve[0]`, `work.active` (w), and the Step-4 helper `work.reserve[0]`. It is
  the start set of `hybridCoreWith_peak`; peak `4399 + 1154 = 5553` for `standardPolicy2`.
* **4,398** (the `Q_hybrid` base `1 + (yW+1) + workW + 1`): the same set without
  the Step-4 helper. From that smaller start set the walk is not a return walk (Step 4 makes the
  helper live and the after-set keeps it), so it is not an instance of the equality above. This
  file proves the two-sided bound `hybridCoreWith_peak_without_helper`:
  `(|base| - 1) + root R1 ≤ peak ≤ |base| + max`, i.e. `4398 + 1154 = 5552 ≤ peak ≤ 5553` at 2048
  (`peak_without_helper_standard_2347`).
* **4,402** `= (coreOwned ctx).length = 2 + (d + data.capacity) + (w + work.capacity)`
  (`coreOwned_length`): every owned identity of the data and work registers, reserves included,
  plus control and flag. It is a static allocation, not a live set; `4402` is its value at the
  minimal `P₀` reserves `data.capacity = 3`, `work.capacity = 2` (`P₀Capacity.of_capacity`)
  (`coreOwned_length_P₀_2048`). With `standardPolicy2`'s pools in the reserves (at least
  `(43008, 43007)`, `coreSitesFit_standard_iff`) the static allocation grows accordingly;
  the live peak does not include idle pool qubits.
* The reference core's base (`referenceBase`) is `{ctrl, flag} ∪ (data.grow 1).active ∪ work.active
  ∪ scratch.active`, card `d + w + sW + 3` = **8,796** with `sW = d + w + 3 = 4398`, peak
  `8796 + 6428 = 15224` for `standardPolicy2` (`referenceCore_peak_standard_2347`).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The term list and the base set -/

/-- The per-site peak terms (`siteTerms`: root R1, C1/C5, C2/C3b/C4a, root R2, C3a, P3,
P4a/b, P4c, root R5) followed by the `lowWork` CTs C4b/C4c, `qp(w - v)`. -/
def hybridPhasePeaks (P : ShorLoweringPolicy) (d w v : ℕ) : List ℕ :=
  siteTerms P d w v ++ [Rec.qftPeak P (w - v)]

/-- `hybridPhasePeaks` for any reserve peak `need` (a lowerer's `F.peak.need`). -/
def hybridPhasePeaksOf (need : ℕ → ℕ → ℕ) (d w v : ℕ) : List ℕ :=
  siteTermsOf need d w v ++ [Rec.qftPeakOf need (w - v)]

theorem hybridPhasePeaks_eq_hybridPhasePeaksOf (P : ShorLoweringPolicy) (d w v : ℕ) :
    hybridPhasePeaks P d w v = hybridPhasePeaksOf (Rec.peakReserve P) d w v := rfl

/-- For odd `N` the extra C4b/C4c entry is the C1/C5 entry and the maximum is `siteTerms`'s. -/
theorem hybridPhasePeaks_foldr_zero (P : ShorLoweringPolicy) (d w : ℕ) :
    (hybridPhasePeaks P d w 0).foldr max 0 = (siteTerms P d w 0).foldr max 0 := by
  simp only [hybridPhasePeaks, siteTerms, List.cons_append, List.nil_append, List.foldr,
    Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte]
  apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

/-- The live set the core starts from and returns to. -/
def hybridBase (ctx : ArithmeticContext) : Finset ℕ :=
  insert ctx.ctrl (insert ctx.flag (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪
    regQubitSet ctx.work.active ∪ {step4Helper ctx}))

section Base

variable {ctx : ArithmeticContext}

theorem mem_hybridBase {q : ℕ} :
    q ∈ hybridBase ctx ↔ q = ctx.ctrl ∨ q = ctx.flag ∨ q ∈ ctx.data.active.qubits ∨
      q = dataTop ctx ∨ q ∈ ctx.work.active.qubits ∨ q = step4Helper ctx := by
  simp only [hybridBase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
    mem_regQubitSet]
  tauto

theorem hybridBase_pools {pl : PolicyPools} (hpl : CorePools ctx pl) :
    _root_.Disjoint (hybridBase ctx) (regQubitSet pl.X ∪ regQubitSet pl.Z) := by
  rw [Finset.disjoint_left]
  intro q hq hp
  have hp' : q ∈ pl.X.qubits ++ pl.Z.qubits := by
    rw [Finset.mem_union, mem_regQubitSet, mem_regQubitSet] at hp
    exact List.mem_append.mpr hp
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hpl.2.2 q hp'
  rcases mem_hybridBase.mp hq with h | h | h | h | h | h
  · exact h5 h
  · exact h4 h
  · exact h6 h
  · exact h1 h
  · exact h7 h
  · exact h2 h

theorem ctrl_mem_hybridBase : ctx.ctrl ∈ hybridBase ctx := mem_hybridBase.mpr (Or.inl rfl)

theorem flag_mem_hybridBase : ctx.flag ∈ hybridBase ctx :=
  mem_hybridBase.mpr (Or.inr (Or.inl rfl))

theorem dataTop_mem_hybridBase : dataTop ctx ∈ hybridBase ctx :=
  mem_hybridBase.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem step4Helper_mem_hybridBase : step4Helper ctx ∈ hybridBase ctx :=
  mem_hybridBase.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem data_sub_hybridBase : regQubitSet ctx.data.active ⊆ hybridBase ctx := fun _ hq =>
  mem_hybridBase.mpr (Or.inr (Or.inr (Or.inl (mem_regQubitSet.mp hq))))

theorem work_mem_hybridBase {q : ℕ} (hq : q ∈ ctx.work.active.qubits) : q ∈ hybridBase ctx :=
  mem_hybridBase.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))

theorem work_sub_hybridBase : regQubitSet ctx.work.active ⊆ hybridBase ctx := fun _ hq =>
  work_mem_hybridBase (mem_regQubitSet.mp hq)

theorem dataCarry_sub_hybridBase : regQubitSet (ctx.data.grow 1).active ⊆ hybridBase ctx := by
  intro q hq
  rw [mem_regQubitSet, dataCarry_qubits] at hq
  rcases List.mem_append.mp hq with h | h
  · exact data_sub_hybridBase (mem_regQubitSet.mpr h)
  · rw [List.mem_singleton.mp h]; exact dataTop_mem_hybridBase

theorem wide_sub_hybridBase (hw : 0 < ctx.work.width)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) :
    regQubitSet (Step3.wide s) ⊆ hybridBase ctx := by
  intro q hq
  rw [wide_eq_wideOf ctx s, mem_regQubitSet, wideOf_qubits ctx hw] at hq
  rcases List.mem_append.mp hq with h | h
  · exact dataCarry_sub_hybridBase (mem_regQubitSet.mpr h)
  · rw [List.mem_singleton.mp h]; exact work_mem_hybridBase (step3Helper_mem_work ctx hw)

theorem accum_sub_hybridBase : regQubitSet (coreLayout ctx).accum ⊆ hybridBase ctx := by
  intro q hq
  rw [mem_regQubitSet, Layout.accum_qubits] at hq
  rcases List.mem_append.mp hq with h | h
  · exact data_sub_hybridBase (mem_regQubitSet.mpr h)
  · rw [List.mem_singleton.mp h]; exact step4Helper_mem_hybridBase

theorem lowWork_sub_hybridBase : regQubitSet (coreLayout ctx).lowWork ⊆ hybridBase ctx :=
  fun _ hq => work_mem_hybridBase (List.mem_of_mem_take (mem_regQubitSet.mp hq))

theorem highWork_sub_hybridBase : regQubitSet (coreLayout ctx).highWork ⊆ hybridBase ctx :=
  fun _ hq => work_mem_hybridBase (List.mem_of_mem_drop (mem_regQubitSet.mp hq))

/-- **The base has `d + w + 4` qubits** when the control is isolated (`FullControlIsolated`, the
premise of `hybridCoreWith_eval`); the other distinctness facts are the context's layout. -/
theorem hybridBase_card (iso : FullControlIsolated ctx) :
    (hybridBase ctx).card = ctx.data.width + ctx.work.width + 4 := by
  have e : (coreLayout ctx).lowWork.qubits ++ (coreLayout ctx).highWork.qubits =
      ctx.work.active.qubits := by
    rw [← Layout.work_qubits, coreLayout_work]
  have hd := (coreLayout ctx).distinct
  rw [e] at hd
  change (ctx.flag :: dataTop ctx :: step4Helper ctx ::
    (ctx.work.active.qubits ++ ctx.data.active.qubits)).Nodup at hd
  have hctrl : ctx.ctrl ∉ ctx.flag :: dataTop ctx :: step4Helper ctx ::
      (ctx.work.active.qubits ++ ctx.data.active.qubits) := by
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨iso.2.2.2, fun h => iso.1 ?_, fun h => iso.2.1 ?_, fun h => iso.2.1 ?_,
      fun h => iso.1 ?_⟩
    · rw [h]; exact List.mem_append_right _ (dataTop_mem ctx)
    · rw [h]; exact List.mem_append_right _ (step4Helper_mem ctx)
    · exact List.mem_append_left _ h
    · exact List.mem_append_left _ h
  have hnd := List.nodup_cons.mpr ⟨hctrl, hd⟩
  have hset : hybridBase ctx = (ctx.ctrl :: ctx.flag :: dataTop ctx :: step4Helper ctx ::
      (ctx.work.active.qubits ++ ctx.data.active.qubits)).toFinset := by
    ext q
    rw [mem_hybridBase, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append]
    tauto
  rw [hset, List.toFinset_card_of_nodup hnd]
  have hw : ctx.work.width = ctx.work.active.qubits.length := rfl
  have hdw : ctx.data.width = ctx.data.active.qubits.length := rfl
  simp only [List.length_cons, List.length_append]
  omega

end Base

/-! ## Fit on the CT families -/

theorem ctSplitsFit_of_forall {fit : Reg → Reg → Prop} :
    ∀ (n : ℕ) (r : Reg), (∀ p ∈ ctSplitsFuel n r, fit p.1 p.2) → CTSplitsFit fit n r
  | 0, _, _ => trivial
  | n + 1, r, h => by
    show 2 ≤ regSize r → _
    intro h2
    have hle : ¬ regSize r ≤ 1 := by omega
    have e : ctSplitsFuel (n + 1) r = (leftReg r, rightReg r) ::
        (ctSplitsFuel n (rightReg r) ++ ctSplitsFuel n (leftReg r)) := by
      simp [ctSplitsFuel, hle]
    rw [e] at h
    exact ⟨h _ List.mem_cons_self,
      ctSplitsFit_of_forall n _ fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)),
      ctSplitsFit_of_forall n _ fun p hp =>
        h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))⟩

/-! ## The core walk -/

section Core

variable {L : PhaseProductLowerer}

/-- The core's term as the five steps produce it, in the widths of the context. -/
private theorem core_term_eq (need : ℕ → ℕ → ℕ) (d w v : ℕ) (hlo : ℕ) (hhigh : ℕ)
    (hh : hhigh = if v = 0 then 0 else 2 + need (v + 1) (d + 2)) (hl : hlo = w - v) :
    max (max (2 + need (d + 1) (w + 1)) (Rec.qftPeakOf need w))
      (max (max (Rec.qftPeakOf need (d + 1)) (2 + need (w + 1) (d + 2)))
        (max (max (Rec.qftPeakOf need (d + 2))
            (max (Rec.qftPeakOf need (d + 1)) (2 + need 2 (d + 2))))
          (max (max (Rec.qftPeakOf need (d + 1))
              (max (2 + need (hlo + 1) (d + 2)) (max (Rec.qftPeakOf need hlo) hhigh)))
            (max (2 + need (d + 2) (w + 1)) (Rec.qftPeakOf need w)))))
      = (hybridPhasePeaksOf need d w v).foldr max 0 := by
  subst hh hl
  simp only [hybridPhasePeaksOf, siteTermsOf, List.cons_append, List.nil_append, List.foldr]
  by_cases hv : v = 0
  · subst hv
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]
  · have hv' : 0 < v := Nat.pos_of_ne_zero hv
    simp only [hv, hv', ↓reduceIte]
    apply le_antisymm <;> simp only [max_le_iff] <;>
    simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

/-- **The core walk.** From `hybridBase ctx`, in either direction, the policy core returns to
`hybridBase ctx`, peaks at exactly `|hybridBase ctx| + max (hybridPhasePeaksOf F.peak.need d w v)` and is well
formed. -/
theorem hybridCoreWithFor_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (pl : PolicyPools)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl)
    (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width) :
    WalkFact (scratchFor L.policy.negation) (hybridBase ctx) (hybridCoreWithFor L ctx s pl r)
      ((hybridPhasePeaksOf F.peak.need ctx.data.width ctx.work.width (valuation ctx)).foldr max 0) := by
  have hpool := hybridBase_pools hpl
  have hct : ∀ r' : Reg, (∀ p ∈ ctSplits r', p ∈ coreSites ctx) →
      CTSplitsFit (PoolFit L pl) (regSize r') r' := fun r' h =>
    ctSplitsFit_of_forall _ _ fun p hp => hfit p (h p hp)
  have hcall : ∀ p, p ∈ coreCalls ctx → p ∈ coreSites ctx := fun p hp => List.mem_append_right _ hp
  have hstream : ∀ p, p ∈ streamSites (coreLayout ctx) → p ∈ coreSites ctx := fun p hp =>
    hcall p (List.mem_append_left _ (List.mem_append_right _ hp))
  have fW := hct ctx.work.active fun p hp => hcall p (List.mem_append_right _ hp)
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
  have f1 := policyStep1_fact hP F pl hpool ctx.hworkspace r.load fW ctrl_mem_hybridBase
    data_sub_hybridBase work_sub_hybridBase
  have f2 := policyStep2_fact hP F pl hpool ctx.hworkspace r.subtract fD dataCarry_sub_hybridBase
    work_sub_hybridBase
  have f3 := Step3.step3_fact hP F pl hpool s ctx.N fWide fD pP3 (wide_sub_hybridBase hw s)
    dataCarry_sub_hybridBase (work_mem_hybridBase (step3Helper_mem_work ctx hw))
    flag_mem_hybridBase
  have f4 := streamedComparator_fact hP F pl hpool (coreLayout ctx) (oddPart ctx) pLow pHigh fAcc
    fLow lowWork_sub_hybridBase highWork_sub_hybridBase accum_sub_hybridBase
    dataTop_mem_hybridBase step4Helper_mem_hybridBase flag_mem_hybridBase
  have f5 := policyStep5_fact hP F pl hpool ctx.hworkspace r.unload fW ctrl_mem_hybridBase
    dataCarry_sub_hybridBase work_sub_hybridBase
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
  exact core_term_eq F.peak.need _ _ _ _ _ rfl rfl

/-- From the base without the Step-4 helper, Step 1 alone already peaks at `(|base| - 1) + root R1`. -/
theorem hybridCoreWithFor_lower (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (pl : PolicyPools)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl)
    (iso : FullControlIsolated ctx) :
    (hybridBase ctx).card - 1 + (2 + F.peak.need (ctx.data.width + 1) (ctx.work.width + 1)) ≤
      (hybridCoreWithFor L ctx s pl r).peakQubitsFor L.policy.negation
        ((hybridBase ctx).erase (step4Helper ctx)) := by
  have hsub : (hybridBase ctx).erase (step4Helper ctx) ⊆ hybridBase ctx := Finset.erase_subset _ _
  have hpool : _root_.Disjoint ((hybridBase ctx).erase (step4Helper ctx))
      (regQubitSet pl.X ∪ regQubitSet pl.Z) :=
    Finset.disjoint_of_subset_left hsub (hybridBase_pools hpl)
  have hhw : step4Helper ctx ∉ ctx.work.active.qubits := fun h =>
    ctx.work.active_reserve_disjoint h (step4Helper_mem ctx)
  have hhd : step4Helper ctx ∉ ctx.data.active.qubits := fun h =>
    ctx.hworkspace.2.2 (List.mem_append_left _ h)
      (List.mem_append_right _ (step4Helper_mem ctx))
  have hc : ctx.ctrl ∈ (hybridBase ctx).erase (step4Helper ctx) := by
    refine Finset.mem_erase.mpr ⟨fun h => iso.2.1 ?_, ctrl_mem_hybridBase⟩
    rw [h]; exact List.mem_append_right _ (step4Helper_mem ctx)
  have hdL : regQubitSet ctx.data.active ⊆ (hybridBase ctx).erase (step4Helper ctx) :=
    fun q hq => Finset.mem_erase.mpr
      ⟨fun h => hhd (h ▸ mem_regQubitSet.mp hq), data_sub_hybridBase hq⟩
  have hwL : regQubitSet ctx.work.active ⊆ (hybridBase ctx).erase (step4Helper ctx) :=
    fun q hq => Finset.mem_erase.mpr
      ⟨fun h => hhw (h ▸ mem_regQubitSet.mp hq), work_sub_hybridBase hq⟩
  have fW : CTSplitsFit (PoolFit L pl) (regSize ctx.work.active) ctx.work.active :=
    ctSplitsFit_of_forall _ _ fun p hp => hfit p (List.mem_append_right _
      (List.mem_append_right _ hp))
  have h1 := (policyStep1_fact hP F pl hpool ctx.hworkspace r.load fW hc hdL hwL true).2.1
  have hcard : ((hybridBase ctx).erase (step4Helper ctx)).card = (hybridBase ctx).card - 1 :=
    Finset.card_erase_of_mem step4Helper_mem_hybridBase
  show _ ≤ peak (scratchFor L.policy.negation) (hybridCoreWithFor L ctx s pl r) true _
  unfold hybridCoreWithFor
  refine le_max_of_le_left ?_
  rw [h1, hcard]
  have e1 : regSize ctx.data.active = ctx.data.width := rfl
  have e2 : regSize ctx.work.active = ctx.work.width := rfl
  rw [e1, e2]
  omega

/-- Data width at most work width (re-proof of `Admission`'s private `work_at_least_data`). -/
theorem configContext_data_le_work {η : ℝ} (cfg : ModMulConfig η) :
    (configContext cfg).data.width ≤ (configContext cfg).work.width := by
  have he := cfg.env.precision.2.2
  change (configContext cfg).work.width = (configContext cfg).data.width + algorithm1ExtraBits η at he
  omega

theorem valuationFuel_le : ∀ (d n : ℕ), valuationFuel d n ≤ d
  | 0, _ => le_rfl
  | d + 1, n => by
    have := valuationFuel_le d (n / 2)
    simp only [valuationFuel]
    split_ifs <;> omega

theorem configContext_work_pos {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) : 0 < (configContext cfg).work.width :=
  List.length_pos_of_mem (step3Helper_mem cfg profile)

theorem configContext_valuation_le {η : ℝ} (cfg : ModMulConfig η) :
    valuation (configContext cfg) ≤ (configContext cfg).work.width :=
  (valuationFuel_le _ _).trans (configContext_data_le_work cfg)

variable {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit

theorem hybridCoreWith_walk :
    WalkFact (scratchFor L.policy.negation) (hybridBase (configContext cfg))
      (hybridCoreWith L cfg profile pl r)
      ((hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg))).foldr max 0) :=
  hybridCoreWithFor_walk hP F _ _ pl hpl hfit r (configContext_work_pos cfg profile)
    (configContext_valuation_le cfg)

/-- **Lemma 12: the peak of the policy-taking hybrid core** in ForShor's qubit-count model, an
equality. Started from `hybridBase` (control, flag, data with its carry bit, work, Step-4
helper), the peak with the scratch `L.policy.negation` charges is the base plus the largest per-site
term of `hybridPhasePeaks`. -/
theorem hybridCoreWith_peak :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg))).foldr max 0 :=
  ((hybridCoreWith_walk hP F cfg profile pl hpl hfit r) true).2.1

/-- The walk ends where it started. -/
theorem hybridCoreWith_after :
    after (hybridCoreWith L cfg profile pl r) true (hybridBase (configContext cfg)) =
      hybridBase (configContext cfg) :=
  ((hybridCoreWith_walk hP F cfg profile pl hpl hfit r) true).1

/-- The walk never misuses a qubit. -/
theorem hybridCoreWith_wellFormed :
    WellFormed (hybridCoreWith L cfg profile pl r) true (hybridBase (configContext cfg)) :=
  ((hybridCoreWith_walk hP F cfg profile pl hpl hfit r) true).2.2

/-- The same with the base counted: `d + w + 4` plus the largest term. -/
theorem hybridCoreWith_peak_card (iso : FullControlIsolated (configContext cfg)) :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 +
        (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg))).foldr max 0 := by
  rw [hybridCoreWith_peak hP F cfg profile pl hpl hfit r, hybridBase_card iso]

/-- **Without the Step-4 helper in the start set** (the `Q_hybrid` base): the peak lies between
`(|base| - 1) + root R1` (Step 1's root alone) and `|base| + max` (monotonicity of ForShor's walk). -/
theorem hybridCoreWith_peak_without_helper (iso : FullControlIsolated (configContext cfg)) :
    (hybridBase (configContext cfg)).card - 1 +
        (2 + F.peak.need ((configContext cfg).data.width + 1)
          ((configContext cfg).work.width + 1)) ≤
      (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation
        ((hybridBase (configContext cfg)).erase (step4Helper (configContext cfg))) ∧
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation
        ((hybridBase (configContext cfg)).erase (step4Helper (configContext cfg))) ≤
      (hybridBase (configContext cfg)).card +
        (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
          (valuation (configContext cfg))).foldr max 0 := by
  refine ⟨?_, ?_⟩
  · exact hybridCoreWithFor_lower hP F _ (coreStep3Layout cfg profile) pl hpl hfit r iso
  · rw [← hybridCoreWith_peak hP F cfg profile pl hpl hfit r]
    exact (QubitCount.mono (scratchFor L.policy.negation) _ true (Finset.erase_subset _ _)).2

end Core

/-! ## ForShor's reference core, side by side -/

section Reference

/-- ForShor's live set for one multiplication (`MulSpace`'s minimal set): control, flag, data
with its carry bit, work and scratch. -/
def referenceBase (ctx : ArithmeticContext) : Finset ℕ :=
  insert ctx.ctrl (insert ctx.flag (regQubitSet (ctx.data.grow 1).active ∪
    regQubitSet ctx.work.active ∪ regQubitSet ctx.scratch.active))

/-- **ForShor's reference core** (`L.lowerGate ctx.coreGate`, the scratch comparator), from
any `MulSpace` live set: `core_factL` composed with `lower_walkL`. -/
theorem referenceCore_peak {L : PhaseProductLowerer} (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (hws : L.GateWorkspaceOK ctx.coreGate) {Ls : Finset ℕ}
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl Ls) :
    (L.lowerGate ctx.coreGate hws).peakQubitsFor L.policy.negation Ls =
      Ls.card + Rec.modMulPeakWithL L F.peak.need (fun wx _ wz _ => F.peak.need wx wz)
        ctx.data.width ctx.data.capacity ctx.work.width ctx.work.capacity ctx.scratch.width
        ctx.scratch.capacity := by
  obtain ⟨g, -, p⟩ := core_factL (Lw := L) (need := F.peak.need)
    (pc := fun wx _ wz _ => F.peak.need wx wz) ctx.c ctx.N ctx.hworkspace ctx.hstep4 h
  exact (lower_walkL L F.peak.need F.peak.walk F.peak.cwalk hP ctx.coreGate hws true Ls g).2.trans p

variable {ctx : ArithmeticContext}

theorem mem_referenceBase {q : ℕ} :
    q ∈ referenceBase ctx ↔ q = ctx.ctrl ∨ q = ctx.flag ∨ q ∈ (ctx.data.grow 1).active.qubits ∨
      q ∈ ctx.work.active.qubits ∨ q ∈ ctx.scratch.active.qubits := by
  simp only [referenceBase, Finset.mem_insert, Finset.mem_union, mem_regQubitSet]
  tauto

private theorem own_act {e : ExtReg} {q : ℕ} (h : q ∈ e.active.qubits) : q ∈ e.ownedQubits :=
  List.mem_append_left _ h

private theorem own_res {e : ExtReg} {q : ℕ} (h : q ∈ e.reserve.qubits) : q ∈ e.ownedQubits :=
  List.mem_append_right _ h

/-- The minimal reference live set is a `MulSpace` (the layout facts of the context and the
isolated control). -/
theorem referenceBase_mulSpace (iso : FullControlIsolated ctx) :
    MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl (referenceBase ctx) := by
  have h4 := ctx.hstep4
  have hD : ∀ q, q ∈ (ctx.data.grow 1).ownedQubits → q ∈ ctx.data.ownedQubits := fun q h => by
    rwa [Gate.ExtReg.ownedQubits_grow] at h
  refine ⟨mem_referenceBase.mpr (Or.inl rfl), mem_referenceBase.mpr (Or.inr (Or.inl rfl)),
    fun q hq => mem_referenceBase.mpr (Or.inr (Or.inr (Or.inl (mem_regQubitSet.mp hq)))),
    fun q hq => mem_referenceBase.mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_regQubitSet.mp hq))))),
    fun q hq => mem_referenceBase.mpr (Or.inr (Or.inr (Or.inr (Or.inr (mem_regQubitSet.mp hq))))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hr
    rw [mem_regQubitSet] at hr
    rcases mem_referenceBase.mp hq with h | h | h | h | h
    · exact iso.1 (hD _ (h ▸ own_res hr))
    · exact h4.flag_not_data (h ▸ own_res hr)
    · exact (ctx.data.grow 1).active_reserve_disjoint h hr
    · exact h4.data_work_disjoint (own_res hr) (own_act h)
    · exact h4.data_scratch_disjoint (own_res hr) (own_act h)
  · rw [Finset.disjoint_left]
    intro q hq hr
    rw [mem_regQubitSet] at hr
    rcases mem_referenceBase.mp hq with h | h | h | h | h
    · exact iso.2.1 (h ▸ own_res hr)
    · exact h4.flag_not_work (h ▸ own_res hr)
    · exact h4.data_work_disjoint (own_act h) (own_res hr)
    · exact ctx.work.active_reserve_disjoint h hr
    · exact h4.work_scratch_disjoint (own_res hr) (own_act h)
  · rw [Finset.disjoint_left]
    intro q hq hr
    rw [mem_regQubitSet] at hr
    rcases mem_referenceBase.mp hq with h | h | h | h | h
    · exact iso.2.2.1 (h ▸ own_res hr)
    · exact h4.flag_not_scratch (h ▸ own_res hr)
    · exact h4.data_scratch_disjoint (own_act h) (own_res hr)
    · exact h4.work_scratch_disjoint (own_act h) (own_res hr)
    · exact ctx.scratch.active_reserve_disjoint h hr
  · rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mem_regQubitSet] at h1 h2
    exact h4.data_work_disjoint (own_res h1) (own_res h2)
  · rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mem_regQubitSet] at h1 h2
    exact h4.data_scratch_disjoint (own_res h1) (own_res h2)
  · rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mem_regQubitSet] at h1 h2
    exact h4.work_scratch_disjoint (own_res h1) (own_res h2)

/-- The reference live set has `(d + 1) + w + sW + 2` qubits. -/
theorem referenceBase_card (iso : FullControlIsolated ctx) :
    (referenceBase ctx).card = ctx.data.width + 1 + ctx.work.width + ctx.scratch.width + 2 := by
  have h4 := ctx.hstep4
  have hD : ∀ q, q ∈ (ctx.data.grow 1).ownedQubits → q ∈ ctx.data.ownedQubits := fun q h => by
    rwa [Gate.ExtReg.ownedQubits_grow] at h
  have hl : (ctx.ctrl :: ctx.flag :: ((ctx.data.grow 1).active.qubits ++ ctx.work.active.qubits ++
      ctx.scratch.active.qubits)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨iso.2.2.2, ⟨fun h => iso.1 (hD _ (own_act h)), fun h => iso.2.1 (own_act h)⟩,
        fun h => iso.2.2.1 (own_act h)⟩
    · simp only [List.mem_append, not_or]
      exact ⟨⟨fun h => h4.flag_not_data (own_act h), fun h => h4.flag_not_work (own_act h)⟩,
        fun h => h4.flag_not_scratch (own_act h)⟩
    · refine List.Nodup.append (List.Nodup.append (ctx.data.grow 1).active.nodup
        ctx.work.active.nodup fun a ha hb => h4.data_work_disjoint (own_act ha) (own_act hb))
        ctx.scratch.active.nodup ?_
      intro a ha hb
      rcases List.mem_append.mp ha with ha | ha
      · exact h4.data_scratch_disjoint (own_act ha) (own_act hb)
      · exact h4.work_scratch_disjoint (own_act ha) (own_act hb)
  have hset : referenceBase ctx = (ctx.ctrl :: ctx.flag :: ((ctx.data.grow 1).active.qubits ++
      ctx.work.active.qubits ++ ctx.scratch.active.qubits)).toFinset := by
    ext q
    rw [mem_referenceBase, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append]
    tauto
  rw [hset, List.toFinset_card_of_nodup hl]
  have e1 : (ctx.data.grow 1).active.qubits.length = ctx.data.width + 1 := regSize_dataCarry ctx
  have e2 : ctx.work.width = ctx.work.active.qubits.length := rfl
  have e3 : ctx.scratch.width = ctx.scratch.active.qubits.length := rfl
  simp only [List.length_cons, List.length_append]
  omega

/-- The reference scratch register has `d + w + 3` qubits on a fitting profile
(`old_scratch_width_fitting`); `4398` at `d = 2048`, `w = 2347`. -/
theorem scratch_width_fitting (profile : FactoringProfile ctx) :
    ctx.scratch.width = ctx.data.width + ctx.work.width + 3 := by
  have h := old_scratch_width_fitting ctx profile
  simp only [ExtReg.ownedQubits, List.length_append] at h
  have e1 : ctx.scratch.width = ctx.scratch.active.qubits.length := rfl
  have e2 : ctx.scratch.reserve.width = ctx.scratch.reserve.qubits.length := rfl
  omega

/-- The hybrid's static allocation `coreOwned` (`ReducedCore.lean`): control, flag and every owned
identity of data and work, reserves included. -/
theorem coreOwned_length :
    (coreOwned ctx).length = ctx.data.width + ctx.work.width + 2 + ctx.data.capacity +
      ctx.work.capacity := by
  simp only [coreOwned, ExtReg.ownedQubits, List.length_cons, List.length_append]
  have e1 : ctx.data.width = ctx.data.active.qubits.length := rfl
  have e2 : ctx.work.width = ctx.work.active.qubits.length := rfl
  have e3 : ctx.data.capacity = ctx.data.reserve.qubits.length := rfl
  have e4 : ctx.work.capacity = ctx.work.reserve.qubits.length := rfl
  omega

/-- `4402`: `coreOwned` at the 2048 widths with the minimal `P₀` reserves (3 data, 2 work). -/
theorem coreOwned_length_P₀_2048 (hd : ctx.data.width = 2048) (hw : ctx.work.width = 2347)
    (hcd : ctx.data.capacity = 3) (hcw : ctx.work.capacity = 2) : (coreOwned ctx).length = 4402 := by
  rw [coreOwned_length, hd, hw, hcd, hcw]

end Reference

/-! ## The 2048-bit instances -/

section Bench

theorem foldr_max_standard_2347 :
    (hybridPhasePeaks standardPolicy2 2048 2347 0).foldr max 0 = 1154 := by
  rw [hybridPhasePeaks_foldr_zero, siteTerms_standard_2347]; rfl

theorem foldr_max_standard_2153 :
    (hybridPhasePeaks standardPolicy2 2048 2153 0).foldr max 0 = 574 := by
  rw [hybridPhasePeaks_foldr_zero, siteTerms_standard_2153]; rfl

theorem foldr_max_P₀_2048 {w : ℕ} (hw : w = 2347 ∨ w = 2153) :
    (hybridPhasePeaks P₀ 2048 w 0).foldr max 0 = 2 := by
  rw [hybridPhasePeaks_foldr_zero, siteTerms_P₀_2048 hw]; rfl

theorem foldr_max_standard_2347_facts :
    (hybridPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 2048 2347 0).foldr
      max 0 = 1154 := by
  show (hybridPhasePeaks standardPolicy2 2048 2347 0).foldr max 0 = 1154
  rw [hybridPhasePeaks_foldr_zero, siteTerms_standard_2347]; rfl

theorem foldr_max_standard_2153_facts :
    (hybridPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 2048 2153 0).foldr
      max 0 = 574 := by
  show (hybridPhasePeaks standardPolicy2 2048 2153 0).foldr max 0 = 574
  rw [hybridPhasePeaks_foldr_zero, siteTerms_standard_2153]; rfl

theorem foldr_max_P₀_2048_facts {w : ℕ} (hw : w = 2347 ∨ w = 2153) :
    (hybridPhasePeaksOf (PhaseProductLowerer.ofPolicyFacts P₀).peak.need 2048 w 0).foldr max 0 = 2 := by
  show (hybridPhasePeaks P₀ 2048 w 0).foldr max 0 = 2
  rw [hybridPhasePeaks_foldr_zero, siteTerms_P₀_2048 hw]; rfl

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg)) (hb : Bench2048 (configContext cfg))
include profile iso hb

/-- The hybrid peak on a 2048-bit context: `(2048 + w + 4) + max`. -/
theorem hybridCoreWith_peak_bench (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) {L : PhaseProductLowerer}
    (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    (hfit : CoreSitesFit L (configContext cfg) pl) (r : PolicyPhases L (configContext cfg) pl) :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation (hybridBase (configContext cfg)) =
      2048 + (configContext cfg).work.width + 4 +
        (hybridPhasePeaksOf F.peak.need 2048 (configContext cfg).work.width 0).foldr max 0 := by
  rw [hybridCoreWith_peak_card hP F cfg profile pl hpl hfit r iso, hb.data,
    valuation_eq_zero_of_odd _ hb.odd]

/-- **`standardPolicy2`, `w = 2347`: `4399 + 1154 = 5553`.** -/
theorem hybridCoreWith_peak_standard_2347 (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor standardLowerer.policy.negation
      (hybridBase (configContext cfg)) = 4399 + 1154 := by
  rw [hybridCoreWith_peak_bench cfg profile iso hb pl hpl (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hfit r, hw, foldr_max_standard_2347_facts]

/-- **`standardPolicy2`, `w = 2153`: `4205 + 574 = 4779`.** -/
theorem hybridCoreWith_peak_standard_2153 (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2153)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor standardLowerer.policy.negation
      (hybridBase (configContext cfg)) = 4205 + 574 := by
  rw [hybridCoreWith_peak_bench cfg profile iso hb pl hpl (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hfit r, hw, foldr_max_standard_2153_facts]

/-- **`P₀`: `4399 + 2 = 4401` (`w = 2347`) and `4205 + 2 = 4207` (`w = 2153`).** -/
theorem hybridCoreWith_peak_P₀ (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit P₀Lowerer (configContext cfg) pl)
    (r : PolicyPhases P₀Lowerer (configContext cfg) pl) :
    ((configContext cfg).work.width = 2347 →
      (hybridCoreWith P₀Lowerer cfg profile pl r).peakQubitsFor P₀Lowerer.policy.negation
        (hybridBase (configContext cfg)) = 4399 + 2) ∧
    ((configContext cfg).work.width = 2153 →
      (hybridCoreWith P₀Lowerer cfg profile pl r).peakQubitsFor P₀Lowerer.policy.negation
        (hybridBase (configContext cfg)) = 4205 + 2) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩ <;>
    rw [hybridCoreWith_peak_bench cfg profile iso hb pl hpl P₀_admissible
      (PhaseProductLowerer.ofPolicyFacts P₀) hfit r, hw,
      foldr_max_P₀_2048_facts (by omega)]

/-- **Without the Step-4 helper**, `standardPolicy2` at `w = 2347`: `5552 ≤ peak ≤ 5553`. -/
theorem peak_without_helper_standard_2347 (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl) :
    4398 + 1154 ≤ (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor
        standardLowerer.policy.negation
        ((hybridBase (configContext cfg)).erase (step4Helper (configContext cfg))) ∧
      (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor standardLowerer.policy.negation
        ((hybridBase (configContext cfg)).erase (step4Helper (configContext cfg))) ≤ 4399 + 1154 := by
  have h := hybridCoreWith_peak_without_helper (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) cfg profile pl hpl hfit r iso
  have hR1 : 2 + (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need (2048 + 1)
      (2347 + 1) = 1154 := by
    show 2 + Rec.peakReserve standardPolicy2 (2048 + 1) (2347 + 1) = 1154
    have := congrArg List.head? siteTerms_standard_2347
    simpa [siteTerms] using this
  rw [hybridBase_card iso, hb.data, hw, valuation_eq_zero_of_odd _ hb.odd,
    foldr_max_standard_2347_facts, hR1] at h
  exact h

/-- **ForShor's reference core at `w = 2347`: `8796 + 6428 = 15224`**, from its minimal
`MulSpace` set (`referenceBase`, scratch width `4398`). -/
theorem referenceCore_peak_standard_2347 (hw : (configContext cfg).work.width = 2347)
    (hws : standardLowerer.GateWorkspaceOK (configContext cfg).coreGate) :
    (standardLowerer.lowerGate (configContext cfg).coreGate hws).peakQubitsFor
        standardLowerer.policy.negation (referenceBase (configContext cfg)) = 8796 + 6428 := by
  have hs : (configContext cfg).scratch.width = 4398 := by
    rw [scratch_width_fitting profile, hb.data, hw]
  rw [referenceCore_peak (standardPolicy_admissible 2 (by decide))
    (PhaseProductLowerer.ofPolicyFacts standardPolicy2) _ hws
    (referenceBase_mulSpace iso), referenceBase_card iso, hb.data, hw, hs]
  have e : Rec.modMulPeakWithL standardLowerer
      (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need
      (fun wx _ wz _ => (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need wx wz) 2048
      (configContext cfg).data.capacity 2347 (configContext cfg).work.capacity 4398
      (configContext cfg).scratch.capacity =
    Rec.modMulPeakWith standardPolicy2 (Rec.ppPeak standardPolicy2) 2048 0 2347 0 4398 0 := rfl
  rw [e, Rec.modMulPeakWith, baselineTerms_standard.1]
  rfl

/-- **Side by side at `d = 2048`, `w = 2347`, `standardPolicy2`**, both in ForShor's
`peakQubitsFor`: the policy hybrid core from `hybridBase` (`4399 + 1154`) and ForShor's reference
core from `referenceBase` (`8796 + 6428`). Both are the core only. -/
theorem peak_side_by_side_2347 (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hw : (configContext cfg).work.width = 2347)
    (hfit : CoreSitesFit standardLowerer (configContext cfg) pl)
    (r : PolicyPhases standardLowerer (configContext cfg) pl)
    (hws : standardLowerer.GateWorkspaceOK (configContext cfg).coreGate) :
    (hybridCoreWith standardLowerer cfg profile pl r).peakQubitsFor standardLowerer.policy.negation
        (hybridBase (configContext cfg)) = 4399 + 1154 ∧
      (standardLowerer.lowerGate (configContext cfg).coreGate hws).peakQubitsFor
        standardLowerer.policy.negation (referenceBase (configContext cfg)) = 8796 + 6428 :=
  ⟨hybridCoreWith_peak_standard_2347 cfg profile iso hb pl hpl hw hfit r,
    referenceCore_peak_standard_2347 cfg profile iso hb hw hws⟩

end Bench

#print axioms hybridPhasePeaks_foldr_zero
#print axioms hybridBase_pools
#print axioms hybridBase_card
#print axioms ctSplitsFit_of_forall
#print axioms hybridCoreWithFor_walk
#print axioms hybridCoreWithFor_lower
#print axioms hybridCoreWith_walk
#print axioms hybridCoreWith_peak
#print axioms hybridCoreWith_after
#print axioms hybridCoreWith_wellFormed
#print axioms hybridCoreWith_peak_card
#print axioms hybridCoreWith_peak_without_helper
#print axioms referenceCore_peak
#print axioms referenceBase_mulSpace
#print axioms referenceBase_card
#print axioms scratch_width_fitting
#print axioms coreOwned_length
#print axioms coreOwned_length_P₀_2048
#print axioms foldr_max_standard_2347
#print axioms foldr_max_standard_2153
#print axioms foldr_max_P₀_2048
#print axioms hybridCoreWith_peak_bench
#print axioms hybridCoreWith_peak_standard_2347
#print axioms hybridCoreWith_peak_standard_2153
#print axioms hybridCoreWith_peak_P₀
#print axioms peak_without_helper_standard_2347
#print axioms referenceCore_peak_standard_2347
#print axioms peak_side_by_side_2347

end Hybrid
