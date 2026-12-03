import LowCore
import Hybrid.ComparatorApprox

/-!
# Approximate comparator transforms in the policy core

The policy core of `ApproxPolicyCore` with, in addition, leading-bit transforms
`approxCTWith (policyMiddle L pl) t` (retained terms the policy's products) at three of
the four comparator transform families:

* `tW`: Step 3 compare transforms on `wide = dataCarry ++ [step3Helper]` (4 occurrences);
* `tD`: Step 3 subtraction transforms on `dataCarry` (2 occurrences);
* `tA`: Step 4 accumulator transforms on `accum = data ++ [step4Helper]` (4 occurrences);
* `tL`: Step 4 `a = 1` transforms on `lowWork` (2 occurrences, the `CT†` of `fourierMul`).

The `a = −M` scaled transform on `lowWork` (2 occurrences) stays exact: no certified approximation
of a scaled kernel exists (`ComparatorApprox.scaled_dropped_turn`).

* `approxCmpCoreWithMid_error_on`: against the exact core with the same middle, on the pool code,
  allowance `ctBound w t1 + 2 ctBound (d+1) t2 + ctBound w t5 + cmpAllowance`.
* `approxCmpCoreWith_error_exact`: the policy version (premises `CoreSitesFit`, `ApproxSitesFit`
  and the new `CmpApproxSitesFit`).
* `approxCmpCoreWith_error`, `approxCmpLowSpec`: against `cfg.idealGate` on the core input code,
  with `stepErr K η` added, as a `LowCoreSpec`, so `lowRounds_dist_of_specs` applies verbatim:
  the dirty-helper residue is part of the per-round error and needs no separate composition rule.
* `approxStep4_helper_residue`: the policy Step 4 with approximate `accum`/`lowWork` transforms
  leaves a helper-`1` component of norm `≤ (4 ctBound |accum| tA + 2 ctBound |lowWork| tL) ‖ψ‖`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## Pools off the comparator registers -/

private theorem outside_of_off {pl : PolicyPools} {r : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits) : OutsideStable r.qubits pl.code := by
  intro b u hb hu q hq
  rw [hu q (h q hq)]
  exact hb q hq

private theorem disjoint_of_off {pl : PolicyPools} {r : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits) :
    r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
  fun q hr hp => h q hp hr

section Pools
variable {ctx : ArithmeticContext} {pl : PolicyPools}

theorem CorePools.not_wide (h : CorePools ctx pl)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (Step3.wide s).qubits := by
  intro q hq hw
  change q ∈ (ctx.data.grow 1).active.qubits ++ [step3Helper ctx] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h.not_dataCarry q hq hw
  · exact (h.2.2 q hq).2.2.1 (List.mem_singleton.mp hw)

theorem CorePools.not_accum (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (coreLayout ctx).accum.qubits := by
  intro q hq hw
  rw [Layout.accum_qubits] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (h.2.2 q hq).2.2.2.2.2.1 hw
  · exact (h.2.2 q hq).2.1 (List.mem_singleton.mp hw)

theorem CorePools.not_lowWork (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (coreLayout ctx).lowWork.qubits := by
  intro q hq hw
  apply h.not_work q hq
  rw [← coreLayout_work, Layout.work_qubits]
  exact List.mem_append_left _ hw

end Pools

/-! ## The core -/

/-- Retained-term sites of the comparator's approximate transforms. -/
def cmpApproxSites (ctx : ArithmeticContext) (tW tD tA tL : ℕ) : Sites :=
  approxSplits tW (wideOf ctx) ++ approxSplits tD (dataCarry ctx) ++
    approxSplits tA (coreLayout ctx).accum ++ approxSplits tL (coreLayout ctx).lowWork

/-- **New premise.** The policy's products fit the pools at the retained terms of the comparator's
approximate transforms (the analogue of `ApproxSitesFit`). -/
def CmpApproxSitesFit (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools)
    (tW tD tA tL : ℕ) : Prop :=
  ∀ p ∈ cmpApproxSites ctx tW tD tA tL, PoolFit L pl p.1 p.2

attribute [local instance] decDisjoint in
instance CmpApproxSitesFit.decidable (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (pl : PolicyPools) (tW tD tA tL : ℕ) : Decidable (CmpApproxSitesFit L ctx pl tW tD tA tL) := by
  unfold CmpApproxSitesFit
  infer_instance

/-- Step 3 with approximate `wide` (`tW`) and `dataCarry` (`tD`) transforms. -/
def approxStep3With (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (m : Middle)
    (tW tD : ℕ) : LowGate :=
  ComparatorApprox.step3With m s ctx.N (approxCTWith m tW (wideOf ctx))
    (approxCTWith m tD (dataCarry ctx))

/-- Step 4 with approximate `accum` (`tA`) and `a = 1` `lowWork` (`tL`) transforms; the `a = −M`
transform exact. -/
def approxStep4With (ctx : ArithmeticContext) (m : Middle) (tA tL : ℕ) : LowGate :=
  ComparatorApprox.streamedComparatorWith m (coreLayout ctx) (oddPart ctx)
    (approxCTWith m tA (coreLayout ctx).accum)
    (scaledCT m (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
    (approxCTWith m tL (coreLayout ctx).lowWork)

def approxCmpCoreWithMid {L : PhaseProductLowerer} (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    {pl : PolicyPools} (r : PolicyPhases L ctx pl) (m : Middle) (t1 t2 t5 tW tD tA tL : ℕ) :
    LowGate :=
  approxPolicyLoad m t1 r.load ;;
  approxPolicyStep2 m t2 r.subtract ;;
  approxStep3With ctx s m tW tD ;;
  approxStep4With ctx m tA tL ;;
  (approxPolicyLoad m t5 r.unload).adj

/-- **The approximate-comparator policy core.** `approxHybridCoreWith` with, in addition, the
comparator's `wide`, `dataCarry`, `accum` and `a = 1` `lowWork` transforms replaced by leading-bit
transforms with cutoffs `tW`, `tD`, `tA`, `tL`; every phase product is the policy's. -/
def approxCmpCoreWith (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (t1 t2 t5 tW tD tA tL : ℕ) : LowGate :=
  approxCmpCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r (policyMiddle L pl)
    t1 t2 t5 tW tD tA tL

/-- The exact Step 3 is the instance with the exact transforms. -/
theorem approxStep3With_exact_transforms (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (m : Middle) :
    ComparatorApprox.step3With m s ctx.N (scaledCT m 1 (Step3.wide s)) (scaledCT m 1 (dataCarry ctx)) =
      Step3.step3 m s ctx.N := rfl

/-! ## Middle calls -/

section Calls
variable {L : PhaseProductLowerer} {pl : PolicyPools}

/-- Calls of the approximate Step 3. -/
def approxStep3Sites (ctx : ArithmeticContext) (tW tD : ℕ) : Sites :=
  approxSplits tW (wideOf ctx) ++ (approxSplits tD (dataCarry ctx) ++
    ([(qubitReg ctx.flag, dataCarry ctx)] ++ approxSplits tD (dataCarry ctx)))

theorem approxStep3With_callsOnly (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (tW tD : ℕ) :
    CallsOnly (approxStep3Sites ctx tW tD) fun m => approxStep3With ctx s m tW tD := by
  have hW := approxCTWith_callsOnly tW (wideOf ctx)
  have hA : CallsOnly (approxSplits tW (wideOf ctx)) fun m =>
      fourierTranslate (approxCTWith m tW (wideOf ctx))
        (phaseGradient (Step3.wide s) (-(ctx.N : ℤ))) :=
    hW.seq' ((CallsOnly.const _ _).seq' hW.adj)
  have hcmp : CallsOnly (approxSplits tW (wideOf ctx)) fun m =>
      ComparatorApprox.comparisonWith s ctx.N (approxCTWith m tW (wideOf ctx)) :=
    ((CallsOnly.const _ (LowGate.CNOT (step3Helper ctx) ctx.flag)).seq'
      (hA.seq' ((CallsOnly.const _ (LowGate.CNOT (step3Helper ctx) ctx.flag)).seq' hA.adj))).seq'
      (CallsOnly.const _ (LowGate.X ctx.flag))
  have hD := approxCTWith_callsOnly tD (dataCarry ctx)
  have hT := hD.seq ((CallsOnly.call (qubitReg ctx.flag) (dataCarry ctx)
    (2 * ((-(ctx.N : ℤ) : ℤ) : ℚ) / ASize (dataCarry ctx))).seq hD.adj)
  exact hcmp.seq hT

/-- Calls of the approximate Step 4. -/
def approxStep4Sites (ctx : ArithmeticContext) (tA tL : ℕ) : Sites :=
  approxSplits tA (coreLayout ctx).accum ++ [((coreLayout ctx).lowWork, (coreLayout ctx).accum)] ++
    ctSplits (coreLayout ctx).lowWork ++ approxSplits tL (coreLayout ctx).lowWork ++
    (if regSize (coreLayout ctx).highWork = 0 then [] else
      [((coreLayout ctx).highWork, (coreLayout ctx).accum)])

theorem approxStep4With_callsOnly (ctx : ArithmeticContext) (tA tL : ℕ) :
    CallsOnly (approxStep4Sites ctx tA tL) fun m => approxStep4With ctx m tA tL := by
  let l := coreLayout ctx
  let a : ℤ := -(oddPart ctx : ℤ)
  have hF := approxCTWith_callsOnly tA l.accum
  have hFa := scaledCT_callsOnly a l.lowWork
  have hF1 := approxCTWith_callsOnly tL l.lowWork
  have hbody : CallsOnly (approxStep4Sites ctx tA tL) fun m =>
      ComparatorApprox.streamBodyWith m l (oddPart ctx) (approxCTWith m tA l.accum)
        (scaledCT m a l.lowWork) (approxCTWith m tL l.lowWork) := by
    unfold ComparatorApprox.streamBodyWith
    by_cases h : regSize l.highWork = 0
    · simp only [h, ite_true]
      have hb := hF.seq ((CallsOnly.call l.lowWork l.accum
        (2 * (a : ℚ) / (ASize l.lowWork * ASize l.accum))).seq ((hFa.seq hF1.adj).seq
          ((CallsOnly.call l.lowWork l.accum (-2 / (ASize l.lowWork * ASize l.accum))).seq hF.adj)))
      refine hb.mono ?_
      intro p hp
      simp only [approxStep4Sites, List.mem_append, List.mem_singleton] at hp ⊢
      tauto
    · simp only [h, ite_false]
      have hb := hF.seq (((CallsOnly.call l.highWork l.accum (2 * (a : ℚ) / ASize l.accum)).seq
        (CallsOnly.call l.lowWork l.accum (2 * (a : ℚ) / (ASize l.lowWork * ASize l.accum)))).seq
          ((hFa.seq hF1.adj).seq
            ((CallsOnly.call l.lowWork l.accum (-2 / (ASize l.lowWork * ASize l.accum))).seq hF.adj)))
      have h' : ¬regSize (coreLayout ctx).highWork = 0 := h
      refine hb.mono ?_
      intro p hp
      simp only [approxStep4Sites, h', ↓reduceIte, List.mem_append, List.mem_singleton] at hp ⊢
      tauto
  exact (CallsOnly.const _ (maskedCopy l)).seq'
    (hbody.seq' ((CallsOnly.const _ (maskedCopy l)).seq' hbody.adj))

/-- Every operand pair of the approximate-comparator core. -/
def approxCmpCoreCalls (ctx : ArithmeticContext) (t1 t2 t5 tW tD tA tL : ℕ) : Sites :=
  approxSplits t1 ctx.work.active ++ approxSplits t2 (dataCarry ctx) ++
    approxStep3Sites ctx tW tD ++ approxStep4Sites ctx tA tL ++ approxSplits t5 ctx.work.active

theorem approxCmpCoreWithMid_callsOnly (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (r : PolicyPhases L ctx pl)
    (t1 t2 t5 tW tD tA tL : ℕ) :
    CallsOnly (approxCmpCoreCalls ctx t1 t2 t5 tW tD tA tL) fun m =>
      approxCmpCoreWithMid ctx s r m t1 t2 t5 tW tD tA tL :=
  (approxPolicyLoad_callsOnly t1 r.load).seq ((approxPolicyStep2_callsOnly t2 r.subtract).seq
    ((approxStep3With_callsOnly ctx s tW tD).seq ((approxStep4With_callsOnly ctx tA tL).seq
      (approxPolicyLoad_callsOnly t5 r.unload).adj))) |>.mono fun q hq => by
    simp only [approxCmpCoreCalls, List.mem_append] at hq ⊢
    tauto

/-- `CoreSitesFit`, `ApproxSitesFit` and `CmpApproxSitesFit` cover every middle call. -/
theorem approxCmpCoreCalls_fit {ctx : ArithmeticContext} {t1 t2 t5 tW tD tA tL : ℕ}
    (hfit : CoreSitesFit L ctx pl) (hafit : ApproxSitesFit L ctx pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL) :
    ∀ p ∈ approxCmpCoreCalls ctx t1 t2 t5 tW tD tA tL, PoolFit L pl p.1 p.2 := by
  intro p hp
  have hA : p ∈ approxRetainedSites ctx t1 t2 t5 → PoolFit L pl p.1 p.2 := hafit p
  have hC : p ∈ cmpApproxSites ctx tW tD tA tL → PoolFit L pl p.1 p.2 := hcfit p
  have hE : p ∈ coreSites ctx → PoolFit L pl p.1 p.2 := hfit p
  simp only [approxRetainedSites, cmpApproxSites, coreSites, coreCalls, rootSites, step3Sites,
    translationSites, streamSites, List.mem_append, List.mem_cons] at hA hC hE
  simp only [approxCmpCoreCalls, approxStep3Sites, approxStep4Sites, List.mem_append,
    List.mem_singleton] at hp
  tauto

theorem approxCmpCoreWith_eq_fitMiddle (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hfit : CoreSitesFit L (configContext cfg) pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL =
      approxCmpCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r
        (fitMiddle L pl coreFallback) t1 t2 t5 tW tD tA tL :=
  approxCmpCoreWithMid_callsOnly _ _ r t1 t2 t5 tW tD tA tL _ _ fun p hp θ => by
    have hf := approxCmpCoreCalls_fit hfit hafit hcfit p hp
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

theorem approxStep4With_eq_fitMiddle {ctx : ArithmeticContext} {tW tD tA tL : ℕ}
    (hfit : CoreSitesFit L ctx pl) (hcfit : CmpApproxSitesFit L ctx pl tW tD tA tL) :
    approxStep4With ctx (policyMiddle L pl) tA tL =
      approxStep4With ctx (fitMiddle L pl coreFallback) tA tL :=
  approxStep4With_callsOnly ctx tA tL _ _ fun p hp θ => by
    have hf : PoolFit L pl p.1 p.2 := by
      have hC : p ∈ cmpApproxSites ctx tW tD tA tL → PoolFit L pl p.1 p.2 := hcfit p
      have hE : p ∈ coreSites ctx → PoolFit L pl p.1 p.2 := hfit p
      simp only [cmpApproxSites, coreSites, coreCalls, rootSites, step3Sites, translationSites,
        streamSites, List.mem_append, List.mem_cons] at hC hE
      simp only [approxStep4Sites, List.mem_append, List.mem_singleton] at hp
      tauto
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

end Calls

/-! ## Errors -/

/-- The comparator's share of the allowance. The `a = −M` transforms contribute `0` (exact). -/
def cmpAllowance (ctx : ArithmeticContext) (tW tD tA tL : ℕ) : ℚ :=
  4 * ctBound (regSize (wideOf ctx)) tW + 2 * ctBound (regSize (dataCarry ctx)) tD +
    (4 * ctBound (regSize (coreLayout ctx).accum) tA + 2 * 0 +
      2 * ctBound (regSize (coreLayout ctx).lowWork) tL)

section Errors
variable {L : PhaseProductLowerer} {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl)
include hpl

theorem approxStep3With_error_on {m : Middle} (hm : MiddleExact Model.qs pl.code m) (tW tD : ℕ) :
    GateErrorOn (retainedCode pl.code)
      (approxStep3With (configContext cfg) (coreStep3Layout cfg profile) m tW tD)
      (Step3.step3 m (coreStep3Layout cfg profile) (configContext cfg).N)
      (4 * ctBound (regSize (wideOf (configContext cfg))) tW +
        2 * ctBound (regSize (dataCarry (configContext cfg))) tD) := by
  let ctx := configContext cfg
  let s := coreStep3Layout cfg profile
  have hW := hpl.not_wide s
  have hw : GateErrorOn (retainedCode pl.code) (approxCTWith m tW (wideOf ctx))
      (scaledCT m 1 (Step3.wide s)) (ctBound (regSize (wideOf ctx)) tW) := by
    rw [wide_eq_wideOf ctx s]
    have h := hW
    rw [wide_eq_wideOf ctx s] at h
    exact approxCTWith_error_on_of_exact m hm tW (wideOf ctx) (disjoint_of_off h)
  have hd := approxCTWith_error_on_of_exact m hm tD (dataCarry ctx) (disjoint_of_off hpl.not_dataCarry)
  exact ComparatorApprox.step3With_error m hm s ctx.N (coreStep3_fits cfg profile)
    (outside_of_off hW) (outside_of_off hpl.not_dataCarry) (poolCode_update pl hpl.ne_flag) hw hd

include profile in
theorem approxStep4With_error_on {m : Middle} (hm : MiddleExact Model.qs pl.code m) (tA tL : ℕ) :
    GateErrorOn (retainedCode pl.code) (approxStep4With (configContext cfg) m tA tL)
      (streamedComparator m (coreLayout (configContext cfg)) (oddPart (configContext cfg)))
      (4 * ctBound (regSize (coreLayout (configContext cfg)).accum) tA + 2 * 0 +
        2 * ctBound (regSize (coreLayout (configContext cfg)).lowWork) tL) := by
  let ctx := configContext cfg
  have hz := approxCTWith_error_on_of_exact m hm tA (coreLayout ctx).accum
    (disjoint_of_off hpl.not_accum)
  have h1 := approxCTWith_error_on_of_exact m hm tL (coreLayout ctx).lowWork
    (disjoint_of_off hpl.not_lowWork)
  exact ComparatorApprox.streamedComparatorWith_error m hm (coreLayout ctx)
    (coreLayout_admitted cfg profile) (outside_of_off hpl.not_lowWork)
    (outside_of_off hpl.not_accum) (poolCode_update pl hpl.ne_flag) hz
    (GateErrorOn.refl _ _) h1

/-- **The approximate-comparator core against the exact core with the same middle**, on the pool
code. -/
theorem approxCmpCoreWithMid_error_on (hP : L.policy.Admissible)
    (r : PolicyPhases L (configContext cfg) pl) {m : Middle} (hm : MiddleExact Model.qs pl.code m)
    (t1 t2 t5 tW tD tA tL : ℕ) :
    GateErrorOn (retainedCode pl.code)
      (approxCmpCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r m
        t1 t2 t5 tW tD tA tL)
      (hybridCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r m)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5 +
       cmpAllowance (configContext cfg) tW tD tA tL) := by
  let ctx := configContext cfg
  let S := retainedCode pl.code
  have h1 := approxPolicyLoad_error_on hP hm t1 r.load
  have h2 := approxPolicyStep2_error_on hP hm t2 r.subtract
  have h3 := approxStep3With_error_on cfg profile pl hpl hm tW tD
  have h4 := approxStep4With_error_on cfg profile pl hpl hm tA tL
  have h5 := approxPolicyLoad_adj_error_on hP hm t5 r.unload
  have p1 : ∀ ψ ∈ S, evalLowCLM (policyLoad m r.load) ψ ∈ S :=
    fun ψ hψ => policyLoad_mem_on hP hm r.load false ψ hψ
  have p2 : ∀ ψ ∈ S, evalLowCLM (scaledCT m 1 (ctx.data.grow 1).active ;; r.subtract.circuit ;;
      (scaledCT m 1 (ctx.data.grow 1).active).adj) ψ ∈ S := by
    intro ψ hψ
    have hT := ctOn_of_exact_on m hm ctx.hworkspace.step2Workspace.zExt hpl.dataCarry_writeStable
      (C := pl.code) (fun _ h => h) r.subtract.code_outside_z
    exact policyStep2_preserves_on hP m ctx.N ctx.data ctx.work ctx.hworkspace r.subtract
      (fun _ h => h) hT hψ
  have p3 : ∀ ψ ∈ S, evalLowCLM (Step3.step3 m (coreStep3Layout cfg profile) ctx.N) ψ ∈ S :=
    fun ψ hψ => step3_preserves_pools hm (coreStep3Layout cfg profile) ctx.N
      (coreStep3_fits cfg profile)
      (fun q hq => ⟨hpl.not_dataCarry q hq, (hpl.2.2 q hq).2.2.1, hpl.ne_flag q hq⟩) hψ
  have p4 : ∀ ψ ∈ S, evalLowCLM (streamedComparator m (coreLayout ctx) (oddPart ctx)) ψ ∈ S :=
    fun ψ hψ => comparator_preserves_pools hm (coreLayout ctx) (coreLayout_admitted cfg profile)
      hpl.lowWork_writeStable hpl.accum_writeStable hpl.ne_flag hψ
  have h := h1.seq_on (h2.seq_on (h3.seq_on (h4.seq_on h5 p4) p3) p2) p1
  refine h.le (le_of_eq ?_)
  unfold cmpAllowance
  ring

/-- **The approximate-comparator policy core against the exact policy core.** On the pool code the
discrepancy is the existing allowance plus `cmpAllowance`; the only added premise is
`CmpApproxSitesFit`. -/
theorem approxCmpCoreWith_error_exact (hP : L.policy.Admissible)
    (hfit : CoreSitesFit L (configContext cfg) pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl) :
    GateErrorOn (retainedCode pl.code)
      (approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL) (hybridCoreWith L cfg profile pl r)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5 +
       cmpAllowance (configContext cfg) tW tD tA tL) := by
  rw [approxCmpCoreWith_eq_fitMiddle L cfg profile pl hfit hafit hcfit r,
    hybridCoreWith_eq_fitMiddle L cfg profile pl hfit r]
  exact approxCmpCoreWithMid_error_on cfg profile pl hpl hP r
    (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact) t1 t2 t5 tW tD tA tL

/-- **Error of the approximate-comparator policy core** against `cfg.idealGate` on the core input
code: the inherited arithmetic error, the four Step 1/2/5 allowances, and `cmpAllowance`. -/
theorem approxCmpCoreWith_error (hP : L.policy.Admissible)
    (hfit : CoreSitesFit L (configContext cfg) pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {K : ℝ} (hK : ArithConst K) (ψ : Model.State) (hcode : ψ ∈ coreInputCode (configContext cfg)) :
    ‖evalLowCLM (approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL) ψ -
        Model.qs.eval cfg.idealGate ψ‖ ≤
      (stepErr K η + ((ctBound (regSize (configContext cfg).work.active) t1 +
        2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
        ctBound (regSize (configContext cfg).work.active) t5 +
        cmpAllowance (configContext cfg) tW tD tA tL : ℚ) : ℝ)) * ‖ψ‖ := by
  have hS : ψ ∈ retainedCode pl.code :=
    (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hcode).1
  have ha := approxCmpCoreWith_error_exact cfg profile pl hpl hP hfit hafit hcfit r ψ hS
  have he : evalLowCLM (hybridCoreWith L cfg profile pl r) ψ = Model.qs.eval cfg.approxGate ψ :=
    hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hcode
  rw [he] at ha
  have hb := hK η cfg ψ (coreInput_valid cfg hcode)
  change ‖Model.qs.eval cfg.approxGate ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _ at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.qs.eval cfg.approxGate ψ) _).trans ?_
  rw [add_mul]
  linarith

/-- **The approximate-comparator core as a `LowCoreSpec`** (spec only, like
`approxHybridLowSpec`): `lowRounds_dist_of_specs` consumes it unchanged, with per-round error
`stepErr K η + allowance`. -/
noncomputable def approxCmpLowSpec (hP : L.policy.Admissible)
    (hfit : CoreSitesFit L (configContext cfg) pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {K : ℝ} (hK : ArithConst K) : LowCoreSpec where
  gate := approxCmpCoreWith L cfg profile pl r t1 t2 t5 tW tD tA tL
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η + ((ctBound (regSize (configContext cfg).work.active) t1 +
    2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
    ctBound (regSize (configContext cfg).work.active) t5 +
    cmpAllowance (configContext cfg) tW tD tA tL : ℚ) : ℝ)
  error := fun ψ hψ =>
    approxCmpCoreWith_error cfg profile pl hpl hP hfit hafit hcfit r iso hcap hK ψ hψ

include profile in
/-- **Approximate return of the Step 4 helper to `0`, policy products.** For inputs on the pool code
with the Step 4 helper `0`, the policy Step 4 with approximate `accum`/`lowWork` transforms leaves a
helper-`1` component of norm at most its allowance. -/
theorem approxStep4_helper_residue (hP : L.policy.Admissible)
    (hfit : CoreSitesFit L (configContext cfg) pl) {tW tD tA tL : ℕ}
    (hcfit : CmpApproxSitesFit L (configContext cfg) pl tW tD tA tL) :
    ∀ ψ ∈ retainedCode (fun b => pl.code b ∧ b (coreLayout (configContext cfg)).helper = false),
      ‖ComparatorApprox.bitComponent (coreLayout (configContext cfg)).helper true
          (evalLowCLM (approxStep4With (configContext cfg) (policyMiddle L pl) tA tL) ψ)‖ ≤
        ((4 * ctBound (regSize (coreLayout (configContext cfg)).accum) tA + 2 * 0 +
          2 * ctBound (regSize (coreLayout (configContext cfg)).lowWork) tL : ℚ) : ℝ) * ‖ψ‖ := by
  rw [approxStep4With_eq_fitMiddle hfit hcfit]
  let ctx := configContext cfg
  let m := fitMiddle L pl coreFallback
  have hm : MiddleExact Model.qs pl.code m :=
    fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact
  have hz := approxCTWith_error_on_of_exact m hm tA (coreLayout ctx).accum
    (disjoint_of_off hpl.not_accum)
  have h1 := approxCTWith_error_on_of_exact m hm tL (coreLayout ctx).lowWork
    (disjoint_of_off hpl.not_lowWork)
  exact ComparatorApprox.streamedComparatorWith_helper_residue m hm (coreLayout ctx)
    (coreLayout_admitted cfg profile) (outside_of_off hpl.not_lowWork)
    (outside_of_off hpl.not_accum) (poolCode_update pl hpl.ne_flag) hz (GateErrorOn.refl _ _) h1

end Errors

/-! ## Smoke check at the N = 3 fixture

Empty-band `lowerer`, pools `X = [3]`, `Z = [12]`, every cutoff `1`. The new premise is decided by the
kernel; at cutoff `1` the comparator approximation engages on `wide` and on `accum`. -/

namespace ComparatorApproxFixture

open ArithmeticAQFT.ValidCoreChecks PolicyCoreFixture PolicyReachFixture
open PolicyReducedFixture (profile phases)

set_option maxRecDepth 16384

theorem fixture_cmpApproxSitesFit : CmpApproxSitesFit lowerer ctx pools 1 1 1 1 := by decide +kernel

/-- The emitted approximate-comparator policy core at the fixture. -/
noncomputable def emitted : LowGate := approxCmpCoreWith lowerer cfg profile pools phases 1 1 1 1 1 1 1

theorem fixture_error_exact :
    GateErrorOn (retainedCode pools.code) emitted (hybridCoreWith lowerer cfg profile pools phases)
      (ctBound (regSize (configContext cfg).work.active) 1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) 1 +
       ctBound (regSize (configContext cfg).work.active) 1 +
       cmpAllowance (configContext cfg) 1 1 1 1) :=
  approxCmpCoreWith_error_exact cfg profile pools fixture_corePools hP fixture_coreSitesFit
    fixture_approxSitesFit fixture_cmpApproxSitesFit phases

/-- At cutoff 1 the retained-term operands of the `wide` and `accum` transforms are not the exact
transforms' split operands. -/
theorem fixture_cmp_engaged :
    (approxSplits 1 (wideOf ctx)).map (fun p => (p.1.qubits, p.2.qubits)) ≠
        (ctSplits (wideOf ctx)).map (fun p => (p.1.qubits, p.2.qubits)) ∧
      (approxSplits 1 (coreLayout ctx).accum).map (fun p => (p.1.qubits, p.2.qubits)) ≠
        (ctSplits (coreLayout ctx).accum).map (fun p => (p.1.qubits, p.2.qubits)) := by
  decide +kernel

#print axioms fixture_cmpApproxSitesFit
#print axioms fixture_error_exact
#print axioms fixture_cmp_engaged

end ComparatorApproxFixture

#print axioms approxStep3With_callsOnly
#print axioms approxStep4With_callsOnly
#print axioms approxCmpCoreCalls_fit
#print axioms approxCmpCoreWith_eq_fitMiddle
#print axioms approxStep3With_error_on
#print axioms approxStep4With_error_on
#print axioms approxCmpCoreWithMid_error_on
#print axioms approxCmpCoreWith_error_exact
#print axioms approxCmpCoreWith_error
#print axioms approxCmpLowSpec
#print axioms approxStep4_helper_residue

end Hybrid
