import PolicyHybridCore
import PolicyCore
import PolicyReach
import Hybrid.CodeSubstitution

/-!
# Exact equivalence of the policy-taking hybrid core (adapter lemma 7)

`hybridCoreWith_eval`: on the core input code, the policy core `hybridCoreWith L cfg profile pl r`
(every root and middle phase product the submission policy's own lowering on the pools `pl`)
evaluates to `cfg.approxGate`. Route:

* `hybridCoreWithMid`: `hybridCoreWithFor` with the middle as a parameter; it calls its middle only
  on `coreCalls ctx` (`hybridCoreWithMid_callsOnly`), so under `CoreSitesFit` the core equals the
  same circuit with `fitMiddle` (policy product on fitting pairs, an everywhere-exact middle
  elsewhere), which is `MiddleExact` on `pl.code` (`hybridCoreWith_eq_fitMiddle`).
* Readiness from the empty-band witness `P₀` (`reached_root_codes`, `reached_pool_codes`,
  `reached_core_codes_full`); roots by `policyStep1/2/5_eval_on` with `ctOn_of_exact_on`;
  Steps 3/4 by `Step3.step3_upstream_on_code` / `streamedComparator_upstream_on_code` with
  `code := pl.code`, whose stability facts follow from `CorePools`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## The core with its middle as a parameter -/

/-- `hybridCoreWithFor` with an arbitrary middle in place of `policyMiddle L pl`. -/
def hybridCoreWithMid {L : PhaseProductLowerer} (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    {pl : PolicyPools} (r : PolicyPhases L ctx pl) (m : Middle) : LowGate :=
  policyStep1 m ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.load ;;
  policyStep2 m ctx.N ctx.data ctx.work ctx.hworkspace r.subtract ;;
  Step3.step3 m s ctx.N ;;
  streamedComparator m (coreLayout ctx) (oddPart ctx) ;;
  policyStep5 m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.unload

theorem hybridCoreWithFor_eq_mid (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) :
    hybridCoreWithFor L ctx s pl r = hybridCoreWithMid ctx s r (policyMiddle L pl) := rfl

section Calls
variable {L : PhaseProductLowerer} {pl : PolicyPools}

theorem policyStep1_callsOnly (ctx : ArithmeticContext) (r : PolicyPhases L ctx pl) :
    CallsOnly (ctSplits ctx.work.active) fun m =>
      policyStep1 m ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.load :=
  (CallsOnly.const _ (retainedHadamards ctx.work.active.qubits)).seq'
    ((CallsOnly.const _ r.load.circuit).seq' (scaledCT_callsOnly 1 _).adj)

theorem policyStep2_callsOnly (ctx : ArithmeticContext) (r : PolicyPhases L ctx pl) :
    CallsOnly (ctSplits (dataCarry ctx)) fun m =>
      policyStep2 m ctx.N ctx.data ctx.work ctx.hworkspace r.subtract :=
  (scaledCT_callsOnly 1 _).seq' ((CallsOnly.const _ r.subtract.circuit).seq'
    (scaledCT_callsOnly 1 _).adj)

theorem policyStep5_callsOnly (ctx : ArithmeticContext) (r : PolicyPhases L ctx pl) :
    CallsOnly (ctSplits ctx.work.active) fun m =>
      policyStep5 m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.unload :=
  ((CallsOnly.const _ (retainedHadamards ctx.work.active.qubits)).seq'
    ((CallsOnly.const _ r.unload.circuit).seq' (scaledCT_callsOnly 1 _).adj)).adj

/-- The policy core calls its middle only on `coreCalls ctx` (the roots are not middle calls). -/
theorem hybridCoreWithMid_callsOnly (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (r : PolicyPhases L ctx pl) :
    CallsOnly (coreCalls ctx) fun m => hybridCoreWithMid ctx s r m := by
  have h3 := step3_callsOnly s ctx.N
  rw [wide_eq_wideOf ctx s] at h3
  exact (policyStep1_callsOnly ctx r).seq ((policyStep2_callsOnly ctx r).seq
    (h3.seq ((streamedComparator_callsOnly (coreLayout ctx) (oddPart ctx)).seq
      (policyStep5_callsOnly ctx r)))) |>.mono fun q hq => by
    simp only [coreCalls, List.mem_append] at hq ⊢
    tauto

/-- Clause 2 of `coreSites_fit` for the policy core: under `CoreSitesFit` the `.id` fallback of
`policyMiddle` is dead code, and any middle that is the policy product on fitting pairs emits the
same core. -/
theorem hybridCoreWith_fit {ctx : ArithmeticContext} (h : CoreSitesFit L ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (r : PolicyPhases L ctx pl)
    (m : Middle) (hm : ∀ x z θ (hf : PoolFit L pl x z), m x z θ = policyProduct L pl hf θ) :
    hybridCoreWithFor L ctx s pl r = hybridCoreWithMid ctx s r m := by
  rw [hybridCoreWithFor_eq_mid]
  apply hybridCoreWithMid_callsOnly ctx s r
  intro p hp θ
  have hf : PoolFit L pl p.1 p.2 := (coreSites_fit h).1 p hp |>.1
  rw [policyMiddle_of_fit L pl hf, hm]

end Calls

/-- The everywhere-exact middle used off the fitting pairs (never executed under
`CoreSitesFit`). -/
abbrev coreFallback : Middle := (largestSquareResolver "Core/CT").middle

theorem hybridCoreWith_eq_fitMiddle (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hfit : CoreSitesFit L (configContext cfg) pl) (r : PolicyPhases L (configContext cfg) pl) :
    hybridCoreWith L cfg profile pl r =
      hybridCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r
        (fitMiddle L pl coreFallback) :=
  hybridCoreWith_fit hfit _ r _ fun _ _ θ hf => fitMiddle_of_fit L pl _ hf θ

/-! ## Pool facts from `CorePools` -/

section Pools
variable {ctx : ArithmeticContext} {pl : PolicyPools}

theorem CorePools.poolsInReserves (h : CorePools ctx pl) : PoolsInReserves ctx pl := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (h.1 q hq)
  · exact List.mem_append_right _ (h.2.1 q hq)

theorem CorePools.not_work (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ ctx.work.active.qubits :=
  fun q hq => (h.2.2 q hq).2.2.2.2.2.2

theorem CorePools.not_dataCarry (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ (ctx.data.grow 1).active.qubits := by
  intro q hq hd
  rw [dataCarry_qubits] at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact (h.2.2 q hq).2.2.2.2.2.1 hd
  · exact (h.2.2 q hq).1 (List.mem_singleton.mp hd)

theorem CorePools.ne_flag (h : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ≠ ctx.flag :=
  fun q hq => (h.2.2 q hq).2.2.2.1

theorem CorePools.work_writeStable (h : CorePools ctx pl) :
    WriteStable ctx.work.active pl.code :=
  poolCode_writeStable pl h.not_work

theorem CorePools.dataCarry_writeStable (h : CorePools ctx pl) :
    WriteStable (ctx.data.grow 1).active pl.code :=
  poolCode_writeStable pl h.not_dataCarry

theorem CorePools.wide_writeStable (h : CorePools ctx pl)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    WriteStable (Step3.wide s) pl.code :=
  poolCode_wide_writeStable pl s fun q hq => ⟨h.not_dataCarry q hq, (h.2.2 q hq).2.2.1⟩

theorem CorePools.lowWork_writeStable (h : CorePools ctx pl) :
    WriteStable (coreLayout ctx).lowWork pl.code :=
  poolCode_lowWork_writeStable pl _ fun q hq => by
    rw [coreLayout_work]
    exact h.not_work q hq

theorem CorePools.accum_writeStable (h : CorePools ctx pl) :
    WriteStable (coreLayout ctx).accum pl.code :=
  poolCode_accum_writeStable pl _ fun q hq =>
    ⟨(h.2.2 q hq).2.2.2.2.2.1, (h.2.2 q hq).2.1⟩

end Pools

/-! ## Readiness of Step 4 with zero pools -/

private theorem retainedCode_image (p : Model.ModelBasis → Prop) :
    retainedCode p = Submodule.span ℂ (Model.qs.ket '' {b | p b}) := by
  unfold retainedCode
  congr 1
  ext v
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,rfl⟩

/-- `clean_step4_code` (`HybridCore.lean`, private) with the pool code: from the concrete clean
invariant, both the Step 4 entry condition and zero pools hold on one basis span. -/
theorem clean_step4_pool_code (ctx : ArithmeticContext) (pl : PolicyPools)
    (hres : PoolsInReserves ctx pl) (x : ExtReg) (hx : x.OwnedDisjoint ctx.scratch)
    {ψ : Model.State} (h : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hx ψ) :
    ψ ∈ retainedCode (fun b => pl.code b ∧ Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b) := by
  let S := retainedCode (fun b => pl.code b ∧ Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b)
  refine ThreeRegsCleanState.rec' (qs := Model.qs) (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) h
  intro b hs hd hw
  apply Submodule.subset_span
  refine ⟨b, ⟨?_, ?_⟩, rfl⟩
  · intro q hq
    rcases List.mem_append.mp (hres.wide hq) with hq | hq
    · exact (read_zero_iff _ b).mp hd q hq
    · exact (read_zero_iff _ b).mp hw q hq
  · have hmain := (read_zero_iff _ b).mp hs
    have hscratch : ∀ q ∈ ctx.scratch.ownedQubits, b q = false := by
      intro q hq
      exact hmain q (List.mem_append_right _ hq)
    refine ⟨(read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_,
      (read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_⟩
    · intro q hq
      exact (read_zero_iff _ b).mp hd q (List.mem_of_mem_take hq)
    · intro q hq
      exact (read_zero_iff _ b).mp hw q (List.mem_of_mem_take hq)
    · intro q hq
      exact hscratch q (List.mem_append_left _ hq)
    · intro q hq
      exact hscratch q (List.mem_append_right _ (List.mem_of_mem_take hq))

/-! ## The equivalence theorem -/

set_option maxRecDepth 8192 in
/-- **Exact equivalence of the policy core (adapter lemma 7).** With the pools placed by
`CorePools`, every policy site fitting them (`CoreSitesFit`), and the empty-band readiness witness
(`P₀Capacity`), the policy core is `cfg.approxGate` on the core input code. -/
theorem hybridCoreWith_eval (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  let ctx := configContext cfg
  let m := fitMiddle L pl coreFallback
  have hm : MiddleExact Model.qs pl.code m :=
    fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact
  rw [hybridCoreWith_eq_fitMiddle L cfg profile pl hfit r]
  have hw := gateWorkspaceOK_P₀ cfg hcap
  have hres : PoolsInReserves ctx pl := hpl.poolsInReserves
  obtain ⟨hc1, hc2, hc5⟩ := reached_root_codes cfg iso hw pl hres hψ
  obtain ⟨_, _, hp2, _, _⟩ := reached_pool_codes cfg iso hw pl hres hψ
  obtain ⟨_, _, _, hs3, _⟩ := reached_core_codes_full cfg iso hw hψ
  have hc4 := clean_step4_pool_code ctx pl hres _ _ hs3
  have hWork : WriteStable ctx.work.active pl.code := hpl.work_writeStable
  have hCarry : WriteStable (ctx.data.grow 1).active pl.code := hpl.dataCarry_writeStable
  have hflag : ∀ (b : Model.ModelBasis) (v : Bool), pl.code b →
      pl.code (Function.update b ctx.flag v) := poolCode_update pl hpl.ne_flag
  -- Step 1
  have hH1 : OutsideStable ctx.work.active.qubits (step1PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and r.load.code_outside_z
      (workspace_outside ctx.hworkspace.step1Workspace)
  have h1 := policyStep1_eval_on hP m ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.load
    (fun _ h => h) hH1
    (ctOn_of_exact_on m hm ctx.hworkspace.step1Workspace.zExt hWork (fun _ h => h.1) hH1) ψ hc1
  -- Step 2
  have hH2 : OutsideStable (ctx.data.grow 1).active.qubits (step2PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and r.subtract.code_outside_z
      (workspace_outside ctx.hworkspace.step2Workspace)
  have h2 := policyStep2_eval_on hP m ctx.N ctx.data ctx.work ctx.hworkspace r.subtract
    (fun _ h => h)
    (ctOn_of_exact_on m hm ctx.hworkspace.step2Workspace.zExt hCarry (fun _ h => h.1) hH2) _ hc2
  -- Step 3
  rw [retainedCode_image] at hp2
  have h3 := Step3.step3_upstream_on_code m pl.code hm (coreStep3Layout cfg profile) ctx.N
    (coreStep3_fits cfg profile) (hpl.wide_writeStable _) hflag (scratch := ctx.scratch) hp2
  -- Step 4
  rw [retainedCode_image] at hc4
  have h4 := streamedComparator_upstream_on_code m pl.code hm
    (coreLayout ctx) (coreLayout_admitted cfg profile)
    (coreLayout_fullData ctx) (coreLayout_work ctx) ctx.hstep4
    hpl.lowWork_writeStable hpl.accum_writeStable hflag
    (pred := fun b => pl.code b ∧ Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b)
    (fun _ h => h) hc4
  change LowerGateClass.evalL (qs := Model.qs)
    (streamedComparator m (coreLayout ctx) (oddPart ctx))
    (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) =
    Model.qs.eval (coreU4 ctx)
      (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) at h4
  -- Step 5
  have hH5 : OutsideStable ctx.work.active.qubits (step5PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and r.unload.code_outside_z
      (workspace_outside ctx.hworkspace.step5Workspace)
  have h5 := policyStep5_eval_on hP m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace
    r.unload (fun _ h => h) hH5
    (ctOn_of_exact_on m hm ctx.hworkspace.step5Workspace.zExt hWork (fun _ h => h.1) hH5) _ hc5
  change LowerGateClass.evalL (qs := Model.qs) _ _ = Model.qs.eval (coreU1 ctx ;; coreU2 ctx ;;
    coreU3 ctx ;; coreU4 ctx ;; Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) ψ
  simp only [evalLowCLM_apply, evalHighCLM_apply, QSemantics.eval] at h1 h2 h3 h4 h5
  simp only [hybridCoreWithMid, LowerGateClass.evalL_seq, QSemantics.eval, GateSemanticsCore.eval_seq]
  rw [h1, h2, h3, h4, h5]

set_option maxRecDepth 8192 in
/-- **Clean-out.** Under the hypotheses of `hybridCoreWith_eval`, both pools are zero again after
the policy core. -/
theorem hybridCoreWith_pools_clean (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ ∈
      retainedCode pl.code := by
  let ctx := configContext cfg
  let m := fitMiddle L pl coreFallback
  have hm : MiddleExact Model.qs pl.code m :=
    fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact
  have hw := gateWorkspaceOK_P₀ cfg hcap
  have hres : PoolsInReserves ctx pl := hpl.poolsInReserves
  obtain ⟨_, _, hc5⟩ := reached_root_codes cfg iso hw pl hres hψ
  obtain ⟨_, _, _, _, hp4⟩ := reached_pool_codes cfg iso hw pl hres hψ
  have hH5 : OutsideStable ctx.work.active.qubits (step5PolicyCode pl ctx.hworkspace) :=
    PolicyRoot.outsideStable_and r.unload.code_outside_z
      (workspace_outside ctx.hworkspace.step5Workspace)
  have h5 := policyStep5_eval_on hP m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace
    r.unload (fun _ h => h) hH5
    (ctOn_of_exact_on m hm ctx.hworkspace.step5Workspace.zExt hpl.work_writeStable
      (fun _ h => h.1) hH5) _ hc5
  have hpres := policyStep5_preserves_on hP m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace r.unload (C := pl.code) (fun _ h => h) r.unload.code_outside_z
    (ctOn_of_exact_on m hm ctx.hworkspace.step5Workspace.zExt hpl.work_writeStable
      (fun _ h => h) r.unload.code_outside_z) hp4
  change evalLowCLM _ _ ∈ retainedCode pl.code at hpres
  rw [h5] at hpres
  rw [hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hψ]
  change Model.qs.eval (coreU1 ctx ;; coreU2 ctx ;; coreU3 ctx ;; coreU4 ctx ;;
    Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) ψ ∈ _
  simp only [evalHighCLM_apply, QSemantics.eval] at hpres
  simp only [QSemantics.eval, GateSemanticsCore.eval_seq]
  exact hpres

#print axioms hybridCoreWithMid_callsOnly
#print axioms hybridCoreWith_fit
#print axioms hybridCoreWith_eq_fitMiddle
#print axioms clean_step4_pool_code
#print axioms hybridCoreWith_eval
#print axioms hybridCoreWith_pools_clean

/-! ## Smoke check: the N = 3 fixture with the empty-band policy

Pools `X = [3]`, `Z = [12]` (`PolicyCoreFixture.pools`). The three policy roots are built here
from the fixture's `CoreSitesFit` (a fixture instance only, not the general `PolicyPhases`
constructor). -/

namespace PolicyEvalFixture

open ArithmeticAQFT.ValidCoreChecks PolicyCoreFixture PolicyReachFixture

set_option maxRecDepth 16384

theorem profile : FactoringProfile (configContext cfg) := by
  change 2 ≤ 2 ∧ 3 < 2^2
  decide

theorem rootFit (p : Reg × Reg) (hp : p ∈ rootSites (configContext cfg)) : PoolFit lowerer pools p.1 p.2 :=
  fixture_coreSitesFit p (List.mem_append_left _ hp)

noncomputable def roots : PolicyPhases lowerer (configContext cfg) pools where
  load :=
    let hf := rootFit _ (by decide +kernel :
      ((configContext cfg).data.active, (configContext cfg).work.active) ∈ rootSites (configContext cfg))
    ⟨hf.workspace, rfl, rfl, (PolicyRoot.gateWorkspaceOK_controlled_iff _ _ _ _).mpr
      (hf.cworkspaceOK (by decide +kernel) (by decide +kernel))⟩
  subtract :=
    let hf := rootFit _ (by decide +kernel :
      ((configContext cfg).work.active, dataCarry (configContext cfg)) ∈ rootSites (configContext cfg))
    ⟨hf.workspace, rfl, rfl, (PolicyRoot.gateWorkspaceOK_uncontrolled_iff _ _ _).mpr hf.workspaceOK⟩
  unload :=
    let hf := rootFit _ (by decide +kernel :
      (dataCarry (configContext cfg), (configContext cfg).work.active) ∈ rootSites (configContext cfg))
    ⟨hf.workspace, rfl, rfl, (PolicyRoot.gateWorkspaceOK_controlled_iff _ _ _ _).mpr
      (hf.cworkspaceOK (by decide +kernel) (by decide +kernel))⟩

theorem fixture_eval {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith lowerer cfg profile pools roots) ψ =
      Model.qs.eval cfg.approxGate ψ :=
  hybridCoreWith_eval lowerer hP cfg profile pools fixture_corePools fixture_coreSitesFit roots iso
    fixture_capacity hψ

#print axioms roots
#print axioms fixture_eval

end PolicyEvalFixture

end Hybrid
