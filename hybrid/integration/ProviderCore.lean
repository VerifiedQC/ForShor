import LowCore
import Hybrid.SiteProvider

/-!
# The hybrid core's theorems, proved once over a site provider

`SiteProvider` (`Hybrid/SiteProvider.lean`) holds the slots of the core: the `work` family QFTs
`qft1`/`qft5`, the `data` family QFT `qft2`, the `comparator` family transform `cmp`, the direct
product slots `site3` (P3) and `site4` (P4a/b/c), and the roots `load`/`subtract`/`unload`. Here the
obligations a provider discharges are stated **per call of the core**, and every core theorem is
proved once from them.

## Obligations (all per call, at the core's own registers)

* `Exact S ctx pl`: the `ScaledLaw` of every transform call and the `SiteLaw` of every product
  call on the pool code `pl.code`, and the `RootLaw` of the three roots. The `comparator` family is
  required to be exact at all five of its calls; no theorem here lets an approximate `cmp` in.
* `Foot S ctx W`: the `ownedFoot` of every call inside its operands, the workspace wires `W` and
  (roots R1/R5) the control.
* `Walks S ctx m t`: a `WalkFact (scratchFor m)` from `hybridBase ctx` for every call, with the
  provider's terms `t : CoreTerms`.
* Approximate `work`/`data` transforms: `QFTErrorOn pl.code (q r) r ε`, the homogeneous error
  against ForShor's `QFT (ofReg r)` on the pool code. Approximate `comparator` members
  (`wide`, `dataCarry`, `accum`, `lowWork` at `a = 1`): the `GateErrorOn` bound of the
  stage they sit in (`stage3`, `stage4`) against the exact stage. The scaled `lowWork` member at
  `a = -M` (`cmpScaled`) is never replaced (`withCmp` keeps it): it stays exact.

No obligation mentions a policy: `P` only appears in the instances
(`integration/ProviderInstances.lean`). The core-level fits (`CorePools`, the readiness witness
`P₀Capacity`, `FullControlIsolated`) are the same as those of `hybridCoreWith_eval`.

## Theorems

* `core_eval` (vs `cfg.approxGate`), `coreFor_preserves_pools`, `core_pools_clean`;
* `coreFor_error_stacked` (stacked vs exact, per-family sum `ε1 + 2 ε2 + ε3 + ε4 + ε5`, the
  comparator stages `ε3`, `ε4` in the `GateErrorOn` form), `coreFor_error_exact`
  (`work`/`data` only), `core_error`, `core_error_stacked` (vs `cfg.idealGate`, `+ stepErr K η`),
  `core_error_of_exact`;
* `coreFor_walk` / `core_peak` (**equality**: `|hybridBase| + t.total`), `core_after`,
  `core_wellFormed`;
* `coreFor_ownedFoot`, `core_reach`, `core_support`, `core_excludes_scratch`;
* `core_walk_frame` / `core_peak_frame` (from every `HybridSpace`);
* `lowCore`, `lowCoreExact`, `lowCoreWithQFT`: the provider core as a `LowCore`.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Local helpers -/

private theorem retainedCode_image' (p : Model.ModelBasis → Prop) :
    retainedCode p = Submodule.span ℂ (Model.qs.ket '' {b | p b}) := by
  unfold retainedCode
  congr 1
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

private theorem preserves_of_ket' {F : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) ∈ retainedCode Q) : Preserves F Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

/-- The pool code is stable under every write off the pools. -/
theorem PolicyPools.code_outside (pl : PolicyPools) {r : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits) : OutsideStable r.qubits pl.code := by
  intro b u hb hu q hq
  rw [hu q (h q hq)]
  exact hb q hq

theorem mem_wideOf {ctx : ArithmeticContext} {q : ℕ} (h : q ∈ (wideOf ctx).qubits) :
    q ∈ (dataCarry ctx).qubits ∨ q = step3Helper ctx := by
  unfold wideOf mkReg at h
  split at h
  · simpa using h
  · simp [Reg.empty] at h

theorem CorePools.wideOf_writeStable {ctx : ArithmeticContext} {pl : PolicyPools}
    (h : CorePools ctx pl) : WriteStable (wideOf ctx) pl.code := by
  apply poolCode_writeStable pl
  intro q hq hw
  rcases mem_wideOf hw with hw | hw
  · exact h.not_dataCarry q hq hw
  · exact (h.2.2 q hq).2.2.1 hw

namespace SiteProvider

section Owned
variable {ctx : ArithmeticContext}

theorem mem_coreOwned_dataOwned {q : ℕ} (h : q ∈ ctx.data.ownedQubits) : q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

theorem mem_coreOwned_workOwned {q : ℕ} (h : q ∈ ctx.work.ownedQubits) : q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))

theorem mem_coreOwned_data {q : ℕ} (h : q ∈ ctx.data.active.qubits) : q ∈ coreOwned ctx :=
  mem_coreOwned_dataOwned (List.mem_append_left _ h)

theorem mem_coreOwned_work {q : ℕ} (h : q ∈ ctx.work.active.qubits) : q ∈ coreOwned ctx :=
  mem_coreOwned_workOwned (List.mem_append_left _ h)

theorem mem_coreOwned_dataCarry {q : ℕ} (h : q ∈ (dataCarry ctx).qubits) : q ∈ coreOwned ctx := by
  have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at hh
  exact mem_coreOwned_dataOwned hh

theorem ctrl_mem_coreOwned : ctx.ctrl ∈ coreOwned ctx := List.mem_cons_self ..

theorem flag_mem_coreOwned' : ctx.flag ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem dataTop_mem_coreOwned : dataTop ctx ∈ coreOwned ctx :=
  mem_coreOwned_dataOwned (List.mem_append_right _ (dataTop_mem ctx))

theorem step4Helper_mem_coreOwned : step4Helper ctx ∈ coreOwned ctx :=
  mem_coreOwned_workOwned (List.mem_append_right _ (step4Helper_mem ctx))

end Owned

end SiteProvider

/-! ## Error of a QFT slot -/

/-- The QFT slot's gate `T` is within `ε` of ForShor's `QFT` of `r` on the code (homogeneous). -/
def QFTErrorOn (code : Model.ModelBasis → Prop) (T : LowGate) (r : Reg) (ε : ℚ) : Prop :=
  ∀ ψ ∈ retainedCode code,
    ‖evalLowCLM T ψ - evalHighCLM (Gate.QFT (ExtReg.ofReg r)) ψ‖ ≤ (ε : ℝ) * ‖ψ‖

/-- An exact slot has error `0`. -/
theorem QFTErrorOn.of_law {code : Model.ModelBasis → Prop} {T : LowGate} {r : Reg}
    (h : ScaledLaw Model.qs code T 1 r) : QFTErrorOn code T r 0 := by
  intro ψ hψ
  rw [law_forward_on (ExtReg.ofReg r) h (fun _ h => h) ψ hψ]
  simp

/-- Against an exact slot, the error of `q` is its error against ForShor's QFT. -/
theorem QFTErrorOn.gateErrorOn {code : Model.ModelBasis → Prop} {q T : LowGate} {r : Reg} {ε : ℚ}
    (hq : QFTErrorOn code q r ε) (hT : ScaledLaw Model.qs code T 1 r) :
    GateErrorOn (retainedCode code) q T ε := by
  intro ψ hψ
  rw [law_forward_on (ExtReg.ofReg r) hT (fun _ h => h) ψ hψ]
  exact hq ψ hψ

namespace SiteProvider

/-! ## Obligations -/

/-- **Exactness of a provider on the pool code**, at every call of the core. Approximate slots enter
only through the stacking theorems, as replacements of an `Exact` provider's slots; the scaled
`a = -M` comparator member (`cmpLowM`) is never replaced. -/
structure Exact (S : SiteProvider) (ctx : ArithmeticContext) (pl : PolicyPools) : Prop where
  qft1 : ScaledLaw Model.qs pl.code (S.qft1 ctx.work.active) 1 ctx.work.active
  qft2 : ScaledLaw Model.qs pl.code (S.qft2 (dataCarry ctx)) 1 (dataCarry ctx)
  qft5 : ScaledLaw Model.qs pl.code (S.qft5 ctx.work.active) 1 ctx.work.active
  cmpWide : ScaledLaw Model.qs pl.code (S.cmpWide (wideOf ctx)) 1 (wideOf ctx)
  cmpCarry : ScaledLaw Model.qs pl.code (S.cmpCarry (dataCarry ctx)) 1 (dataCarry ctx)
  cmpAccum : ScaledLaw Model.qs pl.code (S.cmpAccum (coreLayout ctx).accum) 1 (coreLayout ctx).accum
  cmpLow : ScaledLaw Model.qs pl.code (S.cmpLow (coreLayout ctx).lowWork) 1 (coreLayout ctx).lowWork
  cmpLowM : ScaledLaw Model.qs pl.code (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
    (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork
  site3 : SiteLaw Model.qs pl.code S.site3 (qubitReg ctx.flag) (dataCarry ctx)
  site4Low : SiteLaw Model.qs pl.code S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum
  site4High : regSize (coreLayout ctx).highWork ≠ 0 →
    SiteLaw Model.qs pl.code S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum
  load : RootLaw pl.code S.load (some ctx.ctrl) (step1Coefficient ctx.c ctx.N)
    ctx.data.active ctx.work.active
  subtract : RootLaw pl.code S.subtract none (step2Coefficient ctx.N ctx.data ctx.work)
    ctx.work.active (dataCarry ctx)
  unload : RootLaw pl.code S.unload (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N)
    (dataCarry ctx) ctx.work.active

/-- **Footprint** of a provider: every call's `ownedFoot` (hence its walk reach) inside its
operands, the fixed workspace wires `W` and (roots R1/R5) the control. -/
structure Foot (S : SiteProvider) (ctx : ArithmeticContext) (W : Finset ℕ) : Prop where
  qft1 : (S.qft1 ctx.work.active).ownedFoot ⊆ ctx.work.active.qubits.toFinset ∪ W
  qft2 : (S.qft2 (dataCarry ctx)).ownedFoot ⊆ (dataCarry ctx).qubits.toFinset ∪ W
  qft5 : (S.qft5 ctx.work.active).ownedFoot ⊆ ctx.work.active.qubits.toFinset ∪ W
  cmpWide : (S.cmpWide (wideOf ctx)).ownedFoot ⊆ (wideOf ctx).qubits.toFinset ∪ W
  cmpCarry : (S.cmpCarry (dataCarry ctx)).ownedFoot ⊆ (dataCarry ctx).qubits.toFinset ∪ W
  cmpAccum : (S.cmpAccum (coreLayout ctx).accum).ownedFoot ⊆
    (coreLayout ctx).accum.qubits.toFinset ∪ W
  cmpLow : (S.cmpLow (coreLayout ctx).lowWork).ownedFoot ⊆
    (coreLayout ctx).lowWork.qubits.toFinset ∪ W
  cmpLowM : (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork).ownedFoot ⊆
    (coreLayout ctx).lowWork.qubits.toFinset ∪ W
  site3 : ∀ θ, (S.site3 (qubitReg ctx.flag) (dataCarry ctx) θ).ownedFoot ⊆
    (qubitReg ctx.flag).qubits.toFinset ∪ (dataCarry ctx).qubits.toFinset ∪ W
  site4Low : ∀ θ, (S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum θ).ownedFoot ⊆
    (coreLayout ctx).lowWork.qubits.toFinset ∪ (coreLayout ctx).accum.qubits.toFinset ∪ W
  site4High : regSize (coreLayout ctx).highWork ≠ 0 → ∀ θ,
    (S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum θ).ownedFoot ⊆
      (coreLayout ctx).highWork.qubits.toFinset ∪ (coreLayout ctx).accum.qubits.toFinset ∪ W
  load : S.load.ownedFoot ⊆
    ctx.data.active.qubits.toFinset ∪ ctx.work.active.qubits.toFinset ∪ W ∪ {ctx.ctrl}
  subtract : S.subtract.ownedFoot ⊆
    ctx.work.active.qubits.toFinset ∪ (dataCarry ctx).qubits.toFinset ∪ W
  unload : S.unload.ownedFoot ⊆
    (dataCarry ctx).qubits.toFinset ∪ ctx.work.active.qubits.toFinset ∪ W ∪ {ctx.ctrl}

end SiteProvider

/-- The peak terms of a provider, one per call of the core. -/
structure CoreTerms where
  load : ℕ
  qft1 : ℕ
  qft2 : ℕ
  subtract : ℕ
  cmpWide : ℕ
  cmpCarry : ℕ
  site3 : ℕ
  cmpAccum : ℕ
  site4Low : ℕ
  cmpLowM : ℕ
  cmpLow : ℕ
  site4High : ℕ
  unload : ℕ
  qft5 : ℕ

/-- The core's term: the maximum of the steps' terms, Step 4's `highWork` product counted iff
`highWork` is nonempty. -/
def CoreTerms.total (t : CoreTerms) (high : Reg) : ℕ :=
  max (max t.load t.qft1) (max (max t.qft2 t.subtract) (max (max t.cmpWide (max t.cmpCarry t.site3))
    (max (bodyTerm high t.cmpAccum t.site4Low t.cmpLowM t.cmpLow t.site4High)
      (max t.unload t.qft5))))

namespace SiteProvider

/-- **Walk facts** of a provider from the core's live base `hybridBase ctx`, scratch charged by
the negation method `m`, with the terms `t`. -/
structure Walks (S : SiteProvider) (ctx : ArithmeticContext) (m : NegationMethod) (t : CoreTerms) :
    Prop where
  qft1 : WalkFact (scratchFor m) (hybridBase ctx) (S.qft1 ctx.work.active) t.qft1
  qft2 : WalkFact (scratchFor m) (hybridBase ctx) (S.qft2 (dataCarry ctx)) t.qft2
  qft5 : WalkFact (scratchFor m) (hybridBase ctx) (S.qft5 ctx.work.active) t.qft5
  cmpWide : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpWide (wideOf ctx)) t.cmpWide
  cmpCarry : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpCarry (dataCarry ctx)) t.cmpCarry
  cmpAccum : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpAccum (coreLayout ctx).accum) t.cmpAccum
  cmpLowM : WalkFact (scratchFor m) (hybridBase ctx)
    (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) t.cmpLowM
  cmpLow : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpLow (coreLayout ctx).lowWork) t.cmpLow
  site3 : ∀ θ, WalkFact (scratchFor m) (hybridBase ctx)
    (S.site3 (qubitReg ctx.flag) (dataCarry ctx) θ) t.site3
  site4Low : ∀ θ, WalkFact (scratchFor m) (hybridBase ctx)
    (S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum θ) t.site4Low
  site4High : regSize (coreLayout ctx).highWork ≠ 0 → ∀ θ, WalkFact (scratchFor m) (hybridBase ctx)
    (S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum θ) t.site4High
  load : WalkFact (scratchFor m) (hybridBase ctx) S.load t.load
  subtract : WalkFact (scratchFor m) (hybridBase ctx) S.subtract t.subtract
  unload : WalkFact (scratchFor m) (hybridBase ctx) S.unload t.unload

/-! ## Exactness: the core is `cfg.approxGate` -/

section Eval
variable {S : SiteProvider}

set_option maxRecDepth 8192 in
/-- **Exact equivalence over a provider (adapter lemma 7, generalised).** With the pools placed by
`CorePools`, an exact provider, and the empty-band readiness witness, the provider core is
`cfg.approxGate` on the core input code. -/
theorem core_eval {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) (hS : S.Exact (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (S.core cfg profile) ψ =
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
  -- Step 3
  rw [retainedCode_image'] at hp2
  have hTw : ScaledLaw Model.qs pl.code (S.cmpWide (Step3.wide s)) 1 (Step3.wide s) := by
    rw [wide_eq_wideOf ctx s]; exact hS.cmpWide
  have h3 := Step3.step3G_upstream_on_code S.site3 pl.code s hTw hS.cmpCarry hS.site3 ctx.N
    (coreStep3_fits cfg profile) (hpl.wide_writeStable _) hflag (scratch := ctx.scratch) hp2
  -- Step 4
  rw [retainedCode_image'] at hc4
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
  simp only [SiteProvider.core, SiteProvider.coreFor, LowerGateClass.evalL_seq, QSemantics.eval,
    GateSemanticsCore.eval_seq]
  rw [h1, h2, h3, h4, h5]

end Eval

/-! ## Clean-out: every stage preserves the pool code -/

section Pools
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

theorem step3_preserves (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx)) :
    Preserves (evalLowCLM (S.stage3 ctx s)) pl.code := by
  have hTw : ScaledLaw Model.qs pl.code (S.cmpWide (Step3.wide s)) 1 (Step3.wide s) := by
    rw [wide_eq_wideOf ctx s]; exact hS.cmpWide
  apply preserves_of_ket'
  intro b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [Step3.step3G_basis S.site3 pl.code s hTw hS.cmpCarry hS.site3 ctx.N hN
    (hpl.wide_writeStable s) (poolCode_update pl hpl.ne_flag) b hb]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [Step3.step3Basis_frame _ _ _ _ (hpl.not_dataCarry q hq) (hpl.ne_flag q hq)]
  exact hb q hq

theorem step4_preserves (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) :
    Preserves (evalLowCLM (S.stage4 ctx)) pl.code := by
  apply preserves_of_ket'
  intro b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [streamedComparatorG_basis
    (⟨hS.cmpAccum, hS.cmpLowM, hS.cmpLow, hS.site4Low, hS.site4High⟩ :
      StreamLaws S.site4 pl.code (coreLayout ctx) (oddPart ctx) _ _ _)
    ad hpl.lowWork_writeStable hpl.accum_writeStable (poolCode_update pl hpl.ne_flag) b hb]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [streamedComparatorBasis_frame _ _ _ (hpl.ne_flag q hq)]
  exact hb q hq

theorem ctOn_work (hS : S.Exact ctx pl) (hpl : CorePools ctx pl) :
    CTOn (S.qft1 ctx.work.active) (ExtReg.ofReg ctx.work.active) pl.code ∧
      CTOn (S.qft5 ctx.work.active) (ExtReg.ofReg ctx.work.active) pl.code ∧
      CTOn (S.qft2 (dataCarry ctx)) (ExtReg.ofReg (dataCarry ctx)) pl.code :=
  ⟨ctOn_of_law (ExtReg.ofReg ctx.work.active) hS.qft1 (fun _ h => h) (pl.code_outside hpl.not_work),
    ctOn_of_law (ExtReg.ofReg ctx.work.active) hS.qft5 (fun _ h => h) (pl.code_outside hpl.not_work),
    ctOn_of_law (ExtReg.ofReg (dataCarry ctx)) hS.qft2 (fun _ h => h)
      (pl.code_outside hpl.not_dataCarry)⟩

/-- **Clean-out over a provider.** An exact provider's core maps the pool code into itself. -/
theorem coreFor_preserves_pools (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx))
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) :
    Preserves (evalLowCLM (S.coreFor ctx s)) pl.code := by
  obtain ⟨c1, c5, c2⟩ := ctOn_work hS hpl
  have hW : OutsideStable ctx.work.active.qubits pl.code := pl.code_outside hpl.not_work
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode pl.code
  have a1 := load₂_preserves_on hS.load (fun _ h => h) hW c1 false hψ
  have a2 := subtract₂_preserves_on hS.subtract (fun _ h => h) c2 a1
  have a3 := step3_preserves hS hpl s hN a2
  have a4 := step4_preserves hS hpl ad a3
  exact load₂_preserves_on hS.unload (fun _ h => h) hW c5 true a4

theorem core_pools_clean {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (hS : S.Exact (configContext cfg) pl)
    (hpl : CorePools (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM (S.core cfg profile) ψ ∈ retainedCode pl.code :=
  coreFor_preserves_pools hS hpl _ (coreStep3_fits cfg profile) (coreLayout_admitted cfg profile)
    (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hψ).1

end Pools

/-! ## Errors: stacked `work`/`data` transforms -/

section Error
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

set_option maxRecDepth 8192 in
/-- **Stacking against the exact provider.** Replace, in an exact provider, the `work`
(`q1`, `q5`) and `data` (`q2`) transforms by slots within `ε1`, `ε2`, `ε5` of ForShor's QFT on the pool
code, and the four approximable `comparator` members (`fw`, `fd`, `fz`, `f1`) by slots whose Step 3
and Step 4 stages are within `ε3`, `ε4` of the exact stages on the pool code (the form of
`step3With_error` / `streamedComparatorWith_error`). The scaled `a = -M` member stays exact.
On the pool code the core moves by at most `ε1 + 2 ε2 + ε3 + ε4 + ε5`. -/
theorem coreFor_error_stacked (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx))
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) {q1 q2 q5 fw fd fz f1 : QFTSlot}
    {ε1 ε2 ε3 ε4 ε5 : ℚ} (h1 : QFTErrorOn pl.code (q1 ctx.work.active) ctx.work.active ε1)
    (h2 : QFTErrorOn pl.code (q2 (dataCarry ctx)) (dataCarry ctx) ε2)
    (h3 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage3 ctx s) (S.stage3 ctx s) ε3)
    (h4 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 ctx) (S.stage4 ctx) ε4)
    (h5 : QFTErrorOn pl.code (q5 ctx.work.active) ctx.work.active ε5) :
    GateErrorOn (retainedCode pl.code) (((S.withQFT q1 q2 q5).withCmp fw fd fz f1).coreFor ctx s)
      (S.coreFor ctx s) (ε1 + 2 * ε2 + ε3 + ε4 + ε5) := by
  let C := retainedCode pl.code
  obtain ⟨c1, c5, c2⟩ := ctOn_work hS hpl
  have hW : OutsideStable ctx.work.active.qubits pl.code := pl.code_outside hpl.not_work
  have hH : ∀ ψ ∈ C, evalLowCLM (retainedHadamards ctx.work.active.qubits) ψ ∈ C :=
    fun ψ hψ => hadamards_preserves _ false hW hψ
  -- Step 1
  have e1 := (h1.gateErrorOn hS.qft1).adjoint_on fun ψ hψ => c1.adj_preserves hψ
  have r1 : ∀ ψ ∈ C, evalLowCLM S.load ψ ∈ C := fun ψ hψ => hS.load.preserves (fun _ h => h) hψ
  have g1 := (GateErrorOn.refl C (retainedHadamards ctx.work.active.qubits)).seq_on
    ((GateErrorOn.refl C S.load).seq_on e1 r1) hH
  -- Step 2
  have e2 := h2.gateErrorOn hS.qft2
  have e2a := e2.adjoint_on fun ψ hψ => c2.adj_preserves hψ
  have r2 : ∀ ψ ∈ C, evalLowCLM S.subtract ψ ∈ C :=
    fun ψ hψ => hS.subtract.preserves (fun _ h => h) hψ
  have g2 := e2.seq_on ((GateErrorOn.refl C S.subtract).seq_on e2a r2) fun ψ hψ => c2.preserves hψ
  -- Step 5
  have e5 := (h5.gateErrorOn hS.qft5).adjoint_on fun ψ hψ => c5.adj_preserves hψ
  have r5 : ∀ ψ ∈ C, evalLowCLM S.unload ψ ∈ C := fun ψ hψ => hS.unload.preserves (fun _ h => h) hψ
  have g5' := (GateErrorOn.refl C (retainedHadamards ctx.work.active.qubits)).seq_on
    ((GateErrorOn.refl C S.unload).seq_on e5 r5) hH
  have g5 := g5'.adjoint_on fun ψ hψ => load₂_preserves_on hS.unload (fun _ h => h) hW c5 true hψ
  -- assembly
  have p1 : ∀ ψ ∈ C, evalLowCLM (load₂ S.qft1 S.load ctx.work.active) ψ ∈ C :=
    fun ψ hψ => load₂_preserves_on hS.load (fun _ h => h) hW c1 false hψ
  have p2 : ∀ ψ ∈ C, evalLowCLM (subtract₂ S.qft2 S.subtract (dataCarry ctx)) ψ ∈ C :=
    fun ψ hψ => subtract₂_preserves_on hS.subtract (fun _ h => h) c2 hψ
  have p3 : ∀ ψ ∈ C, evalLowCLM (S.stage3 ctx s) ψ ∈ C :=
    fun ψ hψ => step3_preserves hS hpl s hN hψ
  have p4 : ∀ ψ ∈ C, evalLowCLM (S.stage4 ctx) ψ ∈ C := fun ψ hψ => step4_preserves hS hpl ad hψ
  have h := g1.seq_on (g2.seq_on (h3.seq_on (h4.seq_on g5 p4) p3) p2) p1
  have e : 0 + (0 + ε1) + (ε2 + (0 + ε2) + (ε3 + (ε4 + (0 + (0 + ε5))))) =
      ε1 + 2 * ε2 + ε3 + ε4 + ε5 := by
    ring
  rw [e] at h
  exact h

/-- **Stacking the `work` and `data` families only** (the comparator family exact). -/
theorem coreFor_error_exact (hS : S.Exact ctx pl) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hN : ctx.N < ASize (dataCarry ctx))
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx)) {q1 q2 q5 : QFTSlot}
    {ε1 ε2 ε5 : ℚ} (h1 : QFTErrorOn pl.code (q1 ctx.work.active) ctx.work.active ε1)
    (h2 : QFTErrorOn pl.code (q2 (dataCarry ctx)) (dataCarry ctx) ε2)
    (h5 : QFTErrorOn pl.code (q5 ctx.work.active) ctx.work.active ε5) :
    GateErrorOn (retainedCode pl.code) ((S.withQFT q1 q2 q5).coreFor ctx s) (S.coreFor ctx s)
      (ε1 + 2 * ε2 + ε5) := by
  have h := coreFor_error_stacked hS hpl s hN ad (fw := S.cmpWide) (fd := S.cmpCarry)
    (fz := S.cmpAccum) (f1 := S.cmpLow) h1 h2 (GateErrorOn.refl _ _) (GateErrorOn.refl _ _) h5
  rw [show ε1 + 2 * ε2 + 0 + 0 + ε5 = ε1 + 2 * ε2 + ε5 by ring] at h
  exact h

set_option maxRecDepth 8192 in
/-- **Error over a stacked provider, against the ideal multiplier**, for a uniform arithmetic
constant: `stepErr K η` plus the per-family errors. -/
theorem core_error_stacked_of {K : ℝ} (hK : ArithConst K) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (hpl : CorePools (configContext cfg) pl)
    (hS : S.Exact (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {q1 q2 q5 fw fd fz f1 : QFTSlot} {ε1 ε2 ε3 ε4 ε5 : ℚ}
    (h1 : QFTErrorOn pl.code (q1 (configContext cfg).work.active) (configContext cfg).work.active ε1)
    (h2 : QFTErrorOn pl.code (q2 (dataCarry (configContext cfg))) (dataCarry (configContext cfg)) ε2)
    (h3 : GateErrorOn (retainedCode pl.code)
      ((S.withCmp fw fd fz f1).stage3 (configContext cfg) (coreStep3Layout cfg profile))
      (S.stage3 (configContext cfg) (coreStep3Layout cfg profile)) ε3)
    (h4 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 (configContext cfg))
      (S.stage4 (configContext cfg)) ε4)
    (h5 : QFTErrorOn pl.code (q5 (configContext cfg).work.active) (configContext cfg).work.active ε5)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    ‖evalLowCLM (((S.withQFT q1 q2 q5).withCmp fw fd fz f1).core cfg profile) ψ -
        Model.qs.eval cfg.idealGate ψ‖ ≤
      (stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε3 : ℝ) + (ε4 : ℝ) + (ε5 : ℝ)) * ‖ψ‖ := by
  have hP : ψ ∈ retainedCode pl.code :=
    (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hψ).1
  have ha := coreFor_error_stacked hS hpl (coreStep3Layout cfg profile) (coreStep3_fits cfg profile)
    (coreLayout_admitted cfg profile) h1 h2 h3 h4 h5 ψ hP
  have he : evalLowCLM (S.core cfg profile) ψ = Model.qs.eval cfg.approxGate ψ :=
    core_eval cfg profile pl hpl hS iso hcap hψ
  change ‖evalLowCLM (((S.withQFT q1 q2 q5).withCmp fw fd fz f1).core cfg profile) ψ -
    evalLowCLM (S.core cfg profile) ψ‖ ≤ _ at ha
  rw [he] at ha
  have hb := hK η cfg ψ (coreInput_valid cfg hψ)
  change ‖Model.qs.eval cfg.approxGate ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _ at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.qs.eval cfg.approxGate ψ) _).trans ?_
  push_cast at ha
  nlinarith

/-- The `work`/`data`-only form. -/
theorem core_error_of {K : ℝ} (hK : ArithConst K) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (hpl : CorePools (configContext cfg) pl)
    (hS : S.Exact (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {q1 q2 q5 : QFTSlot} {ε1 ε2 ε5 : ℚ}
    (h1 : QFTErrorOn pl.code (q1 (configContext cfg).work.active) (configContext cfg).work.active ε1)
    (h2 : QFTErrorOn pl.code (q2 (dataCarry (configContext cfg))) (dataCarry (configContext cfg)) ε2)
    (h5 : QFTErrorOn pl.code (q5 (configContext cfg).work.active) (configContext cfg).work.active ε5)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    ‖evalLowCLM ((S.withQFT q1 q2 q5).core cfg profile) ψ - Model.qs.eval cfg.idealGate ψ‖ ≤
      (stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε5 : ℝ)) * ‖ψ‖ := by
  have h := core_error_stacked_of hK cfg profile hpl hS iso hcap (fw := S.cmpWide) (fd := S.cmpCarry)
    (fz := S.cmpAccum) (f1 := S.cmpLow) h1 h2 (GateErrorOn.refl _ _) (GateErrorOn.refl _ _) h5 hψ
  have e : stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) + (ε5 : ℝ) =
      stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε5 : ℝ) := by push_cast; ring
  rw [e] at h
  exact h

/-- **Error over a stacked provider** (`work`/`data` families), with ForShor's constant. -/
theorem core_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (pl : PolicyPools), CorePools (configContext cfg) pl → ∀ (S : SiteProvider),
        S.Exact (configContext cfg) pl → FullControlIsolated (configContext cfg) →
        P₀Capacity (configContext cfg) → ∀ (q1 q2 q5 : QFTSlot) (ε1 ε2 ε5 : ℚ),
        QFTErrorOn pl.code (q1 (configContext cfg).work.active) (configContext cfg).work.active ε1 →
        QFTErrorOn pl.code (q2 (dataCarry (configContext cfg))) (dataCarry (configContext cfg)) ε2 →
        QFTErrorOn pl.code (q5 (configContext cfg).work.active) (configContext cfg).work.active ε5 →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) →
        ‖evalLowCLM ((S.withQFT q1 q2 q5).core cfg profile) ψ - Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, harith⟩ := arithConst_exists
  exact ⟨K, hK, hmax, fun η cfg profile pl hpl S hS iso hcap _ _ _ _ _ _ h1 h2 h5 ψ hψ =>
    core_error_of harith cfg profile hpl hS iso hcap h1 h2 h5 hψ⟩

/-- **Error over a stacked provider** (`work`, `data` and the approximable `comparator` members),
with ForShor's constant. -/
theorem core_error_stacked :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (pl : PolicyPools), CorePools (configContext cfg) pl → ∀ (S : SiteProvider),
        S.Exact (configContext cfg) pl → FullControlIsolated (configContext cfg) →
        P₀Capacity (configContext cfg) → ∀ (q1 q2 q5 fw fd fz f1 : QFTSlot) (ε1 ε2 ε3 ε4 ε5 : ℚ),
        QFTErrorOn pl.code (q1 (configContext cfg).work.active) (configContext cfg).work.active ε1 →
        QFTErrorOn pl.code (q2 (dataCarry (configContext cfg))) (dataCarry (configContext cfg)) ε2 →
        GateErrorOn (retainedCode pl.code)
          ((S.withCmp fw fd fz f1).stage3 (configContext cfg) (coreStep3Layout cfg profile))
          (S.stage3 (configContext cfg) (coreStep3Layout cfg profile)) ε3 →
        GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 (configContext cfg))
          (S.stage4 (configContext cfg)) ε4 →
        QFTErrorOn pl.code (q5 (configContext cfg).work.active) (configContext cfg).work.active ε5 →
        ∀ (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) →
        ‖evalLowCLM (((S.withQFT q1 q2 q5).withCmp fw fd fz f1).core cfg profile) ψ -
            Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε3 : ℝ) + (ε4 : ℝ) + (ε5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, harith⟩ := arithConst_exists
  exact ⟨K, hK, hmax, fun η cfg profile pl hpl S hS iso hcap _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    ψ hψ => core_error_stacked_of harith cfg profile hpl hS iso hcap h1 h2 h3 h4 h5 hψ⟩

/-- The exact provider against the ideal multiplier, for a uniform arithmetic constant. -/
theorem core_error_of_exact {K : ℝ} (hK : ArithConst K) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (hpl : CorePools (configContext cfg) pl)
    (hS : S.Exact (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    ‖evalLowCLM (S.core cfg profile) ψ - evalHighCLM cfg.idealGate ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  have he : evalLowCLM (S.core cfg profile) ψ = Model.qs.eval cfg.approxGate ψ :=
    core_eval cfg profile pl hpl hS iso hcap hψ
  rw [he]
  exact hK η cfg ψ (coreInput_valid cfg hψ)

end Error

/-! ## Peak -/

section Peak
variable {S : SiteProvider} {ctx : ArithmeticContext} {m : NegationMethod} {t : CoreTerms}

/-- **The core walk over a provider.** From `hybridBase ctx`, in either direction, the provider
core returns to `hybridBase ctx`, peaks at exactly `|hybridBase ctx| + t.total` and is well
formed. -/
theorem coreFor_walk (hW : S.Walks ctx m t) (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag)
    (hw : 0 < ctx.work.width) :
    WalkFact (scratchFor m) (hybridBase ctx) (S.coreFor ctx s) (t.total (coreLayout ctx).highWork) := by
  have hTw : WalkFact (scratchFor m) (hybridBase ctx) (S.cmpWide (Step3.wide s)) t.cmpWide := by
    rw [wide_eq_wideOf ctx s]; exact hW.cmpWide
  have f1 := load₂_fact m work_sub_hybridBase hW.load hW.qft1
  have f2 := subtract₂_fact m (z := dataCarry ctx) hW.subtract hW.qft2
  have f3 := Step3.step3G_fact m s ctx.N hTw hW.cmpCarry hW.site3 (wide_sub_hybridBase hw s)
    (work_mem_hybridBase (step3Helper_mem_work ctx hw)) flag_mem_hybridBase
  have f4 := streamedComparatorG_fact m (M := oddPart ctx) hW.cmpAccum hW.site4Low hW.cmpLowM hW.cmpLow hW.site4High
    dataTop_mem_hybridBase step4Helper_mem_hybridBase flag_mem_hybridBase
  have f5 := (load₂_fact m work_sub_hybridBase hW.unload hW.qft5).adj
  exact f1.seq (f2.seq (f3.seq (f4.seq f5)))

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

theorem core_walk (hW : S.Walks (configContext cfg) m t) :
    WalkFact (scratchFor m) (hybridBase (configContext cfg)) (S.core cfg profile)
      (t.total (coreLayout (configContext cfg)).highWork) :=
  coreFor_walk hW _ (configContext_work_pos cfg profile)

/-- **The peak over a provider** (equality, ForShor's `peakQubitsFor`): `|hybridBase| + t.total`. -/
theorem core_peak (hW : S.Walks (configContext cfg) m t) :
    (S.core cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card + t.total (coreLayout (configContext cfg)).highWork :=
  ((core_walk cfg profile hW) true).2.1

theorem core_after (hW : S.Walks (configContext cfg) m t) :
    after (S.core cfg profile) true (hybridBase (configContext cfg)) =
      hybridBase (configContext cfg) :=
  ((core_walk cfg profile hW) true).1

theorem core_wellFormed (hW : S.Walks (configContext cfg) m t) :
    WellFormed (S.core cfg profile) true (hybridBase (configContext cfg)) :=
  ((core_walk cfg profile hW) true).2.2

theorem core_peak_card (hW : S.Walks (configContext cfg) m t)
    (iso : FullControlIsolated (configContext cfg)) :
    (S.core cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 +
        t.total (coreLayout (configContext cfg)).highWork := by
  rw [core_peak cfg profile hW, hybridBase_card iso]

end Peak

/-! ## Footprint, reach, scratch -/

section Footprint
variable {S : SiteProvider} {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem toFinset_sub {l : List ℕ} {T : Finset ℕ} (h : ∀ q ∈ l, q ∈ T) : l.toFinset ⊆ T :=
  fun q hq => h q (List.mem_toFinset.mp hq)

/-- **`ownedFoot` over a provider** (hence the walk's reach): inside `coreOwned`. -/
theorem coreFor_ownedFoot (hF : S.Foot ctx pl.wires) (hpl : CorePools ctx pl)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag)
    (h3 : step3Helper ctx ∈ ctx.work.active.qubits) :
    (S.coreFor ctx s).ownedFoot ⊆ (coreOwned ctx).toFinset := by
  let O := (coreOwned ctx).toFinset
  have hW : pl.wires ⊆ O := hpl.wires_subset
  have oD : ∀ q ∈ ctx.data.active.qubits, q ∈ O := fun _ h => List.mem_toFinset.mpr (mem_coreOwned_data h)
  have oW : ∀ q ∈ ctx.work.active.qubits, q ∈ O := fun _ h => List.mem_toFinset.mpr (mem_coreOwned_work h)
  have oC : ∀ q ∈ (dataCarry ctx).qubits, q ∈ O :=
    fun _ h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry h)
  have oWide : ∀ q ∈ (wideOf ctx).qubits, q ∈ O := fun q h => by
    rcases mem_wideOf h with h | h
    · exact oC q h
    · exact h ▸ oW _ h3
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
  have oFlag : ctx.flag ∈ O := List.mem_toFinset.mpr flag_mem_coreOwned'
  have u2 {A B : Finset ℕ} (hA : A ⊆ O) (hB : B ⊆ O) : A ∪ B ⊆ O := Finset.union_subset hA hB
  have oFlagReg : (qubitReg ctx.flag).qubits.toFinset ⊆ O := by
    simp [qubitReg, Reg.singleton, oFlag]
  have hTw : (S.cmpWide (Step3.wide s)).ownedFoot ⊆ O := by
    rw [wide_eq_wideOf ctx s]; exact hF.cmpWide.trans (u2 (toFinset_sub oWide) hW)
  have hwq : ∀ q ∈ (Step3.wide s).qubits, q ∈ O := by
    rw [wide_eq_wideOf ctx s]; exact oWide
  simp only [SiteProvider.coreFor, LowGate.ownedFoot, Finset.union_subset_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact load₂_ownedFoot_sub oW (hF.qft1.trans (u2 (toFinset_sub oW) hW))
      (hF.load.trans (u2 (u2 (u2 (toFinset_sub oD) (toFinset_sub oW)) hW)
        (Finset.singleton_subset_iff.mpr oCtrl)))
  · exact subtract₂_ownedFoot_sub (hF.qft2.trans (u2 (toFinset_sub oC) hW))
      (hF.subtract.trans (u2 (u2 (toFinset_sub oW) (toFinset_sub oC)) hW))
  · exact Step3.step3G_ownedFoot_sub s ctx.N hTw hwq (hF.cmpCarry.trans (u2 (toFinset_sub oC) hW))
      (fun θ => (hF.site3 θ).trans (u2 (u2 oFlagReg (toFinset_sub oC)) hW))
      (oW _ h3) oFlag
  · exact streamedComparatorG_ownedFoot_sub (hF.cmpAccum.trans (u2 (toFinset_sub oAcc) hW))
      (hF.cmpLowM.trans (u2 (toFinset_sub oLow) hW)) (hF.cmpLow.trans (u2 (toFinset_sub oLow) hW))
      (fun θ => (hF.site4Low θ).trans (u2 (u2 (toFinset_sub oLow) (toFinset_sub oAcc)) hW))
      (fun h θ => (hF.site4High h θ).trans (u2 (u2 (toFinset_sub oHigh) (toFinset_sub oAcc)) hW))
      (List.mem_toFinset.mpr dataTop_mem_coreOwned) (List.mem_toFinset.mpr step4Helper_mem_coreOwned)
      oFlag
  · exact load₂_ownedFoot_sub oW (hF.qft5.trans (u2 (toFinset_sub oW) hW))
      (hF.unload.trans (u2 (u2 (u2 (toFinset_sub oC) (toFinset_sub oW)) hW)
        (Finset.singleton_subset_iff.mpr oCtrl)))

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

theorem core_ownedFoot (hF : S.Foot (configContext cfg) pl.wires)
    (hpl : CorePools (configContext cfg) pl) :
    (S.core cfg profile).ownedFoot ⊆ (coreOwned (configContext cfg)).toFinset :=
  coreFor_ownedFoot hF hpl _ (step3Helper_mem cfg profile)

/-- **Reach over a provider**: every qubit the walk can make live is in `coreOwned`. -/
theorem core_reach (hF : S.Foot (configContext cfg) pl.wires)
    (hpl : CorePools (configContext cfg) pl) :
    reach (S.core cfg profile) ⊆ (coreOwned (configContext cfg)).toFinset :=
  (LowGate.reach_subset_ownedFoot _).trans (core_ownedFoot cfg profile hF hpl)

/-- **Support over a provider** (lemma 9, generalised): `usedQubits ⊆ coreOwned`. -/
theorem core_support (hF : S.Foot (configContext cfg) pl.wires)
    (hpl : CorePools (configContext cfg) pl) :
    (S.core cfg profile).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset :=
  ((LowGate.usedQubits_subset_lowFootprint _).trans (LowGate.lowFootprint_subset_ownedFoot _)).trans
    (core_ownedFoot cfg profile hF hpl)

/-- **Scratch excluded over a provider.** -/
theorem core_excludes_scratch (hF : S.Foot (configContext cfg) pl.wires)
    (hpl : CorePools (configContext cfg) pl) (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (S.core cfg profile).usedQubits (configContext cfg).scratch.ownedQubits.toFinset := by
  apply Finset.disjoint_left.mpr
  intro q hq hs
  exact coreOwned_disjoint_scratch _ iso
    (List.mem_toFinset.mp (core_support cfg profile hF hpl hq)) (List.mem_toFinset.mp hs)

/-- **The frame lemma over a provider**: from every `HybridSpace` live set. -/
theorem core_walk_frame {m : NegationMethod} {t : CoreTerms} (hW : S.Walks (configContext cfg) m t)
    (hF : S.Foot (configContext cfg) pl.wires) (hpl : CorePools (configContext cfg) pl)
    {L : Finset ℕ} (hL : HybridSpace (configContext cfg) L) :
    WalkFact (scratchFor m) L (S.core cfg profile)
      (t.total (coreLayout (configContext cfg)).highWork) :=
  (core_walk cfg profile hW).of_superset_of_reach hL.base_sub (core_reach cfg profile hF hpl)
    fun q hq ho => hL.owned_live q hq (List.mem_toFinset.mp ho)

theorem core_peak_frame {m : NegationMethod} {t : CoreTerms} (hW : S.Walks (configContext cfg) m t)
    (hF : S.Foot (configContext cfg) pl.wires) (hpl : CorePools (configContext cfg) pl)
    {L : Finset ℕ} (hL : HybridSpace (configContext cfg) L) :
    (S.core cfg profile).peakQubitsFor m L =
      L.card + t.total (coreLayout (configContext cfg)).highWork :=
  ((core_walk_frame cfg profile hW hF hpl hL) true).2.1

end Footprint

/-! ## The provider core as a `LowCore` -/

section LowCoreInst
variable (S : SiteProvider) (P : ShorLoweringPolicy) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (t : CoreTerms)
  (hW : S.Walks (configContext cfg) P.negation t) (hF : S.Foot (configContext cfg) pl.wires)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))

/-- **An exact provider core as a `LowCore`** against ForShor's ideal multiplier. -/
noncomputable def lowCore (hS : S.Exact (configContext cfg) pl) {K : ℝ} (hK : ArithConst K) :
    LowCore P where
  gate := S.core cfg profile
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η
  error := fun _ hψ => core_error_of_exact hK cfg profile hpl hS iso hcap hψ
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := core_walk cfg profile hW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := core_reach cfg profile hF hpl

/-- The same against `cfg.approxGate`, error `0`. -/
noncomputable def lowCoreExact (hS : S.Exact (configContext cfg) pl) : LowCore P where
  gate := S.core cfg profile
  ideal := cfg.approxGate
  code := coreInputCode (configContext cfg)
  err := 0
  error := fun ψ hψ => by
    have he : evalLowCLM (S.core cfg profile) ψ = Model.qs.eval cfg.approxGate ψ :=
      core_eval cfg profile pl hpl hS iso hcap hψ
    rw [he]
    simp
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := core_walk cfg profile hW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := core_reach cfg profile hF hpl

end LowCoreInst

section LowCoreStacked
variable (S : SiteProvider) (P : ShorLoweringPolicy) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hS : S.Exact (configContext cfg) pl)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
  (q1 q2 q5 fw fd fz f1 : QFTSlot) (ε1 ε2 ε3 ε4 ε5 : ℚ)
  (h1 : QFTErrorOn pl.code (q1 (configContext cfg).work.active) (configContext cfg).work.active ε1)
  (h2 : QFTErrorOn pl.code (q2 (dataCarry (configContext cfg))) (dataCarry (configContext cfg)) ε2)
  (h3 : GateErrorOn (retainedCode pl.code)
    ((S.withCmp fw fd fz f1).stage3 (configContext cfg) (coreStep3Layout cfg profile))
    (S.stage3 (configContext cfg) (coreStep3Layout cfg profile)) ε3)
  (h4 : GateErrorOn (retainedCode pl.code) ((S.withCmp fw fd fz f1).stage4 (configContext cfg))
    (S.stage4 (configContext cfg)) ε4)
  (h5 : QFTErrorOn pl.code (q5 (configContext cfg).work.active) (configContext cfg).work.active ε5)
  (t : CoreTerms)

/-- **A stacked provider core as a `LowCore`**: the exact provider `S` with the `work` and
`data` transforms replaced; error `stepErr K η + ε1 + 2 ε2 + ε5`. -/
noncomputable def lowCoreWithQFT (hW : (S.withQFT q1 q2 q5).Walks (configContext cfg) P.negation t)
    (hF : (S.withQFT q1 q2 q5).Foot (configContext cfg) pl.wires) {K : ℝ} (hK : ArithConst K) :
    LowCore P where
  gate := (S.withQFT q1 q2 q5).core cfg profile
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε5 : ℝ)
  error := fun _ hψ => core_error_of hK cfg profile hpl hS iso hcap h1 h2 h5 hψ
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := core_walk cfg profile hW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := core_reach cfg profile hF hpl

/-- **A fully stacked provider core as a `LowCore`**: also the approximable
comparator members replaced; error `stepErr K η + ε1 + 2 ε2 + ε3 + ε4 + ε5`. -/
noncomputable def lowCoreStacked
    (hW : ((S.withQFT q1 q2 q5).withCmp fw fd fz f1).Walks (configContext cfg) P.negation t)
    (hF : ((S.withQFT q1 q2 q5).withCmp fw fd fz f1).Foot (configContext cfg) pl.wires)
    {K : ℝ} (hK : ArithConst K) : LowCore P where
  gate := ((S.withQFT q1 q2 q5).withCmp fw fd fz f1).core cfg profile
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η + (ε1 : ℝ) + 2 * (ε2 : ℝ) + (ε3 : ℝ) + (ε4 : ℝ) + (ε5 : ℝ)
  error := fun _ hψ => core_error_stacked_of hK cfg profile hpl hS iso hcap h1 h2 h3 h4 h5 hψ
  base := hybridBase (configContext cfg)
  term := t.total (coreLayout (configContext cfg)).highWork
  walk := core_walk cfg profile hW
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := core_reach cfg profile hF hpl

end LowCoreStacked

end SiteProvider

#print axioms QFTErrorOn.of_law
#print axioms QFTErrorOn.gateErrorOn
#print axioms SiteProvider.core_eval
#print axioms SiteProvider.coreFor_preserves_pools
#print axioms SiteProvider.core_pools_clean
#print axioms SiteProvider.coreFor_error_stacked
#print axioms SiteProvider.coreFor_error_exact
#print axioms SiteProvider.core_error_stacked_of
#print axioms SiteProvider.core_error_of
#print axioms SiteProvider.core_error_stacked
#print axioms SiteProvider.core_error
#print axioms SiteProvider.core_error_of_exact
#print axioms SiteProvider.coreFor_walk
#print axioms SiteProvider.core_peak
#print axioms SiteProvider.core_after
#print axioms SiteProvider.core_wellFormed
#print axioms SiteProvider.core_peak_card
#print axioms SiteProvider.coreFor_ownedFoot
#print axioms SiteProvider.core_reach
#print axioms SiteProvider.core_support
#print axioms SiteProvider.core_excludes_scratch
#print axioms SiteProvider.core_walk_frame
#print axioms SiteProvider.core_peak_frame
#print axioms SiteProvider.lowCore
#print axioms SiteProvider.lowCoreExact
#print axioms SiteProvider.lowCoreWithQFT
#print axioms SiteProvider.lowCoreStacked

end Hybrid
