import PolicyHybridCore
import PolicyCore
import ReducedCore
import Hybrid.PolicyRootSupport

/-!
# Roots from the fit and support of the policy core (adapter lemma 9)

* `PolicyPhases.ofFit`: the three policy roots built from `CorePools`, `CoreSitesFit` and
  `FullControlIsolated` (no further premise). `PolicyPhases` is a subsingleton
  (`PolicyPhases.eq_ofFit`), so the roots are dictated by the policy; their circuits are the
  policy's own dispatchers on the pools (`PolicyPhases.ofFit_circuits`).
* `hybridCoreWith_support`: the policy core touches only `coreOwned`.
* `hybridCoreWith_excludes_scratch`: no qubit of the scratch register (active or reserve) is
  touched by the policy core, for every submission policy `L` (Toom–Cook bands included).
-/

namespace Hybrid

open Shor ArithmeticAQFT

/-! ## The roots from the fit -/

section Roots
variable {ctx : ArithmeticContext} {pl : PolicyPools}

theorem CorePools.ctrl_not_X (hpl : CorePools ctx pl) : ctx.ctrl ∉ pl.X.qubits :=
  fun h => (hpl.2.2 _ (List.mem_append_left _ h)).2.2.2.2.1 rfl

theorem CorePools.ctrl_not_Z (hpl : CorePools ctx pl) : ctx.ctrl ∉ pl.Z.qubits :=
  fun h => (hpl.2.2 _ (List.mem_append_right _ h)).2.2.2.2.1 rfl

theorem FullControlIsolated.ctrl_not_data (iso : FullControlIsolated ctx) :
    ctx.ctrl ∉ ctx.data.active.qubits :=
  fun h => iso.1 (List.mem_append_left _ h)

theorem FullControlIsolated.ctrl_not_dataCarry (iso : FullControlIsolated ctx) :
    ctx.ctrl ∉ (ctx.data.grow 1).active.qubits := by
  intro h
  have ho : ctx.ctrl ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at ho
  exact iso.1 ho

theorem FullControlIsolated.ctrl_not_work (iso : FullControlIsolated ctx) :
    ctx.ctrl ∉ ctx.work.active.qubits :=
  fun h => iso.2.1 (List.mem_append_left _ h)

private theorem not_mem_append {c : ℕ} {a b : List ℕ} (ha : c ∉ a) (hb : c ∉ b) : c ∉ a ++ b :=
  fun h => (List.mem_append.mp h).elim ha hb

/-- The three root sites fit (clause 3 of `coreSites_fit`). -/
theorem CoreSitesFit.load {L : PhaseProductLowerer} (h : CoreSitesFit L ctx pl) :
    PoolFit L pl ctx.data.active ctx.work.active :=
  (coreSites_fit h).2.2 (ctx.data.active, ctx.work.active) (by simp [rootSites])

theorem CoreSitesFit.subtract {L : PhaseProductLowerer} (h : CoreSitesFit L ctx pl) :
    PoolFit L pl ctx.work.active (ctx.data.grow 1).active :=
  (coreSites_fit h).2.2 (ctx.work.active, dataCarry ctx) (by simp [rootSites])

theorem CoreSitesFit.unload {L : PhaseProductLowerer} (h : CoreSitesFit L ctx pl) :
    PoolFit L pl (ctx.data.grow 1).active ctx.work.active :=
  (coreSites_fit h).2.2 (dataCarry ctx, ctx.work.active) (by simp [rootSites])

end Roots

/-- **Roots from the fit.** The policy roots of the core, built from the pools, the site fit and the control
isolation. Computable; every workspace is `PoolFit.workspace` (reserves = the pools). -/
def PolicyPhases.ofFit (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools)
    (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (iso : FullControlIsolated ctx) :
    PolicyPhases L ctx pl where
  load := PolicyRoot.ofFit hfit.load (some ctx.ctrl) fun c hc => by
    cases hc
    exact ⟨not_mem_append (FullControlIsolated.ctrl_not_data iso) hpl.ctrl_not_X,
      not_mem_append (FullControlIsolated.ctrl_not_work iso) hpl.ctrl_not_Z⟩
  subtract := PolicyRoot.ofFit hfit.subtract none fun _ hc => nomatch hc
  unload := PolicyRoot.ofFit hfit.unload (some ctx.ctrl) fun c hc => by
    cases hc
    exact ⟨not_mem_append (FullControlIsolated.ctrl_not_dataCarry iso) hpl.ctrl_not_X,
      not_mem_append (FullControlIsolated.ctrl_not_work iso) hpl.ctrl_not_Z⟩

namespace PolicyPhases
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}

instance : Subsingleton (PolicyPhases L ctx pl) where
  allEq r₁ r₂ := by
    obtain ⟨l₁, s₁, u₁⟩ := r₁
    obtain ⟨l₂, s₂, u₂⟩ := r₂
    rw [Subsingleton.elim l₁ l₂, Subsingleton.elim s₁ s₂, Subsingleton.elim u₁ u₂]

/-- **The policy dictates the roots**: every `PolicyPhases L ctx pl` is `ofFit`. -/
theorem eq_ofFit (r : PolicyPhases L ctx pl) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (iso : FullControlIsolated ctx) :
    r = ofFit L ctx pl hpl hfit iso :=
  Subsingleton.elim _ _

/-- The circuits of `ofFit`: on each root, the policy's own dispatcher
(`Policy.lowerCSignedPhaseProd` / `Policy.lowerSignedPhaseProd`) on the operands grown into the
pools, `PoolFit.workspace` having `xReserve = pl.X` and `zReserve = pl.Z`. -/
theorem ofFit_circuits (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl)
    (iso : FullControlIsolated ctx) :
    let r := ofFit L ctx pl hpl hfit iso
    let w₁ := hfit.load.workspace
    let w₂ := hfit.subtract.workspace
    let w₅ := hfit.unload.workspace
    r.load.circuit = (LowGate.zeroExtend w₁.xExt 1 ;; LowGate.zeroExtend w₁.zExt 1 ;;
        L.lowerCSignedPhaseProd ctx.ctrl (step1Coefficient ctx.c ctx.N)
          (w₁.xExt.grow 1) (w₁.zExt.grow 1) ;;
        LowGate.zeroDealloc w₁.zExt 1 ;; LowGate.zeroDealloc w₁.xExt 1) ∧
      r.subtract.circuit = (LowGate.zeroExtend w₂.xExt 1 ;; LowGate.zeroExtend w₂.zExt 1 ;;
        L.lowerSignedPhaseProd (step2Coefficient ctx.N ctx.data ctx.work)
          (w₂.xExt.grow 1) (w₂.zExt.grow 1) ;;
        LowGate.zeroDealloc w₂.zExt 1 ;; LowGate.zeroDealloc w₂.xExt 1) ∧
      r.unload.circuit = (LowGate.zeroExtend w₅.xExt 1 ;; LowGate.zeroExtend w₅.zExt 1 ;;
        L.lowerCSignedPhaseProd ctx.ctrl (step5Coefficient (coreK5 ctx) ctx.N)
          (w₅.xExt.grow 1) (w₅.zExt.grow 1) ;;
        LowGate.zeroDealloc w₅.zExt 1 ;; LowGate.zeroDealloc w₅.xExt 1) ∧
      w₁.xReserve = pl.X ∧ w₁.zReserve = pl.Z ∧ w₂.xReserve = pl.X ∧ w₂.zReserve = pl.Z ∧
      w₅.xReserve = pl.X ∧ w₅.zReserve = pl.Z :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PolicyPhases

/-! ## Support of the policy core (lemma 9) -/

section Support
variable {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem mem_coreOwned_dataCarry {q : Nat} (h : q ∈ (ctx.data.grow 1).active.qubits) :
    q ∈ coreOwned ctx := by
  have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at hh
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))

private theorem mem_coreOwned_dataOwned {q : Nat} (h : q ∈ ctx.data.ownedQubits) :
    q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

private theorem mem_coreOwned_workOwned {q : Nat} (h : q ∈ ctx.work.ownedQubits) :
    q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))

private theorem mem_coreOwned_data {q : Nat} (h : q ∈ ctx.data.active.qubits) :
    q ∈ coreOwned ctx := mem_coreOwned_dataOwned (List.mem_append_left _ h)

private theorem mem_coreOwned_work {q : Nat} (h : q ∈ ctx.work.active.qubits) :
    q ∈ coreOwned ctx := mem_coreOwned_workOwned (List.mem_append_left _ h)

private theorem ctrl_mem_coreOwned : ctx.ctrl ∈ coreOwned ctx := List.mem_cons_self ..

private theorem flag_mem_coreOwned : ctx.flag ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- The pools lie in the owned data/work reserves. -/
theorem CorePools.wires_subset (hpl : CorePools ctx pl) :
    pl.wires ⊆ (coreOwned ctx).toFinset := by
  intro q hq
  apply List.mem_toFinset.mpr
  rcases (PolicyPools.mem_wires pl q).mp hq with h | h
  · exact mem_coreOwned_dataOwned (List.mem_append_right _ (List.mem_of_mem_drop (hpl.1 q h)))
  · exact mem_coreOwned_workOwned (List.mem_append_right _ (List.mem_of_mem_drop (hpl.2.1 q h)))

private theorem step4_support (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl) :
    (streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx)).usedQubits ⊆
      (coreOwned ctx).toFinset := by
  let l := coreLayout ctx
  refine (streamedComparator_support_in _ (policyMiddle_footprintIn L F pl) l _).trans ?_
  have hw (q : ℕ) (h : q ∈ l.work.qubits) : q ∈ coreOwned ctx := by
    rw [show l.work = ctx.work.active from coreLayout_work ctx] at h
    exact mem_coreOwned_work h
  intro q hq
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with (((h | h) | h) | (h | h | h)) | h
  · exact List.mem_toFinset.mpr (hw q (List.mem_append_left _ h))
  · exact List.mem_toFinset.mpr (hw q (List.mem_append_right _ h))
  · change q ∈ l.data.qubits ++ [l.helper] at h
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp h with h | h
    · exact mem_coreOwned_data h
    · rw [List.mem_singleton.mp h]
      exact mem_coreOwned_workOwned (List.mem_append_right _ (step4Helper_mem ctx))
  · subst h
    exact List.mem_toFinset.mpr (mem_coreOwned_dataOwned (List.mem_append_right _ (dataTop_mem ctx)))
  · subst h
    exact List.mem_toFinset.mpr
      (mem_coreOwned_workOwned (List.mem_append_right _ (step4Helper_mem ctx)))
  · subst h
    exact List.mem_toFinset.mpr flag_mem_coreOwned
  · exact hpl.wires_subset h

/-- Lemma 9 for an arbitrary context: the policy core touches only `coreOwned ctx`, given the
pools in the reserves and the Step 3 helper `work.active[0]` present. -/
theorem hybridCoreWithFor_support (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) (hpl : CorePools ctx pl)
    (h3 : step3Helper ctx ∈ ctx.work.active.qubits) :
    (hybridCoreWithFor L ctx s pl r).usedQubits ⊆ (coreOwned ctx).toFinset := by
  have hW := hpl.wires_subset
  have s1 := policyStep1_support F (L := L) (pl := pl) ctx.c ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace r.load
  have s2 := policyStep2_support F (L := L) (pl := pl) ctx.N ctx.data ctx.work ctx.hworkspace
    r.subtract
  have s3 := step3_support_in _ (policyMiddle_footprintIn L F pl) s ctx.N
  have s5 := policyStep5_support F (L := L) (pl := pl) (coreK5 ctx) ctx.N ctx.ctrl ctx.data
    ctx.work ctx.hworkspace r.unload
  simp only [hybridCoreWithFor, LowGate.usedQubits, Finset.union_subset_iff]
  refine ⟨?_, ?_, ?_, step4_support L F hpl, ?_⟩
  · refine s1.trans ?_
    simp only [Finset.union_subset_iff, Finset.singleton_subset_iff]
    refine ⟨⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_data (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_work (List.mem_toFinset.mp h))⟩, hW⟩,
      List.mem_toFinset.mpr ctrl_mem_coreOwned⟩
  · refine s2.trans ?_
    simp only [Finset.union_subset_iff]
    exact ⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_work (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry (List.mem_toFinset.mp h))⟩, hW⟩
  · refine s3.trans (Finset.union_subset ?_ hW)
    intro q hq
    have hm : q ∈ (ctx.data.grow 1).active.qubits ++ [step3Helper ctx, ctx.flag] :=
      List.mem_toFinset.mp hq
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hm with h | h
    · exact mem_coreOwned_dataCarry h
    · have hh : q = step3Helper ctx ∨ q = ctx.flag := by simpa using h
      rcases hh with rfl | rfl
      · exact mem_coreOwned_work h3
      · exact flag_mem_coreOwned
  · refine s5.trans ?_
    simp only [Finset.union_subset_iff, Finset.singleton_subset_iff]
    refine ⟨⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_work (List.mem_toFinset.mp h))⟩, hW⟩,
      List.mem_toFinset.mpr ctrl_mem_coreOwned⟩

end Support

/-- **Lemma 9 (support).** For every submission policy `L`, the policy core touches only the
owned registers `ctrl :: flag :: (data.owned ++ work.owned)` (same set as `hybridCore_support`),
given the pools in `data.reserve.drop 1` / `work.reserve.drop 1`. -/
theorem hybridCoreWith_support (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl) :
    (hybridCoreWith L cfg profile pl r).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset :=
  hybridCoreWithFor_support L F _ _ pl r hpl (step3Helper_mem cfg profile)

/-- **Lemma 9 (scratch excluded).** For every submission policy `L` (Toom–Cook bands included),
no qubit of the scratch register `ctx.scratch` (active bits and reserve) is used by the emitted
policy core `hybridCoreWith L cfg profile pl r`. -/
theorem hybridCoreWith_excludes_scratch (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) :
    ∀ q ∈ (configContext cfg).scratch.ownedQubits,
      q ∉ (hybridCoreWith L cfg profile pl r).usedQubits := by
  intro q hs hq
  exact coreOwned_disjoint_scratch _ iso
    (List.mem_toFinset.mp (hybridCoreWith_support L F cfg profile pl r hpl hq)) hs

/-- `Finset.Disjoint` form, as `hybridCore_excludes_scratch`. -/
theorem hybridCoreWith_disjoint_scratch (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (hybridCoreWith L cfg profile pl r).usedQubits
      (configContext cfg).scratch.ownedQubits.toFinset := by
  rw [Finset.disjoint_left]
  intro q hq hs
  exact hybridCoreWith_excludes_scratch L F cfg profile pl r hpl iso q (List.mem_toFinset.mp hs) hq

/-- Reduced intertwining of the policy core, **conditional on the core's equivalence** `heval`
(lemma 7, `hybridCoreWith_eval`). Once lemma 7 lands this is the analogue of
`hybridCore_reduced_intertwines`. -/
theorem hybridCoreWith_reduced_intertwines_of_eval (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl)
    (heval : ∀ ψ ∈ coreInputCode (configContext cfg),
      LowerGateClass.evalL (qs := Model.qs) (hybridCoreWith L cfg profile pl r) ψ =
        Model.qs.eval cfg.approxGate ψ)
    (Q : PhaseProductLowerer) (hQ : Q.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (hw : Q.GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits)
    (hψ : insertZeroState (configContext cfg).scratch.ownedQubits ψ ∈
      coreInputCode (configContext cfg)) :
    let removed := (configContext cfg).scratch.ownedQubits
    let core := hybridCoreWith L cfg profile pl r
    Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        Model.qs.eval cfg.approxGate (insertZeroState removed ψ) := by
  refine ⟨hybridCoreWith_disjoint_scratch L F cfg profile pl r hpl iso, ?_⟩
  unfold evalReducedCore
  rw [heval _ hψ]
  exact insert_erase_state _ (oldCoreOutput_clean_scratch cfg Q hQ iso hw hψ)

#print axioms PolicyPhases.ofFit
#print axioms PolicyPhases.eq_ofFit
#print axioms PolicyPhases.ofFit_circuits
#print axioms hybridCoreWithFor_support
#print axioms hybridCoreWith_support
#print axioms hybridCoreWith_excludes_scratch
#print axioms hybridCoreWith_disjoint_scratch
#print axioms hybridCoreWith_reduced_intertwines_of_eval

/-! ## Smoke check at the N = 3 fixture (empty-band `P`, pools `X = [3]`, `Z = [12]`) -/

namespace PolicyReducedFixture

open ArithmeticAQFT.ValidCoreChecks PolicyCoreFixture

set_option maxRecDepth 16384

theorem profile : FactoringProfile (configContext cfg) := by
  change 2 ≤ 2 ∧ 3 < 2^2
  decide

/-- The roots built by `ofFit` from the fixture's fit. -/
def phases : PolicyPhases lowerer ctx pools :=
  PolicyPhases.ofFit lowerer ctx pools fixture_corePools fixture_coreSitesFit iso

/-- The emitted policy core at the fixture, on physical coordinates (`ctx = configContext cfg`). -/
def emitted : LowGate := hybridCoreWithFor lowerer ctx (coreStep3Layout cfg profile) pools phases

theorem emitted_eq : emitted = hybridCoreWith lowerer cfg profile pools phases := rfl

theorem emitted_excludes_scratch :
    ∀ q ∈ (configContext cfg).scratch.ownedQubits, q ∉ emitted.usedQubits :=
  emitted_eq ▸ hybridCoreWith_excludes_scratch lowerer (PhaseProductLowerer.ofPolicyFacts P) cfg profile pools phases fixture_corePools iso

/-- The same fact decided by the kernel on the emitted gate itself. -/
theorem emitted_excludes_scratch_decide :
    ∀ q ∈ (configContext cfg).scratch.ownedQubits, q ∉ emitted.usedQubits := by
  decide +kernel

theorem emitted_support_decide :
    emitted.usedQubits ⊆ (coreOwned (configContext cfg)).toFinset := by
  decide +kernel

/-- The policy roots and middles do engage the pools `3` and `12`: 14 wires, against 12 for the
policy-free `largestSquareCore` fixture (`CoreFixture.emitted_wire_count`). -/
theorem emitted_uses_pools :
    3 ∈ emitted.usedQubits ∧ 12 ∈ emitted.usedQubits ∧ emitted.usedQubits.card = 14 := by
  decide +kernel

#eval emitted.usedQubits.card
#eval emitted.usedQubits

#print axioms emitted_eq
#print axioms emitted_excludes_scratch
#print axioms emitted_excludes_scratch_decide
#print axioms emitted_support_decide
#print axioms emitted_uses_pools

end PolicyReducedFixture

end Hybrid
