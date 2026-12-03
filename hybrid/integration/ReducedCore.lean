import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.ModMul
import HybridCore
import Hybrid.FourierFootprint

namespace Hybrid

open Shor ArithmeticAQFT

def coreOwned (ctx : ArithmeticContext) : List Nat :=
  ctx.ctrl :: ctx.flag :: (ctx.data.ownedQubits ++ ctx.work.ownedQubits)

private theorem mem_coreOwned_dataCarry (ctx : ArithmeticContext) {q : Nat}
    (h : q ∈ (ctx.data.grow 1).active.qubits) : q ∈ coreOwned ctx := by
  have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at hh
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))

private theorem mem_coreOwned_data (ctx : ArithmeticContext) {q : Nat}
    (h : q ∈ ctx.data.active.qubits) : q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))

private theorem mem_coreOwned_work (ctx : ArithmeticContext) {q : Nat}
    (h : q ∈ ctx.work.active.qubits) : q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))

private theorem core_step4_support (middle : Middle) (hm : MiddleFootprint middle)
    (ctx : ArithmeticContext) :
    (streamedComparator middle (coreLayout ctx) (oddPart ctx)).usedQubits ⊆
      (coreOwned ctx).toFinset := by
  let l := coreLayout ctx
  have hh : l.helper ∈ coreOwned ctx := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_append_right _ (step4Helper_mem ctx))))
  have ht : l.top ∈ coreOwned ctx := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ (dataTop_mem ctx))))
  have hf : l.flag ∈ coreOwned ctx := by change ctx.flag ∈ _; simp [coreOwned]
  have hc : (maskedCopy l).usedQubits ⊆ (coreOwned ctx).toFinset := by
    simp only [maskedCopy, LowGate.usedQubits, Finset.union_subset_iff, Finset.singleton_subset_iff,
      Finset.insert_subset_iff, List.mem_toFinset]
    exact ⟨ht,⟨ht,hh,hf⟩,ht⟩
  have hb : (streamBody middle l (oddPart ctx)).usedQubits ⊆ (coreOwned ctx).toFinset := by
    apply (splitTransferWithHigh_support middle hm _ _ _ _).trans
    intro q hq
    have hq' : q ∈ l.lowWork.qubits ∨ q ∈ l.highWork.qubits ∨ q ∈ l.accum.qubits := by
      simpa only [Finset.mem_union, List.mem_toFinset, or_assoc] using hq
    have w (h : q ∈ l.work.qubits) : q ∈ coreOwned ctx := by
      rw [show l.work = ctx.work.active from coreLayout_work ctx] at h
      exact mem_coreOwned_work ctx h
    apply List.mem_toFinset.mpr
    rcases hq' with h | h | h
    · exact w (List.mem_append_left _ h)
    · exact w (List.mem_append_right _ h)
    · change q ∈ l.data.qubits ++ [l.helper] at h
      rcases List.mem_append.mp h with h | h
      · exact mem_coreOwned_data ctx h
      · rwa [List.mem_singleton.mp h]
  simp only [streamedComparator, computeCopyUncompute, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨hc, hb, hc, hb⟩

theorem hybridCore_support {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (middle : Middle) (hm : MiddleFootprint middle)
    (p : CorePhases (configContext cfg)) :
    (hybridCore cfg profile middle p).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset := by
  let ctx := configContext cfg
  have s1 : (retainedStep1 middle ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.load).usedQubits ⊆
      (coreOwned ctx).toFinset := by
    apply (retainedLoad_support middle hm p.load).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hq ⊢
    rcases hq with (h | h) | rfl
    · exact mem_coreOwned_data ctx h
    · exact mem_coreOwned_work ctx h
    · simp [coreOwned, ctx]
  have s2 : (retainedStep2 middle ctx.N ctx.data ctx.work ctx.hworkspace p.subtract).usedQubits ⊆
      (coreOwned ctx).toFinset := by
    apply (retainedStep2_support middle hm _ _ _ _ _).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    exact hq.elim (mem_coreOwned_work ctx) (mem_coreOwned_dataCarry ctx)
  have s3 : (Step3.step3 middle (coreStep3Layout cfg profile) ctx.N).usedQubits ⊆ (coreOwned ctx).toFinset := by
    apply (step3_support middle hm _ _).trans
    intro q hq
    have hm : q ∈ (ctx.data.grow 1).active.qubits ++ [step3Helper ctx, ctx.flag] :=
      List.mem_toFinset.mp hq
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hm with h | h
    · exact mem_coreOwned_dataCarry ctx h
    · have hh : q = step3Helper ctx ∨ q = ctx.flag := by simpa using h
      rcases hh with rfl | rfl
      · exact mem_coreOwned_work ctx (step3Helper_mem cfg profile)
      · simp [coreOwned]
  have s5 : (retainedStep5 middle (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.unload).usedQubits ⊆
      (coreOwned ctx).toFinset := by
    change (retainedLoad middle p.unload).usedQubits ⊆ _
    apply (retainedLoad_support middle hm p.unload).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hq ⊢
    rcases hq with (h | h) | rfl
    · exact mem_coreOwned_dataCarry ctx h
    · exact mem_coreOwned_work ctx h
    · simp [coreOwned, ctx]
  simp only [hybridCore, hybridCoreFor, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨s1,s2,s3,core_step4_support middle hm ctx,s5⟩

theorem coreOwned_disjoint_scratch (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) :
    (coreOwned ctx).Disjoint ctx.scratch.ownedQubits := by
  intro q hq hs
  rcases List.mem_cons.mp hq with rfl | hq
  · exact iso.2.2.1 hs
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ctx.hstep4.flag_not_scratch hs
  rcases List.mem_append.mp hq with hd | hw
  · have hd' : q ∈ (ctx.data.grow 1).ownedQubits := by
      simpa only [Gate.ExtReg.ownedQubits_grow] using hd
    exact ctx.hstep4.data_scratch_disjoint hd' hs
  · exact ctx.hstep4.work_scratch_disjoint hw hs

theorem hybridCore_excludes_scratch {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (middle : Middle) (hm : MiddleFootprint middle)
    (p : CorePhases (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (hybridCore cfg profile middle p).usedQubits (configContext cfg).scratch.ownedQubits.toFinset := by
  rw [Finset.disjoint_left]
  intro q hq hs
  exact coreOwned_disjoint_scratch _ iso
    (List.mem_toFinset.mp (hybridCore_support cfg profile middle hm p hq)) (List.mem_toFinset.mp hs)

#print axioms hybridCore_support
#print axioms hybridCore_excludes_scratch

abbrev ScratchFreeBasis (removed : List Nat) :=
  {q : Nat // q ∉ removed} → Bool

abbrev ScratchFreeState (removed : List Nat) := ScratchFreeBasis removed →₀ ℂ

def insertZeroWires (removed : List Nat) (b : ScratchFreeBasis removed) : Model.ModelBasis :=
  fun q => if h : q ∈ removed then false else b ⟨q, h⟩

def eraseWires (removed : List Nat) (b : Model.ModelBasis) : ScratchFreeBasis removed :=
  fun q => b q.val

@[simp] theorem erase_insert_wires (removed : List Nat) (b : ScratchFreeBasis removed) :
    eraseWires removed (insertZeroWires removed b) = b := by
  funext q
  simp [eraseWires, insertZeroWires, q.property]

theorem inserted_wires_zero (removed : List Nat) (b : ScratchFreeBasis removed)
    (q : Nat) (hq : q ∈ removed) : insertZeroWires removed b q = false := by
  simp [insertZeroWires, hq]

theorem insert_erase_wires (removed : List Nat) (b : Model.ModelBasis)
    (hz : ∀ q ∈ removed, b q = false) :
    insertZeroWires removed (eraseWires removed b) = b := by
  funext q
  by_cases hq : q ∈ removed
  · simp [insertZeroWires, hq, hz q hq]
  · simp [insertZeroWires, eraseWires, hq]

/-- Insert zero-valued deleted wires on basis components, preserving the
coefficient of each component of the sparse state. -/
noncomputable def insertZeroState (removed : List Nat) : ScratchFreeState removed →ₗ[ℂ] Model.State :=
  Finsupp.lmapDomain ℂ ℂ (insertZeroWires removed)

noncomputable def eraseStateWires (removed : List Nat) : Model.State →ₗ[ℂ] ScratchFreeState removed :=
  Finsupp.lmapDomain ℂ ℂ (eraseWires removed)

theorem erase_insert_state (removed : List Nat) (ψ : ScratchFreeState removed) :
    eraseStateWires removed (insertZeroState removed ψ) = ψ := by
  rw [← LinearMap.comp_apply, eraseStateWires, insertZeroState, ← Finsupp.lmapDomain_comp]
  have h : eraseWires removed ∘ insertZeroWires removed = id :=
    funext (erase_insert_wires removed)
  rw [h, Finsupp.lmapDomain_id]
  rfl

theorem insert_state_mem (removed : List Nat) (ψ : ScratchFreeState removed) :
    insertZeroState removed ψ ∈ cleanReserveCode Model.qs removed := by
  refine Finsupp.induction ψ ?_ ?_
  · rw [LinearMap.map_zero]
    exact Submodule.zero_mem _
  · intro b c f _ _ ih
    rw [LinearMap.map_add]
    refine Submodule.add_mem _ ?_ ih
    change Finsupp.mapDomain (insertZeroWires removed) (Finsupp.single b c) ∈ _
    rw [Finsupp.mapDomain_single]
    have hk : Model.ket (insertZeroWires removed b) ∈ cleanReserveCode Model.qs removed :=
      Submodule.subset_span ⟨_, inserted_wires_zero removed b, rfl⟩
    simpa [Model.ket] using (cleanReserveCode Model.qs removed).smul_mem c hk

theorem insert_erase_state (removed : List Nat) {ψ : Model.State}
    (hψ : ψ ∈ cleanReserveCode Model.qs removed) :
    insertZeroState removed (eraseStateWires removed ψ) = ψ := by
  let whole := (insertZeroState removed).comp (eraseStateWires removed)
  have h : cleanReserveCode Model.qs removed ≤ LinearMap.eqLocus whole LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    change insertZeroState removed (eraseStateWires removed (Model.ket b)) = Model.ket b
    simp only [insertZeroState, eraseStateWires, Model.ket, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, insert_erase_wires removed b hb]
  exact h hψ

/-- The old clean code is the exact linear image of states on the undeleted
wire indices. This is a mathematical code embedding. -/
noncomputable def scratchCodeEquiv (removed : List Nat) :
    ScratchFreeState removed ≃ₗ[ℂ] cleanReserveCode Model.qs removed :=
  { toFun := fun ψ => ⟨insertZeroState removed ψ, insert_state_mem removed ψ⟩
    invFun := fun ψ => eraseStateWires removed ψ.1
    left_inv := erase_insert_state removed
    right_inv := fun ψ => Subtype.ext (insert_erase_state removed ψ.2)
    map_add' := fun _ _ => Subtype.ext (LinearMap.map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (LinearMap.map_smul _ _ _) }

#print axioms erase_insert_state
#print axioms insert_state_mem
#print axioms insert_erase_state
#print axioms scratchCodeEquiv

private theorem clean_scratch_of_concrete (x data work scratch : ExtReg)
    (hx : x.OwnedDisjoint scratch) {ψ : Model.State}
    (hψ : ShorConcreteCleanState Model.qs x data work scratch hx ψ) :
    ψ ∈ cleanReserveCode Model.qs scratch.ownedQubits := by
  let S := cleanReserveCode Model.qs scratch.ownedQubits
  refine ThreeRegsCleanState.rec' (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) hψ
  intro b h _ _
  apply Submodule.subset_span
  refine ⟨b, ?_, rfl⟩
  intro q hq
  exact (read_zero_iff _ b).mp h q (List.mem_append_right _ hq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem oldCoreOutput_clean_scratch {η : ℝ} (cfg : ModMulConfig η) (L : PhaseProductLowerer)
    (hp : L.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    Model.qs.eval cfg.approxGate ψ ∈ cleanReserveCode Model.qs (configContext cfg).scratch.ownedQubits := by
  let ctx := configContext cfg
  have hf : ctx.flag ∉ (coreControlReg ctx).ownedQubits := by
    change ctx.flag ∉ [ctx.ctrl]
    simpa only [List.mem_singleton] using iso.2.2.2.symm
  have h := PhaseProductLowerer.lowered_CmodMulInPlaceCore_ready_and_clean (qs := Model.qs) L hp
    (coreControlReg ctx) ctx.data ctx.work ctx.scratch ctx.c ctx.N ctx.ctrl ctx.flag
    (coreControl_disjoint ctx _ iso.1) (coreControl_disjoint ctx _ iso.2.1)
    (coreControl_disjoint ctx _ iso.2.2.1) ctx.hworkspace hf cfg.layout
    ctx.hstep4 hw ψ (coreInput_compilerClean iso hψ)
  have hc := clean_scratch_of_concrete _ _ _ _ _ h.2
  change LowerGateClass.evalL (qs := Model.qs) (L.lowerGate ctx.coreGate hw) ψ ∈
    cleanReserveCode Model.qs ctx.scratch.ownedQubits at hc
  rw [PhaseProductLowerer.lowerGate_correctness Model.qs L hp ctx.coreGate hw ψ h.1] at hc
  exact hc

/-- Evaluate on erased coordinates by conjugating the actual compiled circuit
with the zero-slot embedding. The physical footprint check certifies that
the resulting gate can be emitted without those coordinates. -/
noncomputable def evalReducedCore (removed : List Nat) (core : LowGate)
    (ψ : ScratchFreeState removed) : ScratchFreeState removed :=
  eraseStateWires removed (LowerGateClass.evalL (qs := Model.qs) core (insertZeroState removed ψ))


/-- The actual scratch-excluding circuit commutes with the zero-wire embedding
on the original core input code. -/
theorem hybridCore_reduced_intertwines {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (middle : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) middle) (hf : MiddleFootprint middle)
    (p : CorePhases (configContext cfg)) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits)
    (hψ : insertZeroState (configContext cfg).scratch.ownedQubits ψ ∈ coreInputCode (configContext cfg)) :
    let removed := (configContext cfg).scratch.ownedQubits
    let core := hybridCore cfg profile middle p
    Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        Model.qs.eval cfg.approxGate (insertZeroState removed ψ) := by
  refine ⟨hybridCore_excludes_scratch cfg profile middle hf p iso, ?_⟩
  unfold evalReducedCore
  rw [hybridCore_eval cfg profile middle hm p L hp iso hw hψ]
  exact insert_erase_state _ (oldCoreOutput_clean_scratch cfg L hp iso hw hψ)

#print axioms hybridCore_reduced_intertwines

theorem coreOwned_nodup {ctx : ArithmeticContext} (iso : FullControlIsolated ctx) :
    (coreOwned ctx).Nodup := by
  have hd : ctx.data.ownedQubits.Nodup := List.Nodup.append ctx.data.active.nodup
    ctx.data.reserve.nodup ctx.data.active_reserve_disjoint
  have hw : ctx.work.ownedQubits.Nodup := List.Nodup.append ctx.work.active.nodup
    ctx.work.reserve.nodup ctx.work.active_reserve_disjoint
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hd.append hw ctx.hworkspace.2.2⟩⟩
  · simpa only [List.mem_cons, List.mem_append, not_or] using
      (show (ctx.ctrl ≠ ctx.flag) ∧ (ctx.ctrl ∉ ctx.data.ownedQubits) ∧
        (ctx.ctrl ∉ ctx.work.ownedQubits) from ⟨iso.2.2.2, iso.1, iso.2.1⟩)
  · simp only [List.mem_append, not_or]
    refine ⟨?_, ctx.hstep4.flag_not_work⟩
    simpa only [Gate.ExtReg.ownedQubits_grow] using ctx.hstep4.flag_not_data

theorem coreOwned_register_count {ctx : ArithmeticContext} (iso : FullControlIsolated ctx) :
    (coreOwned ctx).toFinset.card = ctx.data.ownedQubits.length + ctx.work.ownedQubits.length + 2 := by
  rw [List.toFinset_card_of_nodup (coreOwned_nodup iso)]
  simp [coreOwned]

theorem old_register_delta {ctx : ArithmeticContext} (iso : FullControlIsolated ctx) :
    (coreOwned ctx ++ ctx.scratch.ownedQubits).toFinset.card =
      (coreOwned ctx).toFinset.card + ctx.scratch.ownedQubits.length := by
  have hs : ctx.scratch.ownedQubits.Nodup := List.Nodup.append ctx.scratch.active.nodup
    ctx.scratch.reserve.nodup ctx.scratch.active_reserve_disjoint
  rw [List.toFinset_card_of_nodup ((coreOwned_nodup iso).append hs
    (coreOwned_disjoint_scratch ctx iso)), List.toFinset_card_of_nodup (coreOwned_nodup iso)]
  exact List.length_append

#print axioms coreOwned_register_count
#print axioms old_register_delta


theorem largestSquareCore_support {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (largestSquareCore cfg profile iso).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset :=
  hybridCore_support cfg profile _ (largestSquareResolver "Core/CT").middle_footprint _

theorem largestSquareCore_reduced {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits)
    (hψ : insertZeroState (configContext cfg).scratch.ownedQubits ψ ∈ coreInputCode (configContext cfg)) :
    let removed := (configContext cfg).scratch.ownedQubits
    let core := largestSquareCore cfg profile iso
    Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        Model.qs.eval cfg.approxGate (insertZeroState removed ψ) :=
  hybridCore_reduced_intertwines cfg profile _
    (largestSquareResolver "Core/CT").middle_exact
    (largestSquareResolver "Core/CT").middle_footprint _ L hp iso hw ψ hψ

#print axioms largestSquareCore_support
#print axioms largestSquareCore_reduced


/-- The deleted allocation includes the original comparator's active
width and every original scratch reserve identity. -/
theorem old_scratch_width (ctx : ArithmeticContext) :
    ctx.scratch.ownedQubits.length =
      2 + max (ctx.data.width + 1 + ctx.work.width)
        (Nat.log2 (ctx.N + 1) + 1 + ctx.work.width) + ctx.scratch.reserve.width := by
  change (ctx.scratch.active.qubits ++ ctx.scratch.reserve.qubits).length = _
  rw [List.length_append]
  change regSize ctx.scratch.active + _ = _
  rw [ctx.hstep4.scratch_width]
  simp [cmpLtNWWidth, regSize, Reg.width, ExtReg.width, dataCarry_qubits]

#print axioms old_scratch_width


theorem old_scratch_width_fitting (ctx : ArithmeticContext) (profile : FactoringProfile ctx) :
    ctx.scratch.ownedQubits.length = 3 + ctx.data.width + ctx.work.width + ctx.scratch.reserve.width := by
  have hN := profile.2
  change ctx.N < 2^ctx.data.width at hN
  have hp : 0 < 2^ctx.data.width := by positivity
  have hl : Nat.log2 (ctx.N + 1) < ctx.data.width + 1 := by
    apply (Nat.log2_lt (by omega : ctx.N + 1 ≠ 0)).mpr
    rw [pow_succ]
    omega
  rw [old_scratch_width, Nat.max_eq_left (by omega)]
  omega

theorem old_scratch_width_2048 (ctx : ArithmeticContext) (profile : FactoringProfile ctx)
    (hd : ctx.data.width = 2048) (hw : ctx.work.width = 2347) (hs : ctx.scratch.reserve.width = 2) :
    ctx.scratch.ownedQubits.length = 4400 := by
  rw [old_scratch_width_fitting ctx profile, hd, hw, hs]

#print axioms old_scratch_width_fitting
#print axioms old_scratch_width_2048

end Hybrid

