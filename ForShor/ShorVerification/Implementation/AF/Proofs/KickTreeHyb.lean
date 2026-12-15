import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeJ5
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCertificate

/-!
# The tree hybrid's kick certificates (#27k; lane K2, by hand)

* `AF.tree_hybrid_coherent_kick P t : KickCert.TreeHybridCoherentKickCorrectStmt P t`;
* `AF.tree_hybrid_measured_kick P t : KickCert.TreeHybridMeasuredKickCorrectStmt P t`.

Workbench statements (`Submission/ShaveKickTreeCert.lean`) verbatim, for every policy and tree, no hypotheses. The
tree twins of `AF.hybrid_coherent_kick` / `AF.hybrid_measured_kick` (`KickCertFinal`): the lowerer-dependent
declarations of `KickHybSkel`, `KickHybNodes` (the node `Prop`s) and `KickHybQ` (P-AF16hq, the corrected `sf17_*`
forms) restated for `ofTreeShaved P t` as in Q20 / `KickTreeJ5` (original name plus `Tq`, original text otherwise),
with the tree's hybrid (`treeHybridRun`, `afTreeCoreAtK`, `afTree{Measured,Coherent}HybridK`, `ShaveCert.afTreeCoreAt`,
`afTree{Measured,Coherent}Hybrid`, `afTreeHybrid_*_correct`) and the tree footprint lemmas `Hybrid.AFP14T`.
Lowerer-free declarations are reused. The four node `Prop`s of `KickHybNodes` that are false as frozen
(`sf_HKPL_{mid,root,core,qftExp}_Stmt`, P-AF16hq) are not twinned; their corrected forms (`sf17_*Tq`) are proved and
discharged inside the two frozen distance nodes, which are twinned verbatim.
-/

-- ===== KickHybSkel.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## N1 -/

/-- N1 `hyb_run_facts`: layout / `Att` / `runState` bookkeeping of `treeHybridRun`. -/
theorem sf_hyb_run_factsTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode) :
    (treeHybridRun P t σ p inst m mode).lay.tFresh = true ∧
    (treeHybridRun P t σ p inst m mode).lay.t = (treeHybridRun P t σ p inst m mode).lay.tIdle ∧
    (∀ q ∈ (treeHybridRun P t σ p inst m mode).lay.cat.qubits ++ (treeHybridRun P t σ p inst m mode).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q) ∧
    layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤
      (treeHybridRun P t σ p inst m mode).lay.tIdle ∧
    LayoutFits (sf_catForm σ) p (treeHybridRun P t σ p inst m mode).lay ∧
    runState Model.qs (treeHybridRun P t σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis)) =
      sf16r2_AttK Model.qs (treeHybridRun P t σ p inst m mode) (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) ∧
    ‖runState Model.qs (treeHybridRun P t σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis))‖ = 1 := by
  have hlay : (treeHybridRun P t σ p inst m mode).lay = runLayout σ p
      (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)) none := rfl
  have hge := sf_runLayout_ge σ p
    (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)) none
  have hfit : LayoutFits (sf_catForm σ) p (treeHybridRun P t σ p inst m mode).lay := by
    rw [hlay]; exact sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet (treeHybridRun P t σ p inst m mode).lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState Model.qs (treeHybridRun P t σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis)) =
      sf16r2_AttK Model.qs (treeHybridRun P t σ p inst m mode)
        (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  refine ⟨?_, ?_, ?_, ?_, hfit, hrun, ?_⟩
  · rw [hlay]; simp [runLayout, KLayout.above]
  · rw [hlay]; simp [runLayout, KLayout.above]
  · rw [hlay]; exact hge.1
  · rw [hlay]; exact hge.2
  · rw [hrun]
    change ‖sf16r2_Att Model.qs (sf_catForm σ) p (treeHybridRun P t σ p inst m mode).lay
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1
    rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
    exact ket_norm_one Model.qs _

/-! ## N2 frame facts -/

/-! ## N3 combinators -/

/-! ## N4 kicked `usingOps` leaf -/

/-! ## N5 -/

/-! ## N6 static layout / footprint / sentinel -/

section LKStatic

set_option autoImplicit false
open Hybrid Hybrid.AFP14T ArithmeticAQFT Shor.QubitCount

theorem lk_afFootTq (P : ShorLoweringPolicy) (ctx : ArithmeticContext) :
    (Hybrid.AFProvider.afProvider (PhaseProductLowerer.ofTreeShaved P t) ctx).Foot ctx
      Hybrid.AFProvider.emptyPools.wires := by
  have hmid := sf_afMiddle_footIn P t
  have hw := sf_emptyPools_wires
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid _ _
  · exact hmid _ _
  · exact hmid _ _
  · exact fun _ => hmid _ _
  · have h := sf_ownedFoot_lowerOps P t (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) ctx.data.active ctx.work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto
  · have h := sf_ownedFoot_lowerOps P t none (step2Coefficient ctx.N ctx.data ctx.work) ctx.work.active (dataCarry ctx)
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.nil_append, List.mem_toFinset, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset]
    tauto
  · have h := sf_ownedFoot_lowerOps P t (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) (dataCarry ctx) ctx.work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto

/-- The printed hybrid core names only the control, the flag and the data and work registers (owned). -/
theorem lk_afCoreAt_footTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl) := by
  intro q hq
  unfold IR.HRSHybrid.ShaveCert.afTreeCoreAt at hq
  dsimp only at hq
  split at hq
  · by_cases h3 : step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl) ∈
        (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl).work.active.qubits
    · have := SiteProvider.coreFor_ownedFoot (lk_afFootTq t P _) (lk_afCorePools _) _ h3
        (LowGate.lowFootprint_subset_ownedFoot _ hq)
      exact List.mem_toFinset.mp this
    · exfalso; apply h3
      have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
        (L := PhaseProductLowerer.ofTreeShaved P t) (inst := inst) (m := m)
      have hN : 1 ≤ inst.N := by have := inst.range; omega
      have hd : 1 ≤ Reference.referenceDataWidth inst := by
        unfold Reference.referenceDataWidth
        exact (Nat.le_log2 (by omega)).mpr (by omega)
      refine Hybrid.getElem!_zero_mem _ ?_
      show 0 < (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
        inst m).work.active.qubits.length
      have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
        inst m).work.active = (PhaseProductLowerer.Reference.allocateReferenceLayout
          (PhaseProductLowerer.ofTreeShaved P t) inst m).work.active.qubits.length := rfl
      omega
  · simp [LowGate.lowFootprint] at hq

theorem lk_coreOwned_casesTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl q : ℕ)
    (h : q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl)) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m
    q = ctrl ∨ q = RL.flag ∨ q ∈ RL.data.ownedQubits ∨ q ∈ RL.work.ownedQubits := by
  simp only [coreOwned, IR.HRSHybrid.refContextL, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem lk_hyb_static_footTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
      inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_casesTq t P inst m c ctrl q (lk_afCoreAt_footTq t P inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem lk_hyb_static_reserveTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
      inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).x.reserve.qubits := by
  intro q hq hr
  have hxo : q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
      inst m).x.ownedQubits := List.mem_append_right _ hr
  rcases lk_coreOwned_casesTq t P inst m c ctrl q (lk_afCoreAt_footTq t P inst m c ctrl q hq) with h | h | h | h
  · subst h
    exact List.disjoint_left.mp (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofTreeShaved P t) inst m).x.active_reserve_disjoint hctrl hr
  · subst h
    exact PhaseProductLowerer.Reference.reference_flag_outside_exponent _ inst m hxo
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint _ inst m) hxo h
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_work_disjoint _ inst m) hxo h

end LKStatic

/-- N6(a): every qubit of the printed core is below `layoutTop`. -/
theorem sf_hyb_static_footTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) :=
  lk_hyb_static_footTq t P inst m c ctrl hctrl

/-- N6(a'): (coherent) the printed core avoids the exponent reserve. -/
theorem sf_hyb_static_reserveTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.reserve.qubits :=
  lk_hyb_static_reserveTq t P inst m c ctrl hctrl

/-! ## N7 -/

/-! ## N8 exponent inverse QFT (uses the assumed J5 node `sf16r2_KTrA_qft`) -/

/-! ## N9 / N10 coherent -/

/-! ## helpers for N10 / N12 -/

section CatInvHelpers

open Readout MeasureClass

/-- The printed coherent circuit lies below `layoutTop`. -/
theorem sf_coh_footTq (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  unfold IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid coherentCircuit at hqm
  simp only [LowGate.lowFootprint, Finset.mem_union] at hqm
  rcases hqm with h | h | h | h
  · unfold hRegLow retainedHadamards at h
    rcases sf_retH_foot _ _ q h with h | h
    · simp [LowGate.lowFootprint] at h
    · exact hx q h
  · exact hd q (sf_initY1Low_foot _ q h)
  · refine sf_lowSteps_foot _ _ _ (fun c hc e q' hq' => ?_) 0 q h
    exact sf_hyb_static_footTq t P hP inst m hK hodd _ c
      (Shor.Readout.coprime_pow_mod _ _ inst.coprime _) hc q' hq'
  · have hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT RL.x) := hq
    have h1 := sf_N7_printed_footprintTq t P (Gate.QFT RL.x) hws
    have h2 : q ∈ (↑((ofTreeShaved P t).lowerGate (Gate.QFT RL.x) hws).lowFootprint : Set ℕ) := by
      exact h
    have h3 := h1 h2
    refine sf_layoutTop_gt RL q (Or.inl ?_)
    simpa [Gate.qubitSupport] using h3

end CatInvHelpers

/-- N10 `hyb_coh_catinv`: printed coherent success is the same from `runState` and from `ket 0`. -/
theorem sf_hyb_coh_catinvTq (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) (T : ℕ → ℕ)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x) :
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      (C := IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq)
      (ψ := runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) =
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      (C := IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq)
      (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  set k := treeHybridRun P t σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hfoot : ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq).lowFootprint, q < layoutTop RL :=
    sf_coh_footTq t P hP inst m hK hodd hq
  have hcatfoot : ∀ q ∈ sf16r2_catSet k.lay, q ∉ (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq).lowFootprint := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 := hfoot q hm
    omega
  have hR : ∀ q ∈ k.lay.cat.qubits, q ∉ RL.x.active.qubits := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 : q < layoutTop RL := sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, hm]))
    omega
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  rw [hrun]
  unfold probability_of_success
  refine Finset.sum_congr rfl (fun o _ => ?_)
  congr 1
  change MeasureClass.probMeas _ o (sf_evalL _ (sf16r2_AttK Model.qs k _)) = _
  rw [sf_AttK_comm k _ hcatfoot]
  exact sf_probMeas_Att _ o _ _ _ hfit hR _ (sf_lowGate_cl_pres _ _ hcatfoot _ hcl0)

/-! ## N11 / N12 measured -/

section MeasHelpers

open Readout

/-- The printed measured circuit lies below `layoutTop`. -/
theorem sf_meas_footTq (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m
    rw [this]; exact List.mem_cons_self ..
  unfold IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid measuredCircuit at hqm
  simp only [MLowGate.lowSupport, Finset.mem_union] at hqm
  rcases hqm with h | h
  · exact hd q (sf_initY1Low_foot _ q h)
  · exact sf_lowRounds_supp _ _ _ (hx _ hctrl)
      (fun j q' hq' => sf_hyb_static_footTq t P hP inst m hK hodd _ _
        (Shor.Readout.coprime_pow_mod _ _ inst.coprime _) hctrl q' hq') _ q h

end MeasHelpers

/-- N12(a): both circuits have `l2 = 1` from `runState`. -/
theorem sf_hyb_meas_l2_oneTq (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afTreeMeasuredHybridK P t σ p inst m).eval
          (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 ∧
    Readout.l2 (Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
          (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  constructor
  · unfold afTreeMeasuredHybridK
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]
  · unfold IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]

/-- N12(b): printed measured success is the same from `runState` and from `ket 0`. -/
theorem sf_hyb_meas_catinvTq (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) (T : ℕ → ℕ) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
        (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) =
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
        (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  set k := treeHybridRun P t σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hfoot : ∀ q ∈ (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).lowSupport, q < layoutTop RL :=
    sf_meas_footTq t P hP inst m hK hodd
  have hcatfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).lowSupport := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 := hfoot q hm
    omega
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hinitcl : ∀ r, AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) r) := by
    intro r
    unfold MState.init
    split_ifs
    · exact hcl0
    · exact CleanClosure.zero
  rw [hrun]
  refine Readout.probability_of_success_M_congr _ _ _ _ _ (fun rec => ?_)
  unfold recordProb
  have e1 := sf_MState_init_Att (sf_catForm k.σ) k.p k.lay
    (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))
  have e2 := sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay
    (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m) hcatfoot
    (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))
  have hcl1 := sf_mlow_cl_pres (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m) (sf16r2_catSet k.lay)
    hcatfoot _ hinitcl rec
  change ‖(IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
      (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay _)) rec‖ ^ 2 = _
  rw [e1, e2]
  dsimp only
  exact congrArg (fun t => t ^ 2) (sf16r2_Att_norm (sf_catForm σ) p k.lay hfit _ hcl1)

section LKhB

open IR.HRSHybrid.ShaveKick

include t in
/-- `sf_HKPL_scaledCT`'s premise `hB` at `B = layoutTop RL`: the hybrid run's idle index, transient, carries and
catalyst all sit at or above the layout's top, for every policy, instance, precision and mode (both readouts share
`treeHybridRun`). -/
theorem lk_hybrid_hBTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (md : KMode) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m
    let k := treeHybridRun P t σ p inst m md
    ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) → layoutTop RL ≤ q := by
  intro RL k q hq
  have h := sf_runLayout_ge σ p (layoutTop RL) none
  rcases hq with h1 | h1 | h1 | h1
  · rw [h1]; exact h.2
  · rw [h1]; show layoutTop RL ≤ (runLayout σ p (layoutTop RL) none).t
    have := h.2; simpa [runLayout, KLayout.above] using this
  · exact h.1 q (List.mem_append_right _ h1)
  · exact h.1 q (List.mem_append_left _ h1)

end LKhB

end SF16

/-! ## N13 / N14 finals -/

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF

end Shor

-- ===== KickHybNodes.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

include t in
/-- N4 `hyb_leaf_using`: a kicked `usingOps` site (fresh transient) on `Att w` is within
`pi * allowance * ‖w‖` of the printed `callChild` gate. -/
abbrev sf_hyb_leaf_using_StmtTq : Prop :=
  ∀  (P : ShorLoweringPolicy) (_hP : P.Admissible) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope) (f : Form) (_hf : k.σ s = some f)
    (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hxz : Disjoint x z)
    (_hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (_hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (_htc : tc = sf16r2_tc k ctrl)
    (_hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (Q : Set ℕ) (_hQ : tc ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (w : Model.qs.State)
    (_hw' : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) w),
    ‖sf_evalL (let g := opsLow (k.real f) (usingOps P t (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g) (sf16r2_AttK Model.qs k w) -
      sf_evalL (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false)) (sf16r2_AttK Model.qs k w)‖ ≤
      Real.pi * ((allowance f k.p (usingOps P t (f.config k.p tc) ctrl phi x z) : ℚ) : ℝ) * ‖w‖

include t in
/-- N9 `hyb_coh_dist`. -/
abbrev sf_hyb_coh_dist_StmtTq : Prop :=
  ∀  (_H3 : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x),
    ‖sf_evalL (afTreeCoherentHybridK P t σ p inst m hq)
        (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      sf_evalL (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq)
        (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afTreeCoherentHybridK P t σ p inst m hq .ledger))

include t in
/-- N11 instantiation: measured kicked-vs-printed distance from `runState`. -/
abbrev sf_hyb_meas_dist_StmtTq : Prop :=
  ∀  (_H3 : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1),
    Readout.l2 (Reference.referenceXWidth inst)
      ((afTreeMeasuredHybridK P t σ p inst m).eval
          (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))) -
        (IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
          (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (afTreeMeasuredHybridK P t σ p inst m .ledger))

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF

end Shor

-- ===== KickHybQ.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section SF17Helpers

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf17_hyb_printed_diagTq (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams) (lay : KLayout)
    (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (b : qs.Basis) (hxz : Disjoint x z)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (hap : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ lay.cat.qubits) :
    LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false))
        (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  have hev := sf_evalL_lowerOpsTq t (qs := qs) P hP ctrl x z hxz hc _ (AF.callChild_okd 0 ctrl phi x z false false)
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false)))
    _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  rw [hev]
  have hx : RegEncoding.toNat x b' = RegEncoding.toNat x b :=
    sf_toNat_congr x b' b (fun q hq => hb' q (hap q (Or.inl hq)))
  have hz : RegEncoding.toNat z b' = RegEncoding.toNat z b :=
    sf_toNat_congr z b' b (fun q hq => hb' q (hap q (Or.inr (Or.inl hq))))
  have hu : ∀ R : Reg, KickForm.valOn R false (fun q => RegEncoding.bit q b) = ((RegEncoding.toNat R b : ℕ) : ℚ) := by
    intro R
    rw [sf_valOn_false, AF.uval_bits_eq_toNat]
    simp
  cases ctrl with
  | none =>
    have e1 : qs.eval (AF.opsGate (callChild 0 none phi x z false false)) (qs.ket b') =
        qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b') := rfl
    rw [e1, AF7aH.A11 qs phi x z hxz b', hx, hz]
    congr 2
    simp only [usingPhase, Option.all_none, ite_true, hu, Angle.toReal]
    push_cast
    ring
  | some c =>
    have hcb : RegEncoding.bit c b' = RegEncoding.bit c b := hb' c (hap c (Or.inr (Or.inr rfl)))
    have e1 : qs.eval (AF.opsGate (callChild 0 (some c) phi x z false false)) (qs.ket b') =
        qs.eval (Gate.CPhaseProdUsingAF c phi x z) (qs.ket b') := rfl
    rw [e1, AF7aH.A11c qs c phi x z hxz (hc c rfl).1 (hc c rfl).2 b', hcb, hx, hz]
    cases hb : RegEncoding.bit c b
    · simp [usingPhase, hb, Angle.toReal]
    · simp only [usingPhase, Option.all_some, hb, ite_true, hu, Angle.toReal]
      congr 2
      push_cast
      ring

end SF17Helpers

theorem sf_hyb_leaf_using_proofTq : sf_hyb_leaf_using_StmtTq t := by
  intro P hP k hmode hF s f hf hfit ctrl phi x z hxz hc hw tc htc hph hap Q hQ w hw'
  have hwin : sf_evalL (let g := opsLow (k.real f) (usingOps P t (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g) =
      sf_evalL (opsLow (k.real f) (usingOps P t (f.config k.p tc) ctrl phi x z)) := by
    show sf_evalL (if ctrl.isSome then k.tWindow _ else _) = _
    split_ifs
    · exact sf_evalL_tWindow k _
    · rfl
  rw [hwin]
  have hreal : k.real f = f.realisation k.p k.lay := by
    cases f <;> simp [KRun.real, Form.realisation, hmode]
  rw [hreal]
  obtain ⟨hr1, hr2, hr3⟩ := sf_N8_relabel_same k.σ k.p k.lay tc f
    (usingOps P t (f.config k.p tc) ctrl phi x z)
  have hAtt : sf16r2_AttK Model.qs k w = sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w := rfl
  rw [hAtt]
  have hO := AF15.sf_ofReg_owned
  have hapq : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ k.lay.cat.qubits := by
    intro q hq
    refine (hap q ?_).1
    rcases hq with hq | hq | hq
    · exact Or.inl (by rw [hO]; exact hq)
    · exact Or.inr (Or.inl (by rw [hO]; exact hq))
    · exact Or.inr (Or.inr (Or.inl hq))
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := hfit
    have hSd : ∀ b : Model.qs.Basis, (∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, RegEncoding.bit q b = false) →
        sf_evalLin (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P t (Form.b3.config k.p tc) ctrl phi x z)) (Model.qs.ket b) =
          sf_evalLin (qs := Model.qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false)) (Model.qs.ket b) := by
      intro b hb
      obtain ⟨-, hK⟩ := AF.site_diag Model.qs P t .b3 k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit3
        (fun h => by cases h) hph hap (hb tc (Or.inl rfl)) (fun q hq => hb q (Or.inr hq))
      obtain ⟨α, hα, hcd⟩ := hK
      have hcd0 : circDist α (usingPhase ctrl phi x z b) = 0 :=
        le_antisymm (by simpa [allowance] using hcd) (abs_nonneg _)
      have hpr := sf17_hyb_printed_diagTq t (qs := Model.qs) P hP .b3 k.p k.lay ctrl phi x z b hxz hc hapq
      have heq := sf_N4_eq_of_circDist_zero _ _ hcd0
      have hα' : LowerGateClass.evalL (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P t (Form.b3.config k.p tc) ctrl phi x z)) (Model.qs.ket b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • Model.qs.ket b := hα
      have hpr' : LowerGateClass.evalL (qs := Model.qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false))
          (Model.qs.ket b) = Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • Model.qs.ket b := hpr
      show LowerGateClass.evalL (qs := Model.qs) _ _ = LowerGateClass.evalL (qs := Model.qs) _ _
      rw [hα', hpr', heq]
    have hsub : {q | q = tc ∨ q ∈ k.lay.car.qubits} ⊆ Q := by
      rintro q (rfl | hq)
      · exact hQ.1
      · exact hQ.2 q hq
    have hS0 : ∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, q ∉ k.lay.cat.qubits := by
      rintro q (rfl | hq)
      · exact (hap q (Or.inr (Or.inr (Or.inr rfl)))).1
      · intro hc
        exact hfit3.2.1 hc hq
    have hag := sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay _ Q hsub hS0 hSd w hw'
    have hag' : LowerGateClass.evalL (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P t (Form.b3.config k.p tc) ctrl phi x z)) (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w) =
        LowerGateClass.evalL (qs := Model.qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false))
          (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w) := hag
    show ‖LowerGateClass.evalL (qs := Model.qs) _ _ - LowerGateClass.evalL (qs := Model.qs) _ _‖ ≤ _
    rw [hag', sub_self, norm_zero]
    simp [allowance]
  · have key : (∀ b : Model.qs.Basis, catState Model.qs (sf_catForm k.σ) k.p k.lay b =
        catState Model.qs (sf_relabel k.σ f) k.p k.lay b) ∧ LayoutFits (sf_catForm k.σ) k.p k.lay := by
      rcases sf_form_cases k.σ s f hf hb3 with ⟨hc, m, hm⟩ | ⟨hc, hm⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, (sf_LayoutFits_b2r_irrel _ _ _ _).1 hfit⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, hfit⟩
    have hph' : ProdHyps ((sf_relabel k.σ f).config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      rw [hr1]; exact hph
    have hmain := sf_diag_error_Att (qs := Model.qs) (sf_catForm k.σ) k.p k.lay key.2
      (sf_evalLin (qs := Model.qs) (opsLow (f.realisation k.p k.lay)
        (usingOps P t (f.config k.p tc) ctrl phi x z)))
      (sf_evalLin (qs := Model.qs) (lowerOps (ofTreeShaved P t) (callChild 0 ctrl phi x z false false)))
      Q (Real.pi * ((allowance f k.p (usingOps P t (f.config k.p tc) ctrl phi x z) : ℚ) : ℝ)) ?_ w hw'
    · exact hmain
    intro b hbS hbc
    obtain ⟨-, hK⟩ := AF.site_diag Model.qs P t (sf_relabel k.σ f) k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit
      (sf_relabel_widths k.σ f _ _ hw) hph' hap (hbS tc hQ.1) (fun q hq => hbS q (hQ.2 q hq))
    obtain ⟨α, hα, hcd⟩ := hK
    have hα' : LowerGateClass.evalL (qs := Model.qs) (opsLow (f.realisation k.p k.lay)
        (usingOps P t (f.config k.p tc) ctrl phi x z)) (catState Model.qs (sf_relabel k.σ f) k.p k.lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState Model.qs (sf_relabel k.σ f) k.p k.lay b := by
      rw [← hr1, ← hr2]; exact hα
    have hcd' : circDist α (usingPhase ctrl phi x z b) ≤
        allowance f k.p (usingOps P t (f.config k.p tc) ctrl phi x z) := by
      rw [← hr3, ← hr1]; exact hcd
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I), Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · show LowerGateClass.evalL (qs := Model.qs) _ _ = _
      rw [key.1 b]; exact hα'
    · show LowerGateClass.evalL (qs := Model.qs) _ _ = _
      rw [key.1 b]
      exact sf17_hyb_printed_diagTq t (qs := Model.qs) P hP _ k.p k.lay ctrl phi x z b hxz hc hapq
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd'

/-- Corrected `sf_HKPL_mid_Stmt` (extra hypothesis `B ≤ sentinel`). -/
abbrev sf17_mid_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (_hBs : B ≤ sentinel) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (x z : Reg) (θ : Angle)
    (_hG : sf17_Good B k s x z) (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (middleK P t (ofTreeShaved P t) k s x z θ) (Hybrid.AFProvider.afMiddle (ofTreeShaved P t) x z θ)
      (middleK P t (ofTreeShaved P t) (k.withMode .ledger) s x z θ)

/-- Corrected `sf_HKPL_root_Stmt` (extra hypotheses `B ≤ sentinel`, `t = tIdle`). -/
abbrev sf17_root_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (_hBs : B ≤ sentinel) (k : KRun)
    (_hT : k.lay.t = k.lay.tIdle) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (_hG : sf17_Good B k s x z) (_hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (rootK P t (ofTreeShaved P t) k s ctrl phi x z)
      (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofTreeShaved P t) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofTreeShaved P t) c phi x z)
      (rootK P t (ofTreeShaved P t) (k.withMode .ledger) s ctrl phi x z)

section Constructs

variable {k : KRun} {Q : Set ℕ} {B : ℕ}

end Constructs

/-! ### Registers of the core context -/

/-! ### `Good` operands -/

theorem sf17_helper_memTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hodd : inst.N % 2 = 1) :
    step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl) ∈
      (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl).work.active.qubits := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofTreeShaved P t) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  refine Hybrid.getElem!_zero_mem _ ?_
  show 0 < (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
    inst m).work.active.qubits.length
  have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
    inst m).work.active = (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofTreeShaved P t) inst m).work.active.qubits.length := rfl
  omega

set_option maxHeartbeats 2000000 in
/-- **N7 core, with the two missing side conditions made explicit**: `Q` at or above `layoutTop`, and the
register widths below `2^20` (the threshold built into `sf17_Good`). -/
theorem sf17_core_auxTq (hmid : sf17_mid_StmtTq t) (hroot : sf17_root_StmtTq t)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits)
    (Q : Set ℕ) (hQ : (treeHybridRun P t σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (treeHybridRun P t σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q) :
    sf_HKPL (treeHybridRun P t σ p inst m .gadget) Q (afTreeCoreAtK P t σ p inst m c ctrl .gadget)
      (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl) (afTreeCoreAtK P t σ p inst m c ctrl .ledger) := by
  obtain ⟨hF, -, -, -, -, -, -⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  have hhB := lk_hybrid_hBTq t P σ p inst m .gadget
  have hsent := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hK).1
  have hcatB : ∀ q ∈ (treeHybridRun P t σ p inst m .gadget).lay.cat.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q :=
    fun q h => hhB q (Or.inr (Or.inr (Or.inr h)))
  have hcarB : ∀ q ∈ (treeHybridRun P t σ p inst m .gadget).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q :=
    fun q h => hhB q (Or.inr (Or.inr (Or.inl h)))
  have htI := hhB _ (Or.inl rfl)
  have ht1 : (treeHybridRun P t σ p inst m .gadget).lay.tIdle ∉ (treeHybridRun P t σ p inst m .gadget).lay.cat.qubits := by
    intro h
    simp [treeHybridRun, runLayout, KLayout.above, Reg.interval] at h
    omega
  have ht2 : (treeHybridRun P t σ p inst m .gadget).lay.tIdle ∉ (treeHybridRun P t σ p inst m .gadget).lay.car.qubits := by
    intro h
    simp [treeHybridRun, runLayout, KLayout.above, Reg.interval] at h
  set B := layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) with hBd
  have hBs : layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ sentinel :=
    le_of_lt hsent
  have hT : (treeHybridRun P t σ p inst m .gadget).lay.t = (treeHybridRun P t σ p inst m .gadget).lay.tIdle :=
    (sf_hyb_run_factsTq t P σ p hσ inst m .gadget).2.1
  have E : sf17_Env (treeHybridRun P t σ p inst m .gadget) Q
      (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)) := by
    refine ⟨?_, hBs⟩
    intro q hq
    rcases hq with hq | hq
    · exact hQB q hq
    · exact hcatB q hq
  have hfit : ∀ s f, (treeHybridRun P t σ p inst m .gadget).σ s = some f →
      LayoutFits (sf_relabel (treeHybridRun P t σ p inst m .gadget).σ f) (treeHybridRun P t σ p inst m .gadget).p
        (treeHybridRun P t σ p inst m .gadget).lay :=
    fun s f hf => sf_N8_layoutFits σ p hσ _ none s f hf
  have mid := fun s x z θ hG => hmid P hP _ hBs (treeHybridRun P t σ p inst m .gadget) rfl hF s (hfit s) Q hQ x z θ hG E.1
  have root := fun s ctrl' phi x z hG hc' => hroot P hP _ hBs (treeHybridRun P t σ p inst m .gadget) hT rfl hF s (hfit s) Q hQ ctrl' phi x z hG hc' E.1
  have good : ∀ s (x z : Reg), Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z →
      sf17_Good (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
        (treeHybridRun P t σ p inst m .gadget) s x z :=
    fun s x z hd hx hz => sf17_good B _ s x z hd hx.1 hz.1 hx.2 hz.2 htI hcatB hcarB ht1 ht2
  have scaled : ∀ s (a : ℤ) (r : Reg), sf17_RegOk B r →
      sf_HKPL (treeHybridRun P t σ p inst m .gadget) Q (scaledCT (middleK P t (ofTreeShaved P t) (treeHybridRun P t σ p inst m .gadget) s) a r)
        (scaledCT (Hybrid.AFProvider.afMiddle (ofTreeShaved P t)) a r)
        (scaledCT (middleK P t (ofTreeShaved P t) ((treeHybridRun P t σ p inst m .gadget).withMode .ledger) s) a r) := by
    intro s a r hr
    refine sf17_HKPL_scaledCT B _ Q s _ _ _ (fun x z θ hG => mid s x z θ hG) a r hr.1 ?_ E.1
    intro x z hx hz hd
    exact good s x z hd ⟨fun q h => hr.1 q (hx q h), lt_of_le_of_lt (sf17_sub_size hx) hr.2⟩
      ⟨fun q h => hr.1 q (hz q h), lt_of_le_of_lt (sf17_sub_size hz) hr.2⟩
  have hxd := PhaseProductLowerer.Reference.reference_exponent_data_disjoint (ofTreeShaved P t) inst m
  have hxw := PhaseProductLowerer.Reference.reference_exponent_work_disjoint (ofTreeShaved P t) inst m
  have hcB : ctrl < B := sf_layoutTop_gt _ ctrl (Or.inl (List.mem_append_left _ hctrl))
  have hcd : ctrl ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.ownedQubits :=
    fun h => hxd (List.mem_append_left _ hctrl) h
  have hcw : ctrl ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work.ownedQubits :=
    fun h => hxw (List.mem_append_left _ hctrl) h
  have hO0 := sf_hyb_static_footTq t P hP inst m hK hodd c ctrl hc hctrl
  unfold afTreeCoreAtK IR.HRSHybrid.ShaveCert.afTreeCoreAt at hO0 ⊢
  dsimp only at hO0 ⊢
  by_cases hs : step3Helper (refContextL (ofTreeShaved P t) inst m c ctrl) ∉
        ((refContextL (ofTreeShaved P t) inst m c ctrl).data.grow 1).active.qubits ∧
      (refContextL (ofTreeShaved P t) inst m c ctrl).flag ∉
        ((refContextL (ofTreeShaved P t) inst m c ctrl).data.grow 1).active.qubits ∧
      step3Helper (refContextL (ofTreeShaved P t) inst m c ctrl) ≠ (refContextL (ofTreeShaved P t) inst m c ctrl).flag
  swap
  · simp only [dite_eq_right hs]
    exact sf17_shared E (by intro q hq; simp [LowGate.lowFootprint] at hq)
  simp only [dite_eq_left hs] at hO0 ⊢
  have hh := sf17_helper_memTq t P inst m c ctrl hodd
  have hdw := (refContextL (ofTreeShaved P t) inst m c ctrl).hworkspace.2.2
  have hdB : ∀ q ∈ (refContextL (ofTreeShaved P t) inst m c ctrl).data.ownedQubits, q < B :=
    fun q h => sf_layoutTop_gt _ q (Or.inr (Or.inl h))
  have hwB : ∀ q ∈ (refContextL (ofTreeShaved P t) inst m c ctrl).work.ownedQubits, q < B :=
    fun q h => sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨hx21, hd21, hw23, -⟩ := sf_ref_widths inst m hK
  have hbig : (2:ℕ) ^ 23 + 4 < bigMstar := by unfold bigMstar; norm_num
  have hsd : regSize (refContextL (ofTreeShaved P t) inst m c ctrl).data.active + 2 < bigMstar := by
    have : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.active
        < 2 ^ 21 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]; exact hd21
    have h2 : (2:ℕ) ^ 21 < 2 ^ 23 := by norm_num
    show regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.active + 2 < bigMstar
    omega
  have hsw : regSize (refContextL (ofTreeShaved P t) inst m c ctrl).work.active < bigMstar := by
    have : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work.active
        < 2 ^ 23 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]; exact hw23
    show regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work.active < bigMstar
    omega
  obtain ⟨rD, rW, rC, rWide, rAcc, rLow, rHigh⟩ := sf17_regs hdB hwB hsd hsw hh ⟨hs.1, hs.2.1, hs.2.2⟩
  set ctx := refContextL (ofTreeShaved P t) inst m c ctrl with hctxd
  have hfB : ctx.flag < B := sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hdA : ∀ q ∈ ctx.data.active.qubits, q ∈ ctx.data.ownedQubits := fun q h => List.mem_append_left _ h
  have hwA : ∀ q ∈ ctx.work.active.qubits, q ∈ ctx.work.ownedQubits := fun q h => List.mem_append_left _ h
  have hDis : ∀ {a b : List ℕ}, (∀ q ∈ a, q ∈ ctx.data.ownedQubits) → (∀ q ∈ b, q ∈ ctx.work.ownedQubits) →
      a.Disjoint b := fun ha hb q hqa hqb => hdw (ha q hqa) (hb q hqb)
  have dDW : Shor.Disjoint ctx.data.active ctx.work.active := hDis hdA hwA
  have dCW : Shor.Disjoint (ctx.data.grow 1).active ctx.work.active := hDis (fun q h => sf17_grow_sub _ h) hwA
  have dWC : Shor.Disjoint ctx.work.active (ctx.data.grow 1).active := fun q h1 h2 => dCW h2 h1
  have rF : sf17_RegOk B (qubitReg ctx.flag) := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq; subst hq; exact hfB
    · simp [qubitReg, Reg.singleton, regSize, Reg.width, bigMstar]
  have dFC : Shor.Disjoint (qubitReg ctx.flag) (ctx.data.grow 1).active := by
    intro q hq hq'
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    subst hq; exact hs.2.1 hq'
  have hc1 : ∀ (x z : Reg), (∀ q ∈ x.qubits, q ∈ ctx.data.ownedQubits) → (∀ q ∈ z.qubits, q ∈ ctx.work.ownedQubits) →
      sf17_RegOk B x → sf17_RegOk B z → ∀ c', some ctx.ctrl = some c' → c' ∉ x.qubits ∧ c' ∉ z.qubits ∧ c' < B := by
    intro x z hx hz _ _ c' h
    cases h
    exact ⟨fun h => hcd (hx _ h), fun h => hcw (hz _ h), hcB⟩
  refine sf17_coreFor E (scaled .qftWork 1 _ rW)
    (root .step1 (some ctx.ctrl) _ _ _ (good .step1 _ _ dDW rD rW) (hc1 _ _ hdA hwA rD rW))
    (scaled .qftData 1 _ rC)
    (root .step2 none _ _ _ (good .step2 _ _ dWC rW rC) (by intro c' h; cases h))
    (scaled .qftComparator 1 _ rWide) (scaled .qftComparator 1 _ rC)
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ dFC rF rC))
    (scaled .qftComparator 1 _ rAcc) (scaled .qftComparator _ _ rLow) (scaled .qftComparator 1 _ rLow)
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ (Hybrid.Layout.high_accum _) rHigh rAcc))
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ (Hybrid.Layout.low_accum _) rLow rAcc))
    (scaled .qftWork 1 _ rW)
    (root .step5 (some ctx.ctrl) _ _ _ (good .step5 _ _ dCW rC rW)
      (hc1 _ _ (fun q h => sf17_grow_sub _ h) hwA rC rW))
    hO0

/-- `sf_HKPL_core_Stmt` with the two side conditions it needs: `Q` at or above `layoutTop` (else `Q = univ`
makes the footprint conjunct false), and register widths below `2^20` (the threshold inside `sf17_Good`). -/
abbrev sf17_core2_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (treeHybridRun P t σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (treeHybridRun P t σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q),
    sf_HKPL (treeHybridRun P t σ p inst m .gadget) Q (afTreeCoreAtK P t σ p inst m c ctrl .gadget)
      (IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m c ctrl) (afTreeCoreAtK P t σ p inst m c ctrl .ledger)

theorem sf17_core2_ofTq (hmid : sf17_mid_StmtTq t) (hroot : sf17_root_StmtTq t) : sf17_core2_StmtTq t :=
  fun P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB =>
    sf17_core_auxTq t hmid hroot P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB

open Hybrid.AFP14T in
theorem sf17_printed_footTq (P : ShorLoweringPolicy) (ctrl : Option ℕ) (a : Angle) (x z : Reg) :
    ∀ q ∈ (AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl a x z false false)).lowFootprint,
      q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q := by
  intro q hq
  have h := sf_ownedFoot_lowerOps P t ctrl a x z
  have e := sf_ownedFoot_of_primOnly _ (sf_prim_lowerOps P t (AF.callChild 0 ctrl a x z false false))
  rw [e.2, ← e.1] at hq
  have := h hq
  simp only [AF7aH.cl, List.mem_toFinset, List.mem_append] at this
  cases ctrl with
  | none => simpa using this
  | some c =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  

/-- The printed gate's footprint avoids `Q ∪ cat` when its qubits are below `B`. -/
theorem sf17_printed_avoidTq (P : ShorLoweringPolicy) (B : ℕ) (k : KRun) (Q : Set ℕ)
    (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (ctrl : Option ℕ) (a : Angle) (x z : Reg)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B) (hc : ∀ c, ctrl = some c → c < B) :
    ∀ q ∈ (AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl a x z false false)).lowFootprint,
      q < B := by
  intro q hq
  rcases sf17_printed_footTq t P ctrl a x z q hq with h | h | h
  · exact hx q h
  · exact hz q h
  · subst h; exact hc _ rfl

theorem sf17_printed_HKPLTq (P : ShorLoweringPolicy) (B : ℕ) (k : KRun) (Q : Set ℕ)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (hBs : B ≤ sentinel) (ctrl : Option ℕ) (a : Angle) (x z : Reg)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B) (hc : ∀ c, ctrl = some c → c < B)
    (Lg : LowGate) (hL : Lg = AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl a x z false false)) :
    sf_HKPL k Q (AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl a x z false false))
      (AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl a x z false false)) Lg := by
  have hlt := sf17_printed_avoidTq t P B k Q hB ctrl a x z hx hz hc
  refine sf_HKPL_of_eq k Q _ _ ?_ ?_
  · rw [hL]
    refine sf16r2_ledger_eq_zero _ fun h => ?_
    have := hlt _ h
    omega
  · intro q hq h
    have := hlt q h
    have := hB q hq
    omega

theorem sf17_some_HKPLTq (hleaf : sf_hyb_leaf_using_StmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (k : KRun) (hmode : k.mode = .gadget) (hF : k.lay.tFresh = true) (s : KScope) (f : Form)
    (hf : k.σ s = some f) (hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (_hBs : B ≤ sentinel)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (hxz : Disjoint x z)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (htc : tc = sf16r2_tc k ctrl)
    (hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hQ : tc ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (Kg Lg : LowGate)
    (hK : Kg = (let g := opsLow (k.real f) (usingOps P t (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g))
    (hL : Lg = (let g := opsLow ((k.withMode .ledger).real f) (usingOps P t (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then (k.withMode .ledger).tWindow g else g)) :
    sf_HKPL k Q Kg (AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl phi x z false false)) Lg := by
  have hlt := sf17_printed_avoidTq t P B k Q hB ctrl phi x z hx hz (fun c h => (hc c h).2.2)
  refine ⟨fun q hq h => ?_, fun w hw' => ?_⟩
  · have := hlt q h
    have := hB q hq
    omega
  · have h := hleaf P hP k hmode hF s f hf hfit ctrl phi x z hxz (fun c h => ⟨(hc c h).1, (hc c h).2.1⟩)
      hw tc htc hph hap Q hQ w hw'
    rw [hK, hL, sf17_ledger_site]
    exact h

/-- `sf_HKPL_mid_Stmt` with the extra hypothesis `B ≤ sentinel` (needed: without it the `σ s = none` case can
have nonzero printed ledger). -/
theorem sf17_HKPL_mid_ofTq (hleaf : sf_hyb_leaf_using_StmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (hBs : B ≤ sentinel) (k : KRun) (hmode : k.mode = .gadget)
    (hF : k.lay.tFresh = true) (s : KScope)
    (hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (x z : Reg) (θ : Angle)
    (hG : sf17_Good B k s x z) (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (middleK P t (ofTreeShaved P t) k s x z θ) (Hybrid.AFProvider.afMiddle (ofTreeShaved P t) x z θ)
      (middleK P t (ofTreeShaved P t) (k.withMode .ledger) s x z θ) := by
  obtain ⟨hxz, hx, hz, hG⟩ := hG
  have hnone : ∀ c : ℕ, (none : Option ℕ) = some c → c < B := fun c h => by cases h
  have hAM : Hybrid.AFProvider.afMiddle (ofTreeShaved P t) x z θ =
      AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 none θ x z false false) := rfl
  rw [hAM]
  cases hs : k.σ s with
  | none =>
    have e1 : middleK P t (ofTreeShaved P t) k s x z θ =
        AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 none θ x z false false) := by
      simp [middleK, hs, hAM]
    have e2 : middleK P t (ofTreeShaved P t) (k.withMode .ledger) s x z θ =
        AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 none θ x z false false) := by
      simp [middleK, KRun.withMode, hs, hAM]
    rw [e1]
    exact sf17_printed_HKPLTq t P B k Q hB hBs none θ x z hx hz hnone _ e2
  | some f =>
    obtain ⟨hw, hph, hap⟩ := hG f hs
    have e1 : middleK P t (ofTreeShaved P t) k s x z θ =
        (let g := opsLow (k.real f) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z)
          if (none : Option ℕ).isSome then k.tWindow g else g) := by
      simp [middleK, hs]
    have e2 : middleK P t (ofTreeShaved P t) (k.withMode .ledger) s x z θ =
        (let g := opsLow ((k.withMode .ledger).real f) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z)
          if (none : Option ℕ).isSome then (k.withMode .ledger).tWindow g else g) := by
      simp [middleK, KRun.withMode, hs]
    exact sf17_some_HKPLTq t hleaf P hP B k hmode hF s f hs (hfit f hs) Q hB hBs none θ x z hxz hx hz
      (fun c h => by cases h) hw k.lay.tIdle (by simp [sf16r2_tc]) hph hap hQ _ _ e1 e2

/-- `sf_HKPL_root_Stmt` with the extra hypotheses `B ≤ sentinel` and `k.lay.t = k.lay.tIdle`
(the latter only matters for `ctrl = some _`). -/
theorem sf17_HKPL_root_ofTq (hleaf : sf_hyb_leaf_using_StmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (hBs : B ≤ sentinel) (k : KRun) (hT : k.lay.t = k.lay.tIdle) (hmode : k.mode = .gadget)
    (hF : k.lay.tFresh = true) (s : KScope)
    (hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hG : sf17_Good B k s x z) (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (rootK P t (ofTreeShaved P t) k s ctrl phi x z)
      (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofTreeShaved P t) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofTreeShaved P t) c phi x z)
      (rootK P t (ofTreeShaved P t) (k.withMode .ledger) s ctrl phi x z) := by
  obtain ⟨hxz, hx, hz, hG⟩ := hG
  have hPr : (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofTreeShaved P t) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofTreeShaved P t) c phi x z) =
      AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl phi x z false false) := by
    cases ctrl <;> rfl
  rw [hPr]
  have htc : sf16r2_tc k ctrl = k.lay.tIdle := by
    simp only [sf16r2_tc, hT, ite_self]
  cases hs : k.σ s with
  | none =>
    have e1 : rootK P t (ofTreeShaved P t) k s ctrl phi x z =
        AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl phi x z false false) := by
      rw [← hPr]; simp only [rootK, hs]; cases ctrl <;> rfl
    have e2 : rootK P t (ofTreeShaved P t) (k.withMode .ledger) s ctrl phi x z =
        AF.lowerOps (ofTreeShaved P t) (AF.callChild 0 ctrl phi x z false false) := by
      rw [← hPr]; simp only [rootK, KRun.withMode, hs]; cases ctrl <;> rfl
    rw [e1]
    exact sf17_printed_HKPLTq t P B k Q hB hBs ctrl phi x z hx hz (fun c h => (hc c h).2.2) _ e2
  | some f =>
    obtain ⟨hw, hph, hap⟩ := hG f hs
    have e1 : rootK P t (ofTreeShaved P t) k s ctrl phi x z =
        (let g := opsLow (k.real f) (usingOps P t (f.config k.p k.lay.tIdle) ctrl phi x z)
          if ctrl.isSome then k.tWindow g else g) := by
      simp only [rootK, hs, hT]; cases ctrl <;> simp
    have e2 : rootK P t (ofTreeShaved P t) (k.withMode .ledger) s ctrl phi x z =
        (let g := opsLow ((k.withMode .ledger).real f) (usingOps P t (f.config k.p k.lay.tIdle) ctrl phi x z)
          if ctrl.isSome then (k.withMode .ledger).tWindow g else g) := by
      simp only [rootK, KRun.withMode, hs, hT]; cases ctrl <;> simp
    have hph' : ProdHyps (f.config k.p k.lay.tIdle) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      obtain ⟨h1, -, h3, h4⟩ := hph
      refine ⟨h1, ?_, h3, h4⟩
      intro c hcc
      have hcB := hc c hcc
      refine ⟨?_, ?_, ?_⟩
      · simpa [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] using hcB.1
      · simpa [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] using hcB.2.1
      · have := hB k.lay.tIdle (Or.inl hQ.1)
        show c ≠ k.lay.tIdle
        omega
    have hap' : ApartT k.lay k.lay.tIdle ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      intro q hq
      rcases hq with hq | hq | hq | hq
      · exact hap q (Or.inl hq)
      · exact hap q (Or.inr (Or.inl hq))
      · have hcB := hc q hq
        constructor
        · intro hh
          have := hB q (Or.inr hh)
          omega
        · intro hh
          have := hB q (Or.inl (hQ.2 q hh))
          omega
      · exact hap q (Or.inr (Or.inr (Or.inr hq)))
    exact sf17_some_HKPLTq t hleaf P hP B k hmode hF s f hs (hfit f hs) Q hB hBs ctrl phi x z hxz hx hz hc hw
      k.lay.tIdle htc.symm hph' hap' hQ _ _ e1 e2

open AFP12 in
theorem sf17_qft_HBTq (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x)
    (T : Set ℕ)
    (hT : (treeHybridRun P t σ p inst m .gadget).lay.tIdle ∈ T ∧
      (∀ q ∈ (treeHybridRun P t σ p inst m .gadget).lay.car.qubits, q ∈ T) ∧
      (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.reserve.qubits,
        q ∈ T))
    (hr : ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits,
      q ∉ T) :
    sf17_HB (treeHybridRun P t σ p inst m .gadget) T
      (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) (treeHybridRun P t σ p inst m .gadget) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x hq))
      (LowGate.adj ((ofTreeShaved P t).lowerQFT
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x hq))
      (epsOf p (ledgerUnits (LowGate.adj (lowerQFTK P t (ofTreeShaved P t)
        (treeHybridRun P t σ p inst m .ledger) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x hq)))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  set k := treeHybridRun P t σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT RL.x) := hq
  have hxo : ∀ q ∈ RL.x.ownedQubits, q < layoutTop RL := fun q h => sf_layoutTop_gt RL q (Or.inl h)
  have hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL := by
    intro q hq'
    exact hxo q (by simpa [Gate.qubitSupport] using hq')
  have hsent : sentinel ∉ (sf_printedTq t P (Gate.QFT RL.x) hws).lowFootprint := fun h => by
    have h1 := hsq _ (sf_printed_foot_subTq t P _ hws sentinel h)
    have h2 : layoutTop RL < sentinel := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hK).1
    omega
  have hW : regSize RL.x.active < bigMstar := (sf_N8_widthsTq t P inst m hK).1.1
  let cls : Classifier := ⟨fun _ _ _ => none, fun _ => some .qftExponent, fun _ _ _ => none⟩
  have hQ : sf16r2_KTrATq Model.qs P t k 1 cls T (Gate.QFT RL.x) hws
      (sf_budgetTq P t k 1 cls (Gate.QFT RL.x) hws) := by
    cases hf : σ .qftExponent with
    | none =>
      have u := sf16r2_KTrA_qft_unkicked_proofTq (qs := Model.qs) P t k cls T RL.x hws
        (fun s h => by cases h; exact hf) hsent
      rw [u.2]; exact u.1
    | some f =>
      refine hqft (qs := Model.qs) P hP t k cls rfl T RL.x hws .qftExponent rfl f hf
        (sf_N8_layoutFits σ p hσ _ _ _ f hf) hW ?_ ⟨hT.2.2, hT.2.1, hT.1⟩ hr
      intro q hq'
      have hl := hxo q hq'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := hcat q (List.mem_append_left _ h); omega
      · have := hcat q (List.mem_append_right _ h); omega
      · omega
  have hdX : ∀ q ∈ RL.x.active.qubits, q ∉ T ∪ sf16r2_catSet k.lay := by
    intro q hq' hA
    rcases hA with hA | hA
    · exact hr q hq' hA
    · have := hcat q (List.mem_append_left _ hA)
      have := hxo q (List.mem_append_left _ hq')
      omega
  have pq : sf_Pres Model.qs (T ∪ sf16r2_catSet k.lay) (Gate.QFT RL.x) :=
    sf_pres_of_write trivial (Set.disjoint_left.2 fun q hqA hq' => hdX q hq' hqA)
  have hws' : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj (Gate.QFT RL.x)) := hws
  have tr : sf_Tr Model.qs (ofTreeShaved P t) (T ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT RL.x))
      (AF.fullBoardAF 1 (Gate.adj (Gate.QFT RL.x))) hws'
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws') :=
    AFP12T.sf_Tr_fba_fix (G := Gate.adj (Gate.QFT RL.x)) rfl hws'
  have hKadj := sf16r2_KTrA_adjTq (qs := Model.qs) P hP t k 1 cls T T (Gate.QFT RL.x) hws _ hQ
    (fun q hq' h => by have := hsq q h; have := hcat q (List.mem_append_left _ hq'); omega)
    (fun w hCl hc => by
      obtain ⟨e, l, cl⟩ := sf_hopTq t hP subset_rfl tr (sf_pres_adj pq) hCl hc
      exact ⟨by rw [e]; exact cl, by rw [e]; exact hc⟩)
  intro w hw
  have hc : (ofTreeShaved P t).GateWorkspaceCleanState Model.qs (Gate.adj (Gate.QFT RL.x)) hws w := by
    show QFTWorkspaceCleanState Model.qs ((ofTreeShaved P t).qftXWork RL.x) ((ofTreeShaved P t).qftZWork RL.x)
      (Model.qs.eval (Gate.adj (Gate.QFT RL.x)) w)
    have hcl := AFP12.sf_pres_cl (sf_pres_adj pq) hw
    refine AFP12.sf_cl_mono (qs := Model.qs) (fun b hb => ?_) hcl
    have hz : ∀ R : Reg, (∀ q ∈ R.qubits, q ∈ RL.x.reserve.qubits) → FreshZero R b :=
      fun R hR => AFP12.sf_freshZero_of_bits R b (fun q hq' => hb q (Or.inl (hT.2.2 q (hR q hq'))))
    exact ⟨hz _ (fun _ h => List.mem_of_mem_take h),
      hz _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
  exact hKadj w hw hc

theorem sf_hyb_coh_dist_of2Tq (hcore : sf17_core2_StmtTq t) : sf_hyb_coh_dist_StmtTq t := by
  intro H3 P hP σ p hσ inst m hK hodd hq
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  set k := treeHybridRun P t σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hresTop : ∀ q ∈ RL.x.reserve.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (List.mem_append_right _ h))
  have hB : ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) →
      layoutTop RL ≤ q := lk_hybrid_hBTq t P σ p inst m .gadget
  -- the clean set
  set T : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits ∨ q ∈ RL.x.reserve.qubits} with hTdef
  have hT : k.lay.tIdle ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ (∀ q ∈ RL.x.reserve.qubits, q ∈ T) :=
    ⟨Or.inl rfl, fun q hq => Or.inr (Or.inl hq), fun q hq => Or.inr (Or.inr hq)⟩
  -- a gate below layoutTop avoiding the reserve avoids T ∪ cat
  have hnoT : ∀ g : LowGate, (∀ q ∈ g.lowFootprint, q < layoutTop RL) →
      (∀ q ∈ g.lowFootprint, q ∉ RL.x.reserve.qubits) →
      ∀ q ∈ T ∪ sf16r2_catSet k.lay, q ∉ g.lowFootprint := by
    intro g h1 h2 q hq hm
    rcases hq with (h | h | h) | h
    · have := hB q (Or.inl h); have := h1 q hm; omega
    · have := hB q (Or.inr (Or.inr (Or.inl h))); have := h1 q hm; omega
    · exact h2 q hm h
    · have := hB q (Or.inr (Or.inr (Or.inr h))); have := h1 q hm; omega
  have hxres : ∀ q ∈ RL.x.active.qubits, q ∉ RL.x.reserve.qubits := fun q h1 h2 =>
    List.disjoint_left.mp RL.x.active_reserve_disjoint h1 h2
  have hyres : ∀ q ∈ RL.data.active.qubits, q ∉ RL.x.reserve.qubits := fun q h1 h2 =>
    List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint
      (ofTreeShaved P t) inst m) (List.mem_append_right _ h2) (List.mem_append_left _ h1)
  -- shell
  have hshell1 : sf_HKPL k T (hRegLow RL.x.active) (hRegLow RL.x.active) (hRegLow RL.x.active) := by
    refine sf_HKPL_of_eq k T _ _ (sf17_ledger_hRegLow _) (hnoT _ ?_ ?_)
    · intro q hq'
      unfold hRegLow retainedHadamards at hq'
      rcases sf_retH_foot _ _ q hq' with h | h
      · simp [LowGate.lowFootprint] at h
      · exact hx q h
    · intro q hq'
      unfold hRegLow retainedHadamards at hq'
      rcases sf_retH_foot _ _ q hq' with h | h
      · simp [LowGate.lowFootprint] at h
      · exact hxres q h
  have hshell2 : sf_HKPL k T (initY1Low RL.data.active) (initY1Low RL.data.active) (initY1Low RL.data.active) :=
    sf_HKPL_of_eq k T _ _ (sf17_ledger_initY1 _)
      (hnoT _ (fun q h => hd q (sf_initY1Low_foot _ q h)) (fun q h => hyres q (sf_initY1Low_foot _ q h)))
  set Q0 : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits} with hQ0def
  have hQ0B : ∀ q ∈ Q0, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with h | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
  have hQ0T : Q0 ⊆ T := fun q hq => by
    rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hcop : ∀ e, Nat.Coprime (inst.a ^ (2 ^ e) % inst.N) inst.N := fun e =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hsteps := sf17_lowSteps k T
    (fun e q => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .gadget)
    (fun e q => IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun e q => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .ledger) RL.x.active.qubits
    (fun c hc e => sf17_HKPL_upgrade k Q0 T _ _ _
      (hcore P hP σ p hσ inst m hK hodd _ c (hcop e) hc Q0 ⟨Or.inl rfl, fun q hq => Or.inr hq⟩ hQ0B)
      hQ0T (fun q hq hq0 hm => by
        rcases hq with h | h | h
        · exact hq0 (Or.inl h)
        · exact hq0 (Or.inr h)
        · exact sf_hyb_static_reserveTq t P hP inst m hK hodd _ c (hcop e) hc q hm h)) 0
  have hQ := sf17_qft_HBTq t H3 P hP σ p hσ inst m hK hq T hT (fun q h hT' => by
    rcases hT' with h' | h' | h'
    · have := htop; have := hx q h; omega
    · have := hcat q (List.mem_append_right _ h'); have := hx q h; omega
    · exact hxres q h h')
  have key := sf17_HB_seq k T _ _ _ _ _ _ hshell1
    (sf17_HB_seq k T _ _ _ _ _ _ hshell2 (sf17_HB_seq k T _ _ _ _ _ _ hsteps hQ))
  have hcl0 : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have key0 := key _ hcl0
  rw [ket_norm_one Model.qs _, mul_one] at key0
  rw [hrun]
  unfold afTreeCoherentHybridK IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid coherentCircuit
  dsimp only
  refine key0.trans (le_of_eq ?_)
  have hkp : k.p = p := rfl
  simp only [hkp, ledgerUnits, sf17_ledger_hRegLow, sf17_ledger_initY1, epsOf]
  push_cast
  ring

theorem sf_hyb_meas_dist_of2Tq (hcore : sf17_core2_StmtTq t) : sf_hyb_meas_dist_StmtTq t := by
  intro _H3 P hP σ p hσ inst m hK hodd
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  set k := treeHybridRun P t σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m with hctrl_def
  set rounds := Reference.referenceXWidth inst with hrounds
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : ctrl ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m
    rw [this]; exact List.mem_cons_self ..
  have hB := lk_hybrid_hBTq t P σ p inst m .gadget
  -- the clean set
  set Qm : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits} with hQm
  have hQ : k.lay.tIdle ∈ Qm ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Qm :=
    ⟨Or.inl rfl, fun q hq => Or.inr hq⟩
  have hQB : ∀ q ∈ Qm, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with h | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
  have hQtop : ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with (h | h) | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
    · exact hB q (Or.inr (Or.inr (Or.inr h)))
  have hcore' := hcore P hP σ p hσ inst m hK hodd
  let Kf : ℕ → LowGate := fun j => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .gadget
  let Lf : ℕ → LowGate := fun j => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .ledger
  let Pf : ℕ → LowGate := fun j => IR.HRSHybrid.ShaveCert.afTreeCoreAt P t inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl
  have hcop : ∀ j, Nat.Coprime (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) inst.N := fun j =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hPfoot : ∀ j, ∀ q ∈ (Pf j).lowFootprint, q < layoutTop RL := fun j q hq =>
    sf_hyb_static_footTq t P hP inst m hK hodd _ _ (hcop j) hctrl q hq
  have hcl_nofoot : ∀ g : LowGate, (∀ q ∈ g.lowFootprint, q < layoutTop RL) →
      ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, q ∉ g.lowFootprint := by
    intro g hg q hq hm
    have := hQtop q hq
    have := hg q hm
    omega
  have hlowsupp : ∀ j, ∀ q ∈ (lowRounds Pf ctrl j).lowSupport, q < layoutTop RL :=
    fun j => sf_lowRounds_supp Pf ctrl _ (hx _ hctrl) hPfoot j
  have hlow_nofoot : ∀ j, ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, q ∉ (lowRounds Pf ctrl j).lowSupport := by
    intro j q hq hm
    have := hQtop q hq
    have := hlowsupp j q hm
    omega
  have hcatfoot : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (lowRounds Pf ctrl j).lowSupport := by
    intro j q hq
    exact hlow_nofoot j q (Or.inr hq)
  have hHfoot : ∀ q ∈ (LowGate.H ctrl).lowFootprint, q < layoutTop RL := by
    intro q hq
    simp only [LowGate.lowFootprint, Finset.mem_singleton] at hq
    rw [hq]; exact hx _ hctrl
  have hYfoot : ∀ q ∈ (initY1Low RL.data.active).lowFootprint, q < layoutTop RL := fun q hq =>
    hd q (sf_initY1Low_foot _ q hq)
  have hcl0 : ∀ Q : Set ℕ, AFP12.sf_Cl Model.qs Q (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    fun Q => CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  set w0 := sf_evalL (initY1Low RL.data.active) (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) with hw0
  have hcw0 : AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w0 :=
    sf_lowGate_cl_pres _ _ (hcl_nofoot _ hYfoot) _ (hcl0 _)
  have hcatY : ∀ q ∈ sf16r2_catSet k.lay, q ∉ (initY1Low RL.data.active).lowFootprint :=
    fun q hq => hcl_nofoot _ hYfoot q (Or.inr hq)
  set ψ0 := Model.qs.eval (initY1 RL.data.active)
    (runState Model.qs k (RegEncoding.zero (Basis := Model.qs.Basis))) with hψ0def
  have hψ0 : ψ0 = sf16r2_AttK Model.qs k w0 := by
    rw [hψ0def, ← evalL_initY1Low]
    change sf_evalL _ (runState Model.qs k _) = _
    rw [hrun, sf_AttK_comm k _ hcatY]
  have hnorm_att : ∀ w, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w → ‖sf16r2_AttK Model.qs k w‖ = ‖w‖ :=
    fun w hw => sf16r2_Att_norm _ _ _ hfit w
      (sf_zero_cl _ _ (fun q hq => sf_cl_proj_zero _ hw (Or.inr hq)))
  let Inv : Model.qs.State → Prop := fun φ =>
    ∃ w, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w ∧ φ = sf16r2_AttK Model.qs k w
  have hK' : ∀ j < rounds, ∀ φ, Inv φ →
      ‖sf_evalL (Kf j) φ - sf_evalL (Pf j) φ‖ ≤ epsOf p (ledgerUnits (Lf j)) * ‖φ‖ := by
    rintro j hj φ ⟨w, hw, rfl⟩
    rw [hnorm_att w hw]
    exact (hcore' _ ctrl (hcop j) hctrl Qm hQ hQB).2 w hw
  have hInv' : ∀ j < rounds, ∀ r,
      Inv (sf_evalL (LowGate.H ctrl) (((lowRounds Pf ctrl j).eval (MState.init ψ0)) r)) := by
    intro j hj r
    have e1 := sf_MState_init_Att (sf_catForm k.σ) k.p k.lay w0
    have e2 := sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay (lowRounds Pf ctrl j)
      (hcatfoot j) (MState.init w0)
    have hinitcl : ∀ r, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) (MState.init w0 r) := by
      intro r
      unfold MState.init
      split_ifs
      · exact hcw0
      · exact CleanClosure.zero
    have hcl1 := sf_mlow_cl_pres (lowRounds Pf ctrl j) (Qm ∪ sf16r2_catSet k.lay) (hlow_nofoot j)
      (MState.init w0) hinitcl r
    have e3 : (lowRounds Pf ctrl j).eval (MState.init ψ0) =
        fun r => sf16r2_AttK Model.qs k ((lowRounds Pf ctrl j).eval (MState.init w0) r) := by
      rw [hψ0]
      change (lowRounds Pf ctrl j).eval (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w0)) = _
      rw [e1, e2]
      rfl
    refine ⟨sf_evalL (LowGate.H ctrl) ((lowRounds Pf ctrl j).eval (MState.init w0) r),
      sf_lowGate_cl_pres _ _ (hcl_nofoot _ hHfoot) _ hcl1, ?_⟩
    rw [e3]
    exact sf_AttK_comm k _ (fun q hq => hcl_nofoot _ hHfoot q (Or.inr hq)) _
  have key := sf_hyb_rounds Kf Pf ctrl rounds ψ0 Inv (fun j => epsOf p (ledgerUnits (Lf j))) hK' hInv'
  have h1 : ‖ψ0‖ = 1 := by rw [hψ0def, norm_eval_gate]; exact hnorm
  rw [h1, mul_one] at key
  unfold afTreeMeasuredHybridK IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid
  dsimp only
  rw [measuredCircuit_eval, measuredCircuit_eval, sf17_ledger_meas, sf17_epsOf_sum]
  exact key

theorem sf17_mid_proofTq : sf17_mid_StmtTq t := fun P hP B hBs k hmode hF s hfit Q hQ x z θ hG hB =>
  sf17_HKPL_mid_ofTq t (sf_hyb_leaf_using_proofTq t) P hP B hBs k hmode hF s hfit Q hQ x z θ hG hB

theorem sf17_root_proofTq : sf17_root_StmtTq t := fun P hP B hBs k hT hmode hF s hfit Q hQ ctrl phi x z hG hc hB =>
  sf17_HKPL_root_ofTq t (sf_hyb_leaf_using_proofTq t) P hP B hBs k hT hmode hF s hfit Q hQ ctrl phi x z hG hc hB

theorem sf17_core2_proofTq : sf17_core2_StmtTq t := sf17_core2_ofTq t (sf17_mid_proofTq t) (sf17_root_proofTq t)

theorem sf_hyb_coh_dist_proofTq : sf_hyb_coh_dist_StmtTq t := sf_hyb_coh_dist_of2Tq t (sf17_core2_proofTq t)

theorem sf_hyb_meas_dist_proofTq : sf_hyb_meas_dist_StmtTq t := sf_hyb_meas_dist_of2Tq t (sf17_core2_proofTq t)

end SF16

end AF

end Shor

-- ===== KickCertFinal.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **hybrid coherent kick**: the workbench statement, no hypotheses. -/
theorem hybrid_coherent_kickTq (P : ShorLoweringPolicy) :
    KickCert.TreeHybridCoherentKickCorrectStmt P t := by
  intro hP σ p hσ m T hT inst hodd hK hq
  have hprint := IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_correct P t hP m T hT inst hodd hq
  have hn := SF16.sf_hyb_run_factsTq t P σ p hσ inst m .gadget
  have h10 := SF16.sf_hyb_coh_catinvTq t P hP σ p hσ inst m hK hodd T hq
  have h9 := SF16.sf_hyb_coh_dist_proofTq t @SF16.sf_qk_mainTq P hP σ p hσ inst m hK hodd hq
  have hn1 : ‖LowerGateClass.evalL (qs := Model.qs) (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq)
      (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have hn2 : ‖LowerGateClass.evalL (qs := Model.qs) (afTreeCoherentHybridK P t σ p inst m hq)
      (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have h2 := sf_N2_coherent_prob (qs := Model.qs) (LowerGateClass.evalL (qs := Model.qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active
    (ord inst.a inst.N inst.coprime)
    (ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
    (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq) (afTreeCoherentHybridK P t σ p inst m hq)
    (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))
    (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) hn1 hn2
  have h9' : ‖LowerGateClass.evalL (qs := Model.qs) (afTreeCoherentHybridK P t σ p inst m hq)
      (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      LowerGateClass.evalL (qs := Model.qs) (IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid P t inst m hq)
      (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afTreeCoherentHybridK P t σ p inst m hq .ledger)) := h9
  linarith

/-- **hybrid measured kick**: the workbench statement, no hypotheses. -/
theorem hybrid_measured_kickTq (P : ShorLoweringPolicy) :
    KickCert.TreeHybridMeasuredKickCorrectStmt P t := by
  intro hP σ p hσ m T hT inst hodd hK
  have hprint := IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_correct P t hP m T hT inst hodd
  have h11 := SF16.sf_hyb_meas_dist_proofTq t @SF16.sf_qk_mainTq P hP σ p hσ inst m hK hodd
  have h12 := SF16.sf_hyb_meas_l2_oneTq t P hP σ p hσ inst m hK hodd
  have h12b := SF16.sf_hyb_meas_catinvTq t P hP σ p hσ inst m hK hodd T
  have h3 := sf_N3_measured_prob (qs := Model.qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst) rfl
    ((afTreeMeasuredHybridK P t σ p inst m).eval
      (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    ((IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid P t inst m).eval
      (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    h12.1 h12.2 _ h11
  exact le_trans (sub_le_sub_right (hprint.trans_eq h12b.symm) _) h3

end AF

end Shor

namespace Shor
namespace AF

/-- **The tree hybrid's coherent kick certificate** (#27k). -/
theorem tree_hybrid_coherent_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    KickCert.TreeHybridCoherentKickCorrectStmt P t :=
  hybrid_coherent_kickTq t P

/-- **The tree hybrid's measured kick certificate** (#27k). -/
theorem tree_hybrid_measured_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    KickCert.TreeHybridMeasuredKickCorrectStmt P t :=
  hybrid_measured_kickTq t P

end AF
end Shor
