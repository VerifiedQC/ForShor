import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCertFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup

/-!
# #17h: the cut and flag kick certificates (policy board) from their core transports (P-AF17hD run 1, promoted by lane K)

`sf_runs/P-AF17hD/run1/lean/Final.lean`, approved (kernel 4/4, judges faithful). Its declarations are kept verbatim,
moved into the namespace `Shor.AF.PHD` so that the run's helpers (`sf_cm_*`, `sf_cc_*`, `sf_fm_*`, `sf_fc_*`) cannot
clash with other runs'. The four claims are re-exported in `Shor.AF` at the end of the file as `…_of_core` (the core transport as a
hypothesis; closed in `KickCutCertFinal.lean`), matching D1tree's `tree_…_of_core`.
-/

set_option autoImplicit false

namespace Shor.AF.PHD
section Final_cm
open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

section SFcmStatic
open Hybrid.AFP14 ArithmeticAQFT Shor.QubitCount

theorem sf_cm_cutCoreFor_foot (L : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (ctx : ArithmeticContext) (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (hF : (Hybrid.AFCut.afCutProvider L ctx a).Foot ctx Hybrid.AFProvider.emptyPools.wires)
    (hFF : (Hybrid.AFCut.afCutProvider L ctx a).FlagFoot ctx Hybrid.AFProvider.emptyPools.wires)
    (h3 : step3Helper ctx ∈ ctx.work.active.qubits) :
    (Hybrid.AFCut.afCutCoreFor L a flag ctx s).ownedFoot ⊆ (coreOwned ctx).toFinset := by
  cases flag
  · exact SiteProvider.coreFor_ownedFoot hF (lk_afCorePools _) s h3
  · exact SiteProvider.coreForFlag_ownedFoot hF hFF (lk_afCorePools _) s

theorem sf_cm_h3 (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) ∈
      (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).work.active.qubits := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  refine Hybrid.getElem!_zero_mem _ ?_
  show 0 < (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active.qubits.length
  have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active = (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).work.active.qubits.length := rfl
  omega

/-- The printed cut core names only the control, the flag and the data and work registers (owned). -/
theorem sf_cm_cutCoreAt_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (afCutCoreAtL (PhaseProductLowerer.ofPolicyShaved P) a flag inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) := by
  intro q hq
  unfold afCutCoreAtL at hq
  dsimp only at hq
  split at hq
  · exact List.mem_toFinset.mp (sf_cm_cutCoreFor_foot _ a flag _ _
      (Hybrid.AFCut.afCutProvider_foot (PhaseProductLowerer.ofPolicyShaved P) (sf_afMiddle_footIn P) _ a
        (lk_afFoot P _))
      (Hybrid.AFCut.afCutProvider_flagFoot (PhaseProductLowerer.ofPolicyShaved P) (sf_afMiddle_footIn P) _ a)
      (sf_cm_h3 P inst m c ctrl) (LowGate.lowFootprint_subset_ownedFoot _ hq))
  · simp [LowGate.lowFootprint] at hq

theorem sf_cm_static_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afCutCoreAtL (PhaseProductLowerer.ofPolicyShaved P) a flag inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_cm_cutCoreAt_foot P a flag inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end SFcmStatic

/-- The printed measured cut circuit lies below `layoutTop`. -/
theorem sf_cm_meas_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  unfold afCutMeasuredHybridL measuredCircuit at hqm
  simp only [MLowGate.lowSupport, Finset.mem_union] at hqm
  rcases hqm with h | h
  · exact hd q (sf_initY1Low_foot _ q h)
  · exact sf_lowRounds_supp _ _ _ (hx _ hctrl)
      (fun j q' hq' => sf_cm_static_foot P a flag inst m _ _ hctrl q' hq') _ q h

/-- Both measured cut circuits have `l2 = 1` from `runState`. -/
theorem sf_cm_meas_l2_one (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 ∧
    Readout.l2 (Reference.referenceXWidth inst)
      ((afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  constructor
  · unfold afCutMeasuredHybridLK measuredOfL
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]
  · unfold afCutMeasuredHybridL
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]

/-- Printed measured cut success is the same from `runState` and from `ket 0`. -/
theorem sf_cm_meas_catinv (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
        (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) =
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
        (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).lowSupport, q < layoutTop RL :=
    sf_cm_meas_foot P a flag inst m
  have hcatfoot : ∀ q ∈ k.lay.cat.qubits,
      q ∉ (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).lowSupport := by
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
    (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m) hcatfoot
    (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))
  have hcl1 := sf_mlow_cl_pres (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m) (sf16r2_catSet k.lay)
    hcatfoot _ hinitcl rec
  change ‖(afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
      (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay _)) rec‖ ^ 2 = _
  rw [e1, e2]
  dsimp only
  exact congrArg (fun t => t ^ 2) (sf16r2_Att_norm (sf_catForm σ) p k.lay hfit _ hcl1)

/-- The kicked-vs-printed distance of the measured cut circuits (copy of `sf_hyb_meas_dist_of2`). -/
theorem sf_cm_meas_dist (hcore : SF17h.cutCore2_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))) -
        (afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m .ledger)) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m with hctrl_def
  set rounds := Reference.referenceXWidth inst with hrounds
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : ctrl ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  have hB := lk_hybrid_hB P σ p inst m .gadget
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
  have hcore' := hcore P hP σ p hσ a flag inst m hK hodd
  let Kf : ℕ → LowGate := fun j =>
    afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .gadget
  let Lf : ℕ → LowGate := fun j =>
    afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .ledger
  let Pf : ℕ → LowGate := fun j =>
    afCutCoreAtL (ofPolicyShaved P) a flag inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl
  have hcop : ∀ j, Nat.Coprime (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) inst.N := fun j =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hPfoot : ∀ j, ∀ q ∈ (Pf j).lowFootprint, q < layoutTop RL := fun j q hq =>
    sf_cm_static_foot P a flag inst m _ _ hctrl q hq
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
  unfold afCutMeasuredHybridLK measuredOfL afCutMeasuredHybridL
  dsimp only
  rw [measuredCircuit_eval, measuredCircuit_eval, SF16.sf17_ledger_meas, SF16.sf17_epsOf_sum]
  exact key

theorem cut_measured_kick (h : SF17h.cutCore2_Stmt) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) a flag := by
  intro hP σ p hσ m T hT inst hodd hK
  have hprint := afCutHybrid_measured P a flag hP m T hT inst hodd
  have h11 := sf_cm_meas_dist h P hP a flag σ p hσ inst m hK hodd
  have h12 := sf_cm_meas_l2_one P a flag σ p hσ inst m
  have h12b := sf_cm_meas_catinv P a flag σ p hσ inst m T
  have h3 := sf_N3_measured_prob (qs := Model.qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst) rfl
    ((afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m).eval
      (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    ((afCutMeasuredHybridL (ofPolicyShaved P) a flag inst m).eval
      (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    h12.1 h12.2 _ h11
  exact le_trans (sub_le_sub_right (hprint.trans_eq h12b.symm) _) h3

end Final_cm
section Final_cc
open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

section SFcc
open Hybrid.AFP14 ArithmeticAQFT Shor.QubitCount

theorem sf_cc_gen (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (h3 : step3Helper ctx ∈ ctx.work.active.qubits) :
    ∀ q ∈ (Hybrid.AFCut.afCutCoreFor (PhaseProductLowerer.ofPolicyShaved P) a flag ctx s).lowFootprint,
      q ∈ coreOwned ctx := by
  intro q hq
  have hF := Hybrid.AFCut.afCutProvider_foot (PhaseProductLowerer.ofPolicyShaved P) (sf_afMiddle_footIn P) ctx a
    (lk_afFoot P ctx)
  unfold Hybrid.AFCut.afCutCoreFor at hq
  cases flag with
  | true =>
    exact List.mem_toFinset.mp (SiteProvider.coreForFlag_ownedFoot hF
      (Hybrid.AFCut.afCutProvider_flagFoot (PhaseProductLowerer.ofPolicyShaved P) (sf_afMiddle_footIn P) _ a)
      (lk_afCorePools _) _ (LowGate.lowFootprint_subset_ownedFoot _ hq))
  | false =>
    exact List.mem_toFinset.mp (SiteProvider.coreFor_ownedFoot hF (lk_afCorePools _) _ h3
      (LowGate.lowFootprint_subset_ownedFoot _ hq))

/-- The printed cut core names only the control, the flag and the data and work registers. -/
theorem sf_cc_core_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (afCutCoreAtL (PhaseProductLowerer.ofPolicyShaved P) a flag inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) := by
  intro q hq
  have h3 : step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) ∈
      (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).work.active.qubits := by
    have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
      (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
    have hN : 1 ≤ inst.N := by have := inst.range; omega
    have hd : 1 ≤ Reference.referenceDataWidth inst := by
      unfold Reference.referenceDataWidth
      exact (Nat.le_log2 (by omega)).mpr (by omega)
    refine Hybrid.getElem!_zero_mem _ ?_
    show 0 < (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).work.active.qubits.length
    have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).work.active = (PhaseProductLowerer.Reference.allocateReferenceLayout
        (PhaseProductLowerer.ofPolicyShaved P) inst m).work.active.qubits.length := rfl
    omega
  unfold afCutCoreAtL at hq
  dsimp only at hq
  split at hq
  · exact sf_cc_gen P a flag _ _ h3 q hq
  · simp [LowGate.lowFootprint] at hq

theorem sf_cc_static_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afCutCoreAtL (PhaseProductLowerer.ofPolicyShaved P) a flag inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_cc_core_foot P a flag inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem sf_cc_static_reserve (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afCutCoreAtL (PhaseProductLowerer.ofPolicyShaved P) a flag inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x.reserve.qubits := by
  intro q hq hr
  have hxo : q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.ownedQubits := List.mem_append_right _ hr
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_cc_core_foot P a flag inst m c ctrl q hq) with h | h | h | h
  · subst h
    exact List.disjoint_left.mp (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active_reserve_disjoint hctrl hr
  · subst h
    exact PhaseProductLowerer.Reference.reference_flag_outside_exponent _ inst m hxo
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint _ inst m) hxo h
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_work_disjoint _ inst m) hxo h

end SFcc

section SFccCoh
open Readout MeasureClass

/-- The printed coherent cut circuit lies below `layoutTop`. -/
theorem sf_cc_coh_foot (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    ∀ q ∈ (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  unfold afCutCoherentHybridL coherentCircuit at hqm
  simp only [LowGate.lowFootprint, Finset.mem_union] at hqm
  rcases hqm with h | h | h | h
  · unfold hRegLow retainedHadamards at h
    rcases sf_retH_foot _ _ q h with h | h
    · simp [LowGate.lowFootprint] at h
    · exact hx q h
  · exact hd q (sf_initY1Low_foot _ q h)
  · refine sf_lowSteps_foot _ _ _ (fun c hc e q' hq' => ?_) 0 q h
    exact sf_cc_static_foot P a flag inst m _ c hc q' hq'
  · have hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT RL.x) := hq
    have h1 := sf_N7_printed_footprint P (Gate.QFT RL.x) hws
    have h2 : q ∈ (↑((ofPolicyShaved P).lowerGate (Gate.QFT RL.x) hws).lowFootprint : Set ℕ) := by
      exact h
    have h3 := h1 h2
    refine sf_layoutTop_gt RL q (Or.inl ?_)
    simpa [Gate.qubitSupport] using h3

/-- Printed coherent cut success is the same from `runState` and from `ket 0`. -/
theorem sf_cc_coh_catinv (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
      (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) =
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
      (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq).lowFootprint, q < layoutTop RL :=
    sf_cc_coh_foot P a flag inst m hq
  have hcatfoot : ∀ q ∈ sf16r2_catSet k.lay,
      q ∉ (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq).lowFootprint := by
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

end SFccCoh

theorem sf_cc_coh_dist (h : SF17h.cutCore2_Stmt) (H3 : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    ‖sf_evalL (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      sf_evalL (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq .ledger)) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hB : ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) →
      layoutTop RL ≤ q := lk_hybrid_hB P σ p inst m .gadget
  set T : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits ∨ q ∈ RL.x.reserve.qubits} with hTdef
  have hT : k.lay.tIdle ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ (∀ q ∈ RL.x.reserve.qubits, q ∈ T) :=
    ⟨Or.inl rfl, fun q hq => Or.inr (Or.inl hq), fun q hq => Or.inr (Or.inr hq)⟩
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
      (ofPolicyShaved P) inst m) (List.mem_append_right _ h2) (List.mem_append_left _ h1)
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
    (fun e q => afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m (inst.a ^ (2 ^ e) % inst.N) q .gadget)
    (fun e q => afCutCoreAtL (ofPolicyShaved P) a flag inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun e q => afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m (inst.a ^ (2 ^ e) % inst.N) q .ledger)
    RL.x.active.qubits
    (fun c hc e => sf17_HKPL_upgrade k Q0 T _ _ _
      (h P hP σ p hσ a flag inst m hK hodd _ c (hcop e) hc Q0 ⟨Or.inl rfl, fun q hq => Or.inr hq⟩ hQ0B)
      hQ0T (fun q hq hq0 hm => by
        rcases hq with h | h | h
        · exact hq0 (Or.inl h)
        · exact hq0 (Or.inr h)
        · exact sf_cc_static_reserve P a flag inst m _ c hc q hm h)) 0
  have hQ := sf17_qft_HB H3 P hP σ p hσ inst m hK hq T hT (fun q h hT' => by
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
  unfold afCutCoherentHybridLK coherentOfLK afCutCoherentHybridL coherentCircuit
  dsimp only
  refine key0.trans (le_of_eq ?_)
  have hkp : k.p = p := rfl
  simp only [hkp, ledgerUnits, sf17_ledger_hRegLow, sf17_ledger_initY1, epsOf]
  push_cast
  simp only [hRL, SF17h.cutRunL_eq]
  ring

theorem cut_coherent_kick (h : SF17h.cutCore2_Stmt) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) a flag := by
  intro hP σ p hσ m T hT inst hodd hK hq
  have hprint := IR.HRSHybrid.ShaveCert.afCutHybrid_coherent P a flag hP m T hT inst hodd hq
  have hn := SF16.sf_hyb_run_facts P σ p hσ inst m .gadget
  have h10 := sf_cc_coh_catinv P a flag σ p hσ inst m T hq
  have h9 := sf_cc_coh_dist h @SF16.sf_qk_main P a flag hP σ p hσ inst m hK hodd hq
  have hn1 : ‖LowerGateClass.evalL (qs := Model.qs) (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have hn2 : ‖LowerGateClass.evalL (qs := Model.qs)
      (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have h2 := sf_N2_coherent_prob (qs := Model.qs) (LowerGateClass.evalL (qs := Model.qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active
    (ord inst.a inst.N inst.coprime)
    (ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
    (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq)
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) hn1 hn2
  have h9' : ‖LowerGateClass.evalL (qs := Model.qs)
      (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      LowerGateClass.evalL (qs := Model.qs) (afCutCoherentHybridL (ofPolicyShaved P) a flag inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst m hq .ledger)) := h9
  show cutBoundRef (ofPolicyShaved P) a flag inst m - _ ≤ _
  unfold cutBoundRef
  rw [SF17h.cutRunL_eq]
  linarith

end Final_cc
section Final_fm
open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

section FM
open Hybrid Hybrid.AFP14 ArithmeticAQFT Shor.QubitCount

/-- The printed flag core names only owned qubits of the reference context. -/
theorem sf_fm_core_owned (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) := by
  intro q hq
  unfold afFlagCoreAtL at hq
  dsimp only at hq
  split at hq
  · have := SiteProvider.coreForFlag_ownedFoot (lk_afFoot P _)
      (Hybrid.AFFlag.afProvider_flagFoot _ (Hybrid.AFP14.sf_afMiddle_footIn P) _) (lk_afCorePools _) _
      (LowGate.lowFootprint_subset_ownedFoot _ hq)
    exact List.mem_toFinset.mp this
  · simp [LowGate.lowFootprint] at hq

theorem sf_fm_core_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_fm_core_owned P inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end FM

theorem sf_fm_meas_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ (afFlagMeasuredHybridL (ofPolicyShaved P) inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  unfold afFlagMeasuredHybridL measuredCircuit at hqm
  simp only [MLowGate.lowSupport, Finset.mem_union] at hqm
  rcases hqm with h | h
  · exact hd q (sf_initY1Low_foot _ q h)
  · exact sf_lowRounds_supp _ _ _ (hx _ hctrl)
      (fun j q' hq' => sf_fm_core_foot P inst m _ _ hctrl q' hq') _ q h

theorem sf_fm_l2_one (P : ShorLoweringPolicy)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afFlagMeasuredHybridLK P .bands (ofPolicyShaved P) σ p inst m).eval
          (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
            (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 ∧
    Readout.l2 (Reference.referenceXWidth inst)
      ((afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
          (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
            (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  constructor
  · unfold afFlagMeasuredHybridLK measuredOfL
    dsimp only
    rw [sf_l2_measuredCircuit]; exact hnorm
  · unfold afFlagMeasuredHybridL
    dsimp only
    rw [sf_l2_measuredCircuit]; exact hnorm

theorem sf_fm_catinv (P : ShorLoweringPolicy)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
        (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
          (RegEncoding.zero (Basis := Model.qs.Basis))))) =
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
        (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (afFlagMeasuredHybridL (ofPolicyShaved P) inst m).lowSupport, q < layoutTop RL :=
    sf_fm_meas_foot P inst m
  have hcatfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (afFlagMeasuredHybridL (ofPolicyShaved P) inst m).lowSupport := by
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
  rw [SF17h.cutRunL_eq, hrun]
  refine Readout.probability_of_success_M_congr _ _ _ _ _ (fun rec => ?_)
  unfold recordProb
  have e1 := sf_MState_init_Att (sf_catForm k.σ) k.p k.lay
    (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))
  have e2 := sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay
    (afFlagMeasuredHybridL (ofPolicyShaved P) inst m) hcatfoot
    (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))
  have hcl1 := sf_mlow_cl_pres (afFlagMeasuredHybridL (ofPolicyShaved P) inst m) (sf16r2_catSet k.lay)
    hcatfoot _ hinitcl rec
  change ‖(afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
      (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay _)) rec‖ ^ 2 = _
  rw [e1, e2]
  dsimp only
  exact congrArg (fun t => t ^ 2) (sf16r2_Att_norm (sf_catForm σ) p k.lay hfit _ hcl1)

theorem sf_fm_dist (h : SF17h.flagCore2_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afFlagMeasuredHybridLK P .bands (ofPolicyShaved P) σ p inst m).eval
          (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
            (RegEncoding.zero (Basis := Model.qs.Basis)))) -
        (afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
          (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
            (RegEncoding.zero (Basis := Model.qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (afFlagMeasuredHybridLK P .bands (ofPolicyShaved P) σ p inst m .ledger)) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  rw [SF17h.cutRunL_eq]
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m with hctrl_def
  set rounds := Reference.referenceXWidth inst with hrounds
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : ctrl ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  have hB := lk_hybrid_hB P σ p inst m .gadget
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
  have hcore' := h P hP σ p hσ inst m hK hodd
  let Kf : ℕ → LowGate := fun j =>
    afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .gadget
  let Lf : ℕ → LowGate := fun j =>
    afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .ledger
  let Pf : ℕ → LowGate := fun j =>
    afFlagCoreAtL (ofPolicyShaved P) inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl
  have hcop : ∀ j, Nat.Coprime (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) inst.N := fun j =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hPfoot : ∀ j, ∀ q ∈ (Pf j).lowFootprint, q < layoutTop RL := fun j q hq =>
    sf_fm_core_foot P inst m _ _ hctrl q hq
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
  unfold afFlagMeasuredHybridLK measuredOfL afFlagMeasuredHybridL
  dsimp only
  rw [measuredCircuit_eval, measuredCircuit_eval, sf17_ledger_meas, sf17_epsOf_sum]
  exact key

theorem flag_measured_kick (h : SF17h.flagCore2_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) := by
  intro hP σ p hσ m T hT inst hodd hK
  have hprint := IR.HRSHybrid.ShaveCert.afFlagHybrid_measured_correct P hP m T hT inst hodd
  have h11 := sf_fm_dist h P hP σ p hσ inst m hK hodd
  have h12 := sf_fm_l2_one P σ p hσ inst m
  have h12b := sf_fm_catinv P σ p hσ inst m T
  have h3 := sf_N3_measured_prob (qs := Model.qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst) rfl
    ((afFlagMeasuredHybridLK P .bands (ofPolicyShaved P) σ p inst m).eval
      (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
        (RegEncoding.zero (Basis := Model.qs.Basis)))))
    ((afFlagMeasuredHybridL (ofPolicyShaved P) inst m).eval
      (MState.init (runState Model.qs (cutRunL (ofPolicyShaved P) σ p inst m)
        (RegEncoding.zero (Basis := Model.qs.Basis)))))
    h12.1 h12.2 _ h11
  exact le_trans (sub_le_sub_right (hprint.trans_eq h12b.symm) _) h3

end Final_fm
section Final_fc
open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

section FCStatic
open Hybrid.AFP14 ArithmeticAQFT

/-- The printed flag core names only owned qubits of its context. -/
theorem sf_fc_core_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) := by
  intro q hq
  unfold afFlagCoreAtL at hq
  dsimp only at hq
  split at hq
  · have := SiteProvider.coreForFlag_ownedFoot (lk_afFoot P _)
      (Hybrid.AFFlag.afProvider_flagFoot _ (sf_afMiddle_footIn P) _) (lk_afCorePools _) _
      (LowGate.lowFootprint_subset_ownedFoot _ hq)
    exact List.mem_toFinset.mp this
  · simp [LowGate.lowFootprint] at hq

theorem sf_fc_static_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_fc_core_foot P inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem sf_fc_static_reserve (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x.reserve.qubits := by
  intro q hq hr
  have hxo : q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.ownedQubits := List.mem_append_right _ hr
  rcases lk_coreOwned_cases P inst m c ctrl q (sf_fc_core_foot P inst m c ctrl q hq) with h | h | h | h
  · subst h
    exact List.disjoint_left.mp (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active_reserve_disjoint hctrl hr
  · subst h
    exact PhaseProductLowerer.Reference.reference_flag_outside_exponent _ inst m hxo
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint _ inst m) hxo h
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_work_disjoint _ inst m) hxo h

end FCStatic

/-- The printed coherent flag circuit lies below `layoutTop`. -/
theorem sf_fc_coh_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    ∀ q ∈ (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  unfold afFlagCoherentHybridL coherentCircuit at hqm
  simp only [LowGate.lowFootprint, Finset.mem_union] at hqm
  rcases hqm with h | h | h | h
  · unfold hRegLow retainedHadamards at h
    rcases sf_retH_foot _ _ q h with h | h
    · simp [LowGate.lowFootprint] at h
    · exact hx q h
  · exact hd q (sf_initY1Low_foot _ q h)
  · refine sf_lowSteps_foot _ _ _ (fun c hc e q' hq' => ?_) 0 q h
    exact sf_fc_static_foot P inst m _ c hc q' hq'
  · have hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT RL.x) := hq
    have h1 := sf_N7_printed_footprint P (Gate.QFT RL.x) hws
    have h2 : q ∈ (↑((ofPolicyShaved P).lowerGate (Gate.QFT RL.x) hws).lowFootprint : Set ℕ) := by
      exact h
    have h3 := h1 h2
    refine sf_layoutTop_gt RL q (Or.inl ?_)
    simpa [Gate.qubitSupport] using h3

/-- Printed coherent flag success is the same from `runState` and from `ket 0`. -/
theorem sf_fc_coh_catinv (P : ShorLoweringPolicy)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
      (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) =
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
      (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq).lowFootprint, q < layoutTop RL :=
    sf_fc_coh_foot P inst m hq
  have hcatfoot : ∀ q ∈ sf16r2_catSet k.lay,
      q ∉ (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq).lowFootprint := by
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

/-- The coherent flag distance (copy of `sf_hyb_coh_dist_of2` with the flag core). -/
theorem sf_fc_coh_dist (hcore : SF17h.flagCore2_Stmt) (H3 : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    ‖sf_evalL (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      sf_evalL (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq .ledger)) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hB : ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) →
      layoutTop RL ≤ q := lk_hybrid_hB P σ p inst m .gadget
  set T : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits ∨ q ∈ RL.x.reserve.qubits} with hTdef
  have hT : k.lay.tIdle ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ (∀ q ∈ RL.x.reserve.qubits, q ∈ T) :=
    ⟨Or.inl rfl, fun q hq => Or.inr (Or.inl hq), fun q hq => Or.inr (Or.inr hq)⟩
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
      (ofPolicyShaved P) inst m) (List.mem_append_right _ h2) (List.mem_append_left _ h1)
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
    (fun e q => afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .gadget)
    (fun e q => afFlagCoreAtL (ofPolicyShaved P) inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun e q => afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .ledger)
    RL.x.active.qubits
    (fun c hc e => sf17_HKPL_upgrade k Q0 T _ _ _
      (hcore P hP σ p hσ inst m hK hodd _ c (hcop e) hc Q0 ⟨Or.inl rfl, fun q hq => Or.inr hq⟩ hQ0B)
      hQ0T (fun q hq hq0 hm => by
        rcases hq with h | h | h
        · exact hq0 (Or.inl h)
        · exact hq0 (Or.inr h)
        · exact sf_fc_static_reserve P inst m _ c hc q hm h)) 0
  have hQ := sf17_qft_HB H3 P hP σ p hσ inst m hK hq T hT (fun q h hT' => by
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
  unfold afFlagCoherentHybridLK coherentOfLK afFlagCoherentHybridL coherentCircuit
  dsimp only
  refine key0.trans (le_of_eq ?_)
  have hkp : k.p = p := rfl
  simp only [hkp, ledgerUnits, sf17_ledger_hRegLow, sf17_ledger_initY1, epsOf]
  push_cast
  ring_nf
  rfl

theorem flag_coherent_kick (h : SF17h.flagCore2_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) := by
  intro hP σ p hσ m T hT inst hodd hK hq
  have hP' : P.Admissible := hP
  have hprint := IR.HRSHybrid.ShaveCert.afFlagHybrid_coherent_correct P hP' m T hT inst hodd hq
  have hn := SF16.sf_hyb_run_facts P σ p hσ inst m .gadget
  have h10 := sf_fc_coh_catinv P σ p hσ inst m T hq
  have h9 := sf_fc_coh_dist h @SF16.sf_qk_main P hP' σ p hσ inst m hK hodd hq
  have hn1 : ‖LowerGateClass.evalL (qs := Model.qs) (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have hn2 : ‖LowerGateClass.evalL (qs := Model.qs) (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have h2 := sf_N2_coherent_prob (qs := Model.qs) (LowerGateClass.evalL (qs := Model.qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active
    (ord inst.a inst.N inst.coprime)
    (ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
    (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq)
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) hn1 hn2
  have h9' : ‖LowerGateClass.evalL (qs := Model.qs) (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      LowerGateClass.evalL (qs := Model.qs) (afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq .ledger)) := h9
  have hprint' : Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afFlagCoherentHybridL (ofPolicyShaved P) inst m hq)
      (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) := by
    rw [h10]; exact hprint
  show _ ≤ probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst m hq)
      (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))
  linarith

end Final_fc
end Shor.AF.PHD

namespace Shor.AF

open PhaseProductLowerer

/-- **Measured cut hybrid in kick form** (policy board), from the cut core transport. -/
theorem cut_measured_kick_of_core (h : SF17h.cutCore2_Stmt) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) a flag :=
  PHD.cut_measured_kick h P a flag

/-- **Coherent cut hybrid in kick form** (policy board), from the cut core transport. -/
theorem cut_coherent_kick_of_core (h : SF17h.cutCore2_Stmt) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) a flag :=
  PHD.cut_coherent_kick h P a flag

/-- **Measured flag hybrid in kick form** (policy board), from the flag core transport. -/
theorem flag_measured_kick_of_core (h : SF17h.flagCore2_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) :=
  PHD.flag_measured_kick h P

/-- **Coherent flag hybrid in kick form** (policy board), from the flag core transport. -/
theorem flag_coherent_kick_of_core (h : SF17h.flagCore2_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) :=
  PHD.flag_coherent_kick h P

end Shor.AF
