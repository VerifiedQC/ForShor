import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCertFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup

set_option autoImplicit false

namespace Shor.AF.SF17h

open KickForm KickLower KickCert KickBoards PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert
open Hybrid.AFCut Hybrid.AFProvider ArithmeticAQFT

variable {k : KRun} {Q : Set ℕ} {B : ℕ}

private theorem regSub {x r : Reg} (hr : sf17_RegOk B r)
    (hx : ∀ q ∈ x.qubits, q ∈ r.qubits) : sf17_RegOk B x :=
  ⟨fun q h => hr.1 q (hx q h), lt_of_le_of_lt (sf17_sub_size hx) hr.2⟩

private theorem ownedOk {g : LowGate} {r : Reg} (hr : sf17_RegOk B r)
    (h : g.ownedFoot ⊆ r.qubits.toFinset) : sf17_Ok B g :=
  fun q hq => hr.1 q (List.mem_toFinset.mp (h (LowGate.lowFootprint_subset_ownedFoot g hq)))

/-- Each split uses only the high views of its two disjoint children. -/
private theorem approxPlan (E : sf17_Env k Q B) (Mk Mp Ml : Middle)
    (mid : ∀ x z, Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z → sf17_SiteR k Q Mk Mp Ml x z)
    (t : ℕ) {r : Reg} (plan : QFTPlan r) (hr : sf17_RegOk B r) :
    sf_HKPL k Q (plan.lowerWith (fun u _ => approxMiddleCall Mk t u) .RadixReverse)
      (plan.lowerWith (fun u _ => approxMiddleCall Mp t u) .RadixReverse)
      (plan.lowerWith (fun u _ => approxMiddleCall Ml t u) .RadixReverse) := by
  induction plan with
  | empty =>
    simp only [QFTPlan.lowerWith]
    exact sf17_shared E (by simp [sf17_Ok, LowGate.lowFootprint])
  | singleton r h =>
    simp only [QFTPlan.lowerWith]
    apply sf17_shared E
    intro q hq
    simp only [LowGate.lowFootprint, Finset.mem_singleton] at hq
    exact hr.1 q (hq.symm ▸ List.get_mem _ _)
  | split r _ right _ left ihr ihl =>
    have hl : sf17_RegOk B (leftReg r) := regSub hr (fun _ h => List.mem_of_mem_take h)
    have hu : sf17_RegOk B (rightReg r) := regSub hr (fun _ h => List.mem_of_mem_drop h)
    have hd : Shor.Disjoint (leftReg r) (rightReg r) :=
      List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)
    have hm := mid (highReg (leftReg r) t) (highReg (rightReg r) t)
      (fun _ hx hz => hd (List.mem_of_mem_drop hx) (List.mem_of_mem_drop hz))
      (regSub hl (fun _ h => List.mem_of_mem_drop h)) (regSub hu (fun _ h => List.mem_of_mem_drop h))
    simp only [QFTPlan.lowerWith, approxMiddleCall]
    refine sf17_seq3 (ihr hu) (hm _) (sf_HKPL_seq k Q _ _ _ _ _ _ (ihl hl) (sf17_shared E ?_))
    exact fun q h => hr.1 q (List.mem_toFinset.mp h)

private theorem cutSlot (P : ShorLoweringPolicy) (E : sf17_Env k Q B) (s : KScope)
    (mid : ∀ x z, Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z →
      sf17_SiteR k Q (middleK P .bands (ofPolicyShaved P) k s) (afMiddle (ofPolicyShaved P))
        (middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s) x z)
    (scaled : ∀ r, sf17_RegOk B r →
      sf_HKPL k Q (scaledCT (middleK P .bands (ofPolicyShaved P) k s) 1 r)
        (scaledCT (afMiddle (ofPolicyShaved P)) 1 r)
        (scaledCT (middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s) 1 r))
    (a : Option Shor.HybridCut) (r : Reg) (hr : sf17_RegOk B r) :
    sf_HKPL k Q (afCutSlotK P .bands (ofPolicyShaved P) k s a r) (afCutSlot (ofPolicyShaved P) a r)
      (afCutSlotK P .bands (ofPolicyShaved P) (k.withMode .ledger) s a r) := by
  rcases a with _ | (t | t | t)
  · exact scaled _ hr
  · exact approxPlan E _ _ _ mid t (leadingPlan r t) hr
  · exact sf17_shared E (ownedOk hr (lowerPlan_ownedFoot (leadingPlan r t)))
  · exact sf17_shared E (ownedOk hr (lowerPlan_ownedFoot (truncPlan r t)))

/-- Only the fixed gates are taken from the uncut footprint. All transform
    and product slots have their own transport proofs. -/
private theorem coreBoth (E : sf17_Env k Q B) (flag : Bool) (S S' SL : SiteProvider)
    {R : SiteProvider} {ctx : ArithmeticContext}
    {s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag}
    (hO : sf17_Ok B (R.coreFor ctx s)) (rf : sf17_RegOk B (flagWordOf ctx))
    (h1 : sf_HKPL k Q (S.qft1 ctx.work.active) (S'.qft1 ctx.work.active) (SL.qft1 ctx.work.active))
    (hload : sf_HKPL k Q S.load S'.load SL.load)
    (h2 : sf_HKPL k Q (S.qft2 (dataCarry ctx)) (S'.qft2 (dataCarry ctx)) (SL.qft2 (dataCarry ctx)))
    (hsub : sf_HKPL k Q S.subtract S'.subtract SL.subtract)
    (hw : sf_HKPL k Q (S.cmpWide (Step3.wide s)) (S'.cmpWide (Step3.wide s)) (SL.cmpWide (Step3.wide s)))
    (hf : sf_HKPL k Q (S.cmpWide (flagWordOf ctx)) (S'.cmpWide (flagWordOf ctx)) (SL.cmpWide (flagWordOf ctx)))
    (hc : sf_HKPL k Q (S.cmpCarry (dataCarry ctx)) (S'.cmpCarry (dataCarry ctx)) (SL.cmpCarry (dataCarry ctx)))
    (hs3 : sf17_SiteR k Q S.site3 S'.site3 SL.site3 (qubitReg ctx.flag) (dataCarry ctx))
    (ha : sf_HKPL k Q (S.cmpAccum (coreLayout ctx).accum) (S'.cmpAccum (coreLayout ctx).accum)
      (SL.cmpAccum (coreLayout ctx).accum))
    (hsc : sf_HKPL k Q (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
      (S'.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
      (SL.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork))
    (hlow : sf_HKPL k Q (S.cmpLow (coreLayout ctx).lowWork) (S'.cmpLow (coreLayout ctx).lowWork)
      (SL.cmpLow (coreLayout ctx).lowWork))
    (hs4h : sf17_SiteR k Q S.site4 S'.site4 SL.site4 (coreLayout ctx).highWork (coreLayout ctx).accum)
    (hs4l : sf17_SiteR k Q S.site4 S'.site4 SL.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum)
    (h5 : sf_HKPL k Q (S.qft5 ctx.work.active) (S'.qft5 ctx.work.active) (SL.qft5 ctx.work.active))
    (hunload : sf_HKPL k Q S.unload S'.unload SL.unload) :
    sf_HKPL k Q (if flag then S.coreForFlag ctx s else S.coreFor ctx s)
      (if flag then S'.coreForFlag ctx s else S'.coreFor ctx s)
      (if flag then SL.coreForFlag ctx s else SL.coreFor ctx s) := by
  simp only [SiteProvider.coreFor, load₂, SiteProvider.stage3, Step3.step3G, Step3.comparisonG,
    computeCopyUncompute, constantTranslationG, fourierTranslate, SiteProvider.stage4,
    streamedComparatorG, sf17_Ok_adj, sf17_Ok_seq] at hO
  have hH := sf17_shared E hO.1.1
  have ho3 := hO.2.2.1.1
  have hX := sf17_shared E ho3.2
  have hC := sf17_shared E ho3.1.1
  have hG := ho3.1.2.1.2.1
  have h4 := sf17_streamedComparatorG E (M := oddPart ctx) (l := coreLayout ctx)
    hs4h hs4l ha hsc hlow hO.2.2.2.1.1
  have hfirst := sf17_seq3 hH hload (sf_HKPL_adj k Q _ _ _ h1)
  have hlast := sf_HKPL_adj k Q _ _ _ (sf17_seq3 hH hunload (sf_HKPL_adj k Q _ _ _ h5))
  have hsecond := sf17_seq3 h2 hsub (sf_HKPL_adj k Q _ _ _ h2)
  cases flag <;> simp only [Bool.false_eq_true, ite_false, ite_true, SiteProvider.coreFor,
    SiteProvider.coreForFlag] <;>
    refine sf17_seq3 hfirst hsecond (sf17_seq3 ?_ h4 hlast)
  · unfold SiteProvider.stage3 Step3.step3G Step3.comparisonG
    exact sf_HKPL_seq k Q _ _ _ _ _ _
      (sf_HKPL_seq k Q _ _ _ _ _ _ (sf_HKPL_seq k Q _ _ _ _ _ _ hC
        (sf17_computeCopyUncompute (sf17_constantTranslationG E hw hG) hC)) hX)
      (sf17_scaledTranslationG hs3 hc)
  · unfold SiteProvider.stage3Flag Step3.step3FlagG
    have hg : sf17_Ok B (phaseGradient (Step3.flagWord (dataCarry ctx) ctx.flag s.flagOutside) (-(ctx.N : ℤ))) := by
      rw [flagWord_eq_flagWordOf ctx s]
      exact ownedOk rf (phaseGradient_ownedFoot _ _)
    exact sf17_seq3 (sf17_constantTranslationG E hf hg) (sf17_scaledTranslationG hs3 hc) hX

private theorem layoutValid (ctx : ArithmeticContext) (hh : step3Helper ctx ∈ ctx.work.active.qubits) :
    step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits ∧
      step3Helper ctx ≠ ctx.flag := by
  refine ⟨?_, flag_not_dataCarry ctx, ?_⟩
  · exact fun h => ctx.hstep4.data_work_disjoint (List.mem_append_left _ h) (List.mem_append_left _ hh)
  · exact fun h => ctx.hstep4.flag_not_work (h ▸ List.mem_append_left _ hh)

set_option maxHeartbeats 2000000 in
theorem cutCore2_proof : cutCore2_Stmt := by
  intro P hP σ p hσ a flag inst m hK hodd c ctrl hc hctrl Q hQ hQB
  let L := ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let B := layoutTop RL
  let k := hybridRun P σ p inst m .gadget
  let ctx := refContextL L inst m c ctrl
  obtain ⟨hF, hT, -⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  have above := lk_hybrid_hB P σ p inst m .gadget
  have hcat : ∀ q ∈ k.lay.cat.qubits, B ≤ q := fun q h => above q (Or.inr (Or.inr (Or.inr h)))
  have hcar : ∀ q ∈ k.lay.car.qubits, B ≤ q := fun q h => above q (Or.inr (Or.inr (Or.inl h)))
  have hI : B ≤ k.lay.tIdle := above _ (Or.inl rfl)
  have ht1 : k.lay.tIdle ∉ k.lay.cat.qubits := by
    intro h
    simp [k, hybridRun, runLayout, KLayout.above, Reg.interval] at h
    omega
  have ht2 : k.lay.tIdle ∉ k.lay.car.qubits := by
    intro h
    simp [k, hybridRun, runLayout, KLayout.above, Reg.interval] at h
  have E : sf17_Env k Q B :=
    ⟨fun q h => Or.elim h (hQB q) (hcat q), (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1.le⟩
  have fit : ∀ s f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay :=
    fun s f hf => sf_N8_layoutFits σ p hσ _ none s f hf
  have good : ∀ s x z, Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z → sf17_Good B k s x z :=
    fun s x z hd hx hz => sf17_good B k s x z hd hx.1 hz.1 hx.2 hz.2 hI hcat hcar ht1 ht2
  have mid := fun s x z θ hg => sf17_mid_proof P hP B E.2 k rfl hF s (fit s) Q hQ x z θ hg E.1
  have root := fun s co phi x z hg hco =>
    sf17_root_proof P hP B E.2 k hT rfl hF s (fit s) Q hQ co phi x z hg hco E.1
  have site : ∀ s x z, Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z →
      sf17_SiteR k Q (middleK P .bands L k s) (afMiddle L) (middleK P .bands L (k.withMode .ledger) s) x z :=
    fun s x z hd hx hz θ => mid s x z θ (good s x z hd hx hz)
  have scaled : ∀ s b r, sf17_RegOk B r → sf_HKPL k Q (scaledCT (middleK P .bands L k s) b r)
      (scaledCT (afMiddle L) b r) (scaledCT (middleK P .bands L (k.withMode .ledger) s) b r) := by
    intro s b r hr
    refine sf17_HKPL_scaledCT B k Q s _ _ _ (mid s) b r hr.1 ?_ E.1
    exact fun x z hx hz hd => good s x z hd (regSub hr hx) (regSub hr hz)
  have slot := fun s => cutSlot P E s (site s) (scaled s 1)
  have member : ∀ t r, sf17_RegOk B r → sf_HKPL k Q (afMemberSlotK P .bands L k t r)
      (afMemberSlot L t r) (afMemberSlotK P .bands L (k.withMode .ledger) t r) := by
    intro t r hr
    cases t with
    | none => exact scaled .qftComparator 1 _ hr
    | some t => exact slot .qftComparator (some (.truncated t)) r hr
  have hh : step3Helper ctx ∈ ctx.work.active.qubits := sf17_helper_mem P inst m c ctrl hodd
  have hs := layoutValid ctx hh
  have s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag := ⟨hs.1, hs.2.1, hs.2.2⟩
  have hO := sf_hyb_static_foot P hP inst m hK hodd c ctrl hc hctrl
  unfold afCoreAt at hO
  unfold afCutCoreAtLK afCutCoreAtL
  dsimp only at hO ⊢
  rw [dite_eq_left hs] at hO
  rw [dite_eq_left hs, dite_eq_left hs, dite_eq_left hs]
  unfold afCutCoreFor
  have hdB : ∀ q ∈ ctx.data.ownedQubits, q < B := fun q h => sf_layoutTop_gt RL q (Or.inr (Or.inl h))
  have hwB : ∀ q ∈ ctx.work.ownedQubits, q < B := fun q h => sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨-, hd21, hw23, -⟩ := sf_ref_widths inst m hK
  have hbig : (2 : ℕ) ^ 23 + 4 < bigMstar := by unfold bigMstar; norm_num
  have hsd : regSize ctx.data.active + 2 < bigMstar := by
    have hd : regSize ctx.data.active < 2 ^ 21 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]
      exact hd21
    omega
  have hsw : regSize ctx.work.active < bigMstar := by
    have hw : regSize ctx.work.active < 2 ^ 23 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]
      exact hw23
    omega
  obtain ⟨rD, rW, rC, rWide, rAcc, rLow, rHigh⟩ := sf17_regs hdB hwB hsd hsw hh s
  have hfB : ctx.flag < B := sf_layoutTop_gt RL _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have rFlagWord : sf17_RegOk B (flagWordOf ctx) := by
    refine ⟨?_, by rw [regSize_flagWordOf]; exact hsd⟩
    intro q h
    rcases mem_flagWordOf h with hq | rfl
    · exact rC.1 q hq
    · exact hfB
  have rF : sf17_RegOk B (qubitReg ctx.flag) := by
    refine ⟨?_, by simp [qubitReg, Reg.singleton, regSize, Reg.width, bigMstar]⟩
    intro q hq
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    exact hq ▸ hfB
  have dFC : Shor.Disjoint (qubitReg ctx.flag) (dataCarry ctx) := by
    intro q hq h
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    exact hs.2.1 (hq ▸ h)
  have dDW : Shor.Disjoint ctx.data.active ctx.work.active := fun _ hx hz =>
    ctx.hworkspace.2.2 (List.mem_append_left _ hx) (List.mem_append_left _ hz)
  have dCW : Shor.Disjoint (dataCarry ctx) ctx.work.active := fun _ hx hz =>
    ctx.hworkspace.2.2 (sf17_grow_sub _ hx) (List.mem_append_left _ hz)
  have dWC : Shor.Disjoint ctx.work.active (dataCarry ctx) := fun _ hx hz => dCW hz hx
  have hcB : ctrl < B := sf_layoutTop_gt RL ctrl (Or.inl (List.mem_append_left _ hctrl))
  have hcd : ctrl ∉ ctx.data.ownedQubits :=
    PhaseProductLowerer.Reference.reference_exponent_data_disjoint L inst m (List.mem_append_left _ hctrl)
  have hcw : ctrl ∉ ctx.work.active.qubits := fun h =>
    PhaseProductLowerer.Reference.reference_exponent_work_disjoint L inst m (List.mem_append_left _ hctrl)
      (List.mem_append_left _ h)
  have control (x : Reg) (hx : ∀ q ∈ x.qubits, q ∈ ctx.data.ownedQubits) :
      ∀ v, some ctx.ctrl = some v → v ∉ x.qubits ∧ v ∉ ctx.work.active.qubits ∧ v < B := by
    intro v hv
    cases hv
    exact ⟨fun h => hcd (hx _ h), hcw, hcB⟩
  exact coreBoth E flag (afCutProviderK P .bands L k ctx a) (afCutProvider L ctx a)
    (afCutProviderK P .bands L (k.withMode .ledger) ctx a) (R := afProvider L ctx) (s := s) hO rFlagWord
    (slot .qftWork a.t1 _ rW)
    (root .step1 (some ctx.ctrl) _ _ _ (good .step1 _ _ dDW rD rW)
      (control _ (fun _ h => List.mem_append_left _ h)))
    (slot .qftData a.t2 _ rC)
    (root .step2 none _ _ _ (good .step2 _ _ dWC rW rC) (by intro v h; cases h))
    (member a.wide _ rWide) (member a.wide _ rFlagWord) (member a.carry _ rC)
    (site .hybridSite _ _ dFC rF rC)
    (member a.accum _ rAcc) (scaled .qftComparator _ _ rLow) (member a.low _ rLow)
    (site .hybridSite _ _ (Hybrid.Layout.high_accum _) rHigh rAcc)
    (site .hybridSite _ _ (Hybrid.Layout.low_accum _) rLow rAcc)
    (slot .qftWork a.t5 _ rW)
    (root .step5 (some ctx.ctrl) _ _ _ (good .step5 _ _ dCW rC rW)
      (control _ (fun _ h => sf17_grow_sub _ h)))

private theorem uncutKick (P : ShorLoweringPolicy) (L : PhaseProductLowerer) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) (mode : KMode) :
    afCutCoreAtLK P .bands L σ p {} true inst m c ctrl mode = afFlagCoreAtLK P .bands L σ p inst m c ctrl mode := by
  have same (k : KRun) (ctx : ArithmeticContext) : afCutProviderK P .bands L k ctx {} = afProviderK P .bands L k ctx := rfl
  simp only [afCutCoreAtLK, afFlagCoreAtLK, ite_true, same]

private theorem uncutPrinted (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    afCutCoreAtL L {} true inst m c ctrl = afFlagCoreAtL L inst m c ctrl := by
  have same (ctx : ArithmeticContext) : afCutProvider L ctx {} = afProvider L ctx := rfl
  simp only [afCutCoreAtL, afCutCoreFor, afFlagCoreAtL, ite_true, same]

theorem flagCore2_proof : flagCore2_Stmt := by
  intro P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB
  simpa only [uncutKick, uncutPrinted] using
    cutCore2_proof P hP σ p hσ {} true inst m hK hodd c ctrl hc hctrl Q hQ hQB

end Shor.AF.SF17h
