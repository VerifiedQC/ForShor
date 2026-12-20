import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCoreW
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybCells

/-! A comparator-only kick has no controlled transient in the load or
    unload. This proof needs the cut slots themselves, not the plain hybrid
    peak bound. The layout is common; the providers use the actual tree. -/

namespace Shor.AF.SF17h

open KickLower KickForm KickCert KickBoards PhaseProductLowerer QubitCount SF17p
open IR.HRSHybrid IR.HRSHybrid.ShaveKick IR.HRSHybrid.ShaveCert Hybrid
open Quotient.PQ5 (sf_LW)

set_option maxHeartbeats 1200000 in
private theorem comparator_core (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (p : KParams) (h4 : 4 ≤ p.W) (h64 : p.W ≤ 64) (a : Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    let L := ofTreeShaved P t
    let k := cutRunL L k2σK3 p inst Reference.m2048
    let live := measuredBaseAtL L inst Reference.m2048 ∪ regQubitSet k.lay.cat
    let ctrl := PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048
    kW P.negation (afCutCoreAtLK P t L k2σK3 p a flag inst Reference.m2048 c ctrl)
      live live (live.card + k.lay.car.width) := by
  intro L k live ctrl
  let ctx := refContextL L inst Reference.m2048 c ctrl
  obtain ⟨hs, -, -⟩ := PHM.sf_N1 P k2σK3 p inst c hc
  change step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧
    ctx.flag ∉ (ctx.data.grow 1).active.qubits ∧ step3Helper ctx ≠ ctx.flag at hs
  let s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag := ⟨hs.1, hs.2.1, hs.2.2⟩
  have one : ∀ sc g, k2σK3 sc = some g → g = .b2r 0 := by
    intro sc g h
    unfold k2σK3 at h
    split at h <;> first | exact (Option.some.inj h).symm | cases h
  obtain ⟨sub, cat, -, -, apart, ctrlLive, -, mode, fits, widths⟩ :=
    k2hp_N2 P k2σK3 p (.b2r 0) .qftComparator rfl one (by decide) h4 h64 inst hN c hc
  have base : hybridBase ctx ⊆ live := sub
  have car : _root_.Disjoint live (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left apart
  have work : 0 < ctx.work.width := PHM.sf_work_pos P inst Reference.m2048 c ctrl
  have plain := Hybrid.AFP9.afSites_walk L rfl hP (ofTreeShavedFacts P t).peak.walk
    (ofTreeShavedFacts P t).peak.cwalk live
  have qft := Hybrid.AFCut.afCutSlot_walk L rfl hP (ofTreeShavedFacts P t).peak.walk
    (ofTreeShavedFacts P t).peak.cwalk live
  have cmp (b : ℤ) (r : Reg) (hr : regQubitSet r ⊆ hybridBase ctx) :
      sf_LW P.negation (scaledCT (middleK P t L k .qftComparator) b r) live k.lay.car.width :=
    ct_proof P hP t L k .qftComparator (.b2r 0) rfl mode (by decide) fits b r live
      (hr.trans base) cat car (widths r hr)
  have member (cut : Option ℕ) (r : Reg) (hr : regQubitSet r ⊆ hybridBase ctx) :
      sf_LW P.negation (afMemberSlotK P t L k cut r) live k.lay.car.width := by
    cases cut with
    | none => exact cmp 1 r hr
    | some u =>
      exact PW.approxCT_LW mid_proof P hP t L k .qftComparator (.b2r 0) rfl mode
        (by decide) fits u live cat car _ r le_rfl (hr.trans base) (widths r hr)
  have slot (sc : KScope) (hsc : k.σ sc = none) (cut : Option Shor.HybridCut) (r : Reg)
      (hr : regQubitSet r ⊆ hybridBase ctx) :
      sf_LW P.negation (afCutSlotK P t L k sc cut r) live k.lay.car.width := by
    have eq : afCutSlotK P t L k sc cut = Hybrid.AFCut.afCutSlot L cut := by
      have hm : middleK P t L k sc = Hybrid.AFProvider.afMiddle L := by rw [middleK, hsc]
      rcases cut with _ | (u | u | u) <;> simp only [afCutSlotK, Hybrid.AFCut.afCutSlot, hm]
    rw [eq]
    exact PHC.sf_ofWF (qft cut (hr.trans base))
  have site (s : KScope) (hs : k.σ s = none) (x z : Reg) (hx : regQubitSet x ⊆ hybridBase ctx)
      (hz : regQubitSet z ⊆ hybridBase ctx) (hd : Shor.Disjoint x z) :
      PHC.sf_SiteW P.negation live k.lay.car.width (middleK P t L k s) x z := by
    have hm : middleK P t L k s = Hybrid.AFProvider.afMiddle L := by rw [middleK, hs]
    rw [hm]
    exact fun θ => PHC.sf_ofWF ((plain x z hd (hx.trans base) (hz.trans base)).1 θ)
  have sD := data_sub_hybridBase (ctx := ctx)
  have sW := work_sub_hybridBase (ctx := ctx)
  have sC := dataCarry_sub_hybridBase (ctx := ctx)
  have sA := accum_sub_hybridBase (ctx := ctx)
  have sLo := lowWork_sub_hybridBase (ctx := ctx)
  have sHi := highWork_sub_hybridBase (ctx := ctx)
  have sF := flagReg_sub_hybridBase (ctx := ctx)
  obtain ⟨cd, cw, cc⟩ := k2hp_ctrl P inst c
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Hybrid.AFP9.layout_D ctx
  let S := afCutProviderK P t L k ctx a
  have load : sf_LW P.negation S.load live k.lay.car.width := PHC.sf_ofWF
    ((plain _ _ d1 (sD.trans base) (sW.trans base)).2 ctx.ctrl _ cd cw ctrlLive)
  have subtract : sf_LW P.negation S.subtract live k.lay.car.width := PHC.sf_ofWF
    ((plain _ _ d2 (sW.trans base) (sC.trans base)).1 _)
  have unload : sf_LW P.negation S.unload live k.lay.car.width := PHC.sf_ofWF
    ((plain _ _ d3 (sC.trans base) (sW.trans base)).2 ctx.ctrl _ cc cw ctrlLive)
  have mw : ∀ q ∈ ctx.work.active.qubits, q ∈ live := fun _ h => base (work_mem_hybridBase h)
  have mF := base flag_mem_hybridBase
  have mT := base dataTop_mem_hybridBase
  have m4 := base step4Helper_mem_hybridBase
  have h1 := slot .qftWork rfl a.t1 _ sW
  have h2 := slot .qftData rfl a.t2 _ sC
  have h5 := slot .qftWork rfl a.t5 _ sW
  apply kW_of_LW
  unfold afCutCoreAtLK
  dsimp only
  rw [dite_eq_left hs]
  cases flag with
  | false =>
    have wide := wide_sub_hybridBase work s
    exact PHC.sf_coreFor (S := S) (s := s) mw (mw _ (step3Helper_mem_work ctx work)) mF
      (wide.trans base) mT m4 h1 load h2 subtract (member a.wide _ wide) (member a.carry _ sC)
      (site .hybridSite (by rfl) _ _ sF sC d4) (member a.accum _ sA) (cmp _ _ sLo) (member a.low _ sLo)
      (site .step4 (by rfl) _ _ sHi sA d6) (site .step4 (by rfl) _ _ sLo sA d5) h5 unload
  | true =>
    have wide := flagWordOf_sub_hybridBase (ctx := ctx)
    exact PW.sf_coreForFlag (S := S) (s := s) mw mF (wide.trans base) mT m4 h1 load h2 subtract
      (member a.wide _ wide) (member a.carry _ sC) (site .hybridSite (by rfl) _ _ sF sC d4) (member a.accum _ sA)
      (cmp _ _ sLo) (member a.low _ sLo) (site .step4 (by rfl) _ _ sHi sA d6)
      (site .step4 (by rfl) _ _ sLo sA d5) h5 unload

/-- Comparator-only B2r, measured tree cut hybrid. The carries give an upper
    bound, not a claim that a particular comparator call reaches the cap. -/
theorem tree_cut_comparator_peak_le (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (p : KParams) (h4 : 4 ≤ p.W) (h64 : p.W ≤ 64) (a : Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let k := cutRunL L k2σK3 p inst Reference.m2048
    (afCutMeasuredHybridLK P t L k2σK3 p a flag inst Reference.m2048).peakQubitsFor P.negation
      (measuredBaseAtL L inst Reference.m2048 ∪ regQubitSet k.lay.cat) ≤ 4399 + p.W + (p.W - 2) := by
  intro L k
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
  let ctrl := PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048
  let live := measuredBaseAtL L inst Reference.m2048 ∪ regQubitSet k.lay.cat
  let n := Reference.referenceXWidth inst
  have layout : k.lay = KLayout.above (layoutTop RL) p.W (p.W - 2) none := rfl
  have cat : regSize k.lay.cat = p.W := by rw [layout]; exact regSize_interval _ _
  have car : k.lay.car.width = p.W - 2 := by rw [layout]; exact sf_width_interval_lk _ _
  have disj : _root_.Disjoint (measuredBaseAtL L inst Reference.m2048) (regQubitSet k.lay.cat) := by
    apply Finset.disjoint_left.mpr
    intro q hb hc
    have lt : q < layoutTop RL := k2_measuredBaseK_lt P inst Reference.m2048 q hb
    have ge : layoutTop RL ≤ q := SF16.lk_hybrid_hB P k2σK3 p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr (mem_regQubitSet.mp hc))))
    exact (not_lt_of_ge ge) lt
  have card : live.card = 4399 + p.W := by
    have base : (measuredBaseAtL L inst Reference.m2048).card = 4399 := Hybrid.AFP15.tree_base_card P t inst hN
    unfold live
    rw [Finset.card_union_of_disjoint disj, base, card_regQubitSet, cat]
  let ctx := refContextL L inst Reference.m2048 1 ctrl
  have sub : hybridBase ctx ⊆ live := Finset.subset_union_left
  have ctrlLive : ctrl ∈ live := sub ctrl_mem_hybridBase
  have dataLive : ∀ q ∈ RL.data.active.qubits, q ∈ live := fun _ h => sub (data_sub_hybridBase (mem_regQubitSet.mpr h))
  let U := fun j => afCutCoreAtLK P t L k2σK3 p a flag inst Reference.m2048
    (inst.a ^ (2 ^ (n - 1 - j)) % inst.N) ctrl
  have bound (j : ℕ) : kW P.negation (U j) live live (live.card + k.lay.car.width) :=
    comparator_core P t hP p h4 h64 a flag inst hN _ (Readout.coprime_pow_mod _ _ inst.coprime _)
  let e := fun j => peak (scratchFor P.negation) (U j) true live - live.card
  have rounds : ∀ j < n, Readout.MFact P (.unitary (U j)) live live (live.card + e j) := by
    intro j _
    refine ⟨(bound j).1, ?_⟩
    exact (Nat.add_sub_of_le (PHM.sf_N3a (scratchFor P.negation) (U j) true live)).symm
  have walk := Readout.MFact.seq (Hybrid.initY1Low_fact (P := P) dataLive)
    (Hybrid.lowRounds_fact (P := P) U e ctrlLive n rounds)
  have upper : (Finset.range n).sup e ≤ k.lay.car.width := by
    refine Finset.sup_le fun j _ => ?_
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact (bound j).2)
  have eq : (afCutMeasuredHybridLK P t L k2σK3 p a flag inst Reference.m2048).peakQubitsFor P.negation live =
      live.card + max 0 ((Finset.range n).sup e) := walk.2
  rw [eq, card, Nat.zero_max, ← car]
  exact Nat.add_le_add_left upper _

/-- The policy board is the `.bands` instance of this lowerer. -/
theorem cut_comparator_peak_le (P : ShorLoweringPolicy) (hP : P.Admissible)
    (p : KParams) (h4 : 4 ≤ p.W) (h64 : p.W ≤ 64) (a : Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let k := cutRunL L k2σK3 p inst Reference.m2048
    (afCutMeasuredHybridLK P .bands L k2σK3 p a flag inst Reference.m2048).peakQubitsFor P.negation
      (measuredBaseAtL L inst Reference.m2048 ∪ regQubitSet k.lay.cat) ≤ 4399 + p.W + (p.W - 2) :=
  tree_cut_comparator_peak_le P .bands hP p h4 h64 a flag inst hN

end Shor.AF.SF17h
