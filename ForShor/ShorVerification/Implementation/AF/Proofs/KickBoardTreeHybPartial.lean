import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTree
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybMixed
import ForShor.ShorVerification.Submission.ShaveKickCutCert

/-!
# Measured tree hybrid with partial kick scopes

The layout-only facts in K2_20e/f carry over definitionally. Slot walks use
the tree compiler's zero-reserve walks for plain sites and K2_20f's loose-fit
lemmas for kicked sites, composed by Q20b's tree walk helpers. The ordinary Step 3 and no cuts give exactly the
corresponding #17h round, but its constant-scope walk is not assumed here.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid

variable (tree : ShorLoweringTree)

theorem uncut_tree_measured (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode) :
    afCutMeasuredHybridLK P tree (ofTreeShaved P tree) σ p {} false inst m mode =
      afTreeMeasuredHybridK P tree σ p inst m mode := rfl

/- Reference registers, catalyst layout and widths only. -/
private theorem k2hm_N2Tq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64) (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N)
    (c : ℕ) (hc : Nat.Coprime c inst.N) :
    let k := treeHybridRun P tree σ p inst Reference.m2048
    let L0 := sfL0Tq tree P σ p inst
    let ctx := sfCtxTq tree P inst c
    hybridBase ctx ⊆ L0 ∧ regQubitSet k.lay.cat ⊆ L0 ∧ k.lay.tFresh = true ∧ k.lay.t ∉ L0 ∧
      _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) ∧ ctx.ctrl ∈ L0 ∧ 0 < k.lay.car.width ∧
      k.mode = .gadget ∧ (∀ s g, σ s = some g → k2LooseFits g k.p k.lay) ∧
      (∀ r : Reg, regQubitSet r ⊆ hybridBase ctx → r.width < bigMstar) :=
  k2hm_N2 P σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc

/-- All fourteen slots, with the selected form and actual carry width at each site. -/
private theorem k2hm_N4Tq (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form)
    (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    ∃ t : CoreTerms,
      sf_WalksAtTq (afProviderK P tree (ofTreeShaved P tree) (treeHybridRun P tree σ p inst Reference.m2048) (sfCtxTq tree P inst c))
        (sfCtxTq tree P inst c) P.negation (sfL0Tq tree P σ p inst) t ∧
      (t.load ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.qft1 ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.qft2 ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.subtract ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.cmpWide ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.cmpCarry ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.site3 ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.cmpAccum ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.site4Low ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLowM ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLow ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.site4High ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.unload ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width ∧
       t.qft5 ≤ k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width) := by
  obtain ⟨hsub, hcat, htF, htL, hdisj, hctrl, hcar, hmode, hfitL, hwid⟩ :=
    k2hm_N2Tq tree P σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  obtain ⟨hd1, hwork⟩ := sf4_dimsTq tree P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P tree) inst Reference.m2048)
  obtain ⟨c1, c2, c3⟩ := k2hp_ctrl P inst c
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Hybrid.AFP9.layout_D (sfCtxTq tree P inst c)
  set k := treeHybridRun P tree σ p inst Reference.m2048 with hk
  set ctx := sfCtxTq tree P inst c with hctx
  set L0 := sfL0Tq tree P σ p inst with hL0d
  have hPW : PhaseProductLowerer.PlanWalk (ofTreeShaved P tree) AF.zeroWalk := (ofTreeShavedFacts P tree).peak.walk
  have hCW : PhaseProductLowerer.CPlanWalk (ofTreeShaved P tree) AF.zeroWalk := (ofTreeShavedFacts P tree).peak.cwalk
  have hN0 : (ofTreeShaved P tree).need = AF.zeroNeed := rfl
  have hP0 : (ofTreeShaved P tree).policy.Admissible := hP
  have hcarD : _root_.Disjoint L0 (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
  have ct : ∀ s a r, regQubitSet r ⊆ hybridBase ctx →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width else 0), WalkFact (scratchFor P.negation) L0
        (scaledCT (middleK P tree (ofTreeShaved P tree) k s) a r) e := by
    intro s a r hr
    cases hs : σ s with
    | none =>
      have e : middleK P tree (ofTreeShaved P tree) k s = Hybrid.AFProvider.afMiddle (ofTreeShaved P tree) := by
        unfold middleK; rw [show k.σ s = none from hs]
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [e]
      exact Hybrid.AFP9.scaledCT_afMiddle_walk (ofTreeShaved P tree) hN0 hP0 hPW hCW L0 a _ r le_rfl (hr.trans hsub)
    | some g =>
      simp only [Option.isSome_some, ite_true]
      exact sf_N3bTq _ _ _ _ (ct_proofL P hP tree (ofTreeShaved P tree) k s g hs hmode (h3 s g hs) (hfitL s g hs) a r L0
        (hr.trans hsub) hcat hcarD (hwid r hr))
  have rt : ∀ s (ctl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      (∀ c', ctl = some c' → c' ∈ L0 ∧ c' ∉ x.qubits ∧ c' ∉ z.qubits) → Shor.Disjoint x z →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width + (if ctl.isSome then 1 else 0) else 0),
        WalkFact (scratchFor P.negation) L0 (rootK P tree (ofTreeShaved P tree) k s ctl phi x z) e := by
    intro s ctl phi x z hx hz hcl hxz
    cases hs : σ s with
    | none =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      have hw := Hybrid.AFP9.afSites_walk (ofTreeShaved P tree) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)
      cases ctl with
      | none =>
        have e : rootK P tree (ofTreeShaved P tree) k s none phi x z =
            AF.lowerPhaseProdUsingAF (ofTreeShaved P tree) phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.1 phi
      | some c' =>
        obtain ⟨h1, h2, h3⟩ := hcl c' rfl
        have e : rootK P tree (ofTreeShaved P tree) k s (some c') phi x z =
            AF.lowerCPhaseProdUsingAF (ofTreeShaved P tree) c' phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.2 c' phi h2 h3 h1
    | some g =>
      simp only [Option.isSome_some, ite_true]
      exact sf_N3bTq _ _ _ _ (root_proofL P hP tree (ofTreeShaved P tree) k s g hs hmode (h3 s g hs) (hfitL s g hs) htF
        ctl phi x z L0
        (hx.trans hsub) (hz.trans hsub) (fun c' h => (hcl c' h).1) htL hcat hdisj (fun _ => ⟨hwid x hx, hwid z hz⟩))
  have md : ∀ (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx → Shor.Disjoint x z →
      2 ≤ z.width → ∃ e ≤ (if (σ .hybridSite).isSome then k.lay.car.width else 0), ∀ θ : Angle,
        WalkFact (scratchFor P.negation) L0 (middleK P tree (ofTreeShaved P tree) k .hybridSite x z θ) e := by
    intro x z hx hz hxz hzw
    cases hs : σ .hybridSite with
    | none =>
      refine ⟨0, Nat.zero_le _, fun θ => ?_⟩
      have e : middleK P tree (ofTreeShaved P tree) k .hybridSite = Hybrid.AFProvider.afMiddle (ofTreeShaved P tree) := by
        unfold middleK; rw [show k.σ .hybridSite = none from hs]
      rw [e]
      exact (Hybrid.AFP9.afSites_walk (ofTreeShaved P tree) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)).1 θ
    | some g =>
      simp only [Option.isSome_some, ite_true]
      refine ⟨if x.width = 0 then 0 else k.lay.car.width, by split <;> omega, fun θ => ?_⟩
      exact sf4_mid_walkL P hP tree (ofTreeShaved P tree) k .hybridSite g hs hmode (h3 _ g hs) (hfitL _ g hs) x z θ L0
        (hx.trans hsub) (hz.trans hsub) hcat hcarD (fun _ => ⟨hwid x hx, hwid z hz⟩) hzw hcar
  have hdc : (dataCarry ctx).qubits = ctx.data.active.qubits ++ [dataTop ctx] := dataCarry_qubits ctx
  have hzC : 2 ≤ (dataCarry ctx).width := by
    show 2 ≤ (dataCarry ctx).qubits.length
    rw [hdc]; simp only [List.length_append, List.length_singleton]
    have : regSize ctx.data.active = ctx.data.active.qubits.length := rfl
    have h1 : 1 ≤ regSize ctx.data.active := hd1
    omega
  have hzA : 2 ≤ (coreLayout ctx).accum.width := by
    show 2 ≤ (coreLayout ctx).accum.qubits.length
    rw [Layout.accum_qubits]; simp only [List.length_append, List.length_singleton]
    have : regSize ctx.data.active = ctx.data.active.qubits.length := rfl
    show 2 ≤ ctx.data.active.qubits.length + 1
    have h1 : 1 ≤ regSize ctx.data.active := hd1
    omega
  have sD : regQubitSet ctx.data.active ⊆ hybridBase ctx := data_sub_hybridBase
  have sW : regQubitSet ctx.work.active ⊆ hybridBase ctx := work_sub_hybridBase
  have sC : regQubitSet (dataCarry ctx) ⊆ hybridBase ctx := dataCarry_sub_hybridBase
  have sWide : regQubitSet (wideOf ctx) ⊆ hybridBase ctx := wideOf_sub_hybridBase hwork
  have sA : regQubitSet (coreLayout ctx).accum ⊆ hybridBase ctx := accum_sub_hybridBase
  have sLo : regQubitSet (coreLayout ctx).lowWork ⊆ hybridBase ctx := lowWork_sub_hybridBase
  have sHi : regQubitSet (coreLayout ctx).highWork ⊆ hybridBase ctx := highWork_sub_hybridBase
  have sF : regQubitSet (qubitReg ctx.flag) ⊆ hybridBase ctx := flagReg_sub_hybridBase
  obtain ⟨eq1, bq1, wq1⟩ := ct .qftWork 1 _ sW
  obtain ⟨eq2, bq2, wq2⟩ := ct .qftData 1 _ sC
  obtain ⟨eq5, bq5, wq5⟩ := ct .qftWork 1 _ sW
  obtain ⟨ecw, bcw, wcw⟩ := ct .qftComparator 1 _ sWide
  obtain ⟨ecc, bcc, wcc⟩ := ct .qftComparator 1 _ sC
  obtain ⟨eca, bca, wca⟩ := ct .qftComparator 1 _ sA
  obtain ⟨ecm, bcm, wcm⟩ := ct .qftComparator (-(oddPart ctx : ℤ)) _ sLo
  obtain ⟨ecl, bcl, wcl⟩ := ct .qftComparator 1 _ sLo
  obtain ⟨eld, bld, wld⟩ := rt .step1 (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) _ _ sD sW
    (fun c' h => by cases h; exact ⟨hctrl, c1, c2⟩) d1
  obtain ⟨esb, bsb, wsb⟩ := rt .step2 none (step2Coefficient ctx.N ctx.data ctx.work) _ _ sW sC
    (fun c' h => by cases h) d2
  obtain ⟨eul, bul, wul⟩ := rt .step5 (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) _ _ sC sW
    (fun c' h => by cases h; exact ⟨hctrl, c3, c2⟩) d3
  obtain ⟨e3, b3, w3⟩ := md (qubitReg ctx.flag) (dataCarry ctx) sF sC d4 hzC
  obtain ⟨e4l, b4l, w4l⟩ := md (coreLayout ctx).lowWork (coreLayout ctx).accum sLo sA d5 hzA
  obtain ⟨e4h, b4h, w4h⟩ := md (coreLayout ctx).highWork (coreLayout ctx).accum sHi sA d6 hzA
  refine ⟨CoreTerms.mk eld eq1 eq2 esb ecw ecc e3 eca e4l ecm ecl e4h eul eq5,
    ⟨wq1, wq2, wq5, wcw, wcc, wca, wcm, wcl, w3, w4l, fun _ => w4h, wld, wsb, wul⟩, ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    at bld bul bsb
  exact ⟨le_trans bld (k2hE_root (by simp) _), le_trans bq1 (k2hE_slot (by simp) _),
    le_trans bq2 (k2hE_slot (by simp) _), le_trans bsb (k2hE_slot (by simp) _),
    le_trans bcw (k2hE_slot (by simp) _), le_trans bcc (k2hE_slot (by simp) _),
    le_trans b3 (k2hE_slot (by simp) _), le_trans bca (k2hE_slot (by simp) _),
    le_trans b4l (k2hE_slot (by simp) _), le_trans bcm (k2hE_slot (by simp) _),
    le_trans bcl (k2hE_slot (by simp) _), le_trans b4h (k2hE_slot (by simp) _),
    le_trans bul (k2hE_root (by simp) _), le_trans bq5 (k2hE_slot (by simp) _)⟩

section SF56
open Shor.AF.Quotient.PQ5 (sf_C2_N4b_eq)
open SF17

set_option exponentiation.threshold 4100 in
/-- Lane K's `sf_N5` with the load kicked, mixed scope map: the kicked load reaches `carries + 1`. -/
private theorem k2hm_N5Tq (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (f : Form) (hs1 : σ .step1 = some f) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (scratchFor P.negation)
      (sfL0Tq tree P σ p inst)
      (afProviderK P tree (ofTreeShaved P tree) (treeHybridRun P tree σ p inst Reference.m2048) (sfCtxTq tree P inst c)).load
      ((treeHybridRun P tree σ p inst Reference.m2048).lay.car.width + 1) := by
  have hf : f ≠ .b3 := h3 _ _ hs1
  obtain ⟨hsub, hcatL, hfresh, htL, hdisj, hctrlL, hcar0, hmode, hfitL, hwid⟩ :=
    k2hm_N2Tq tree P σ p .step1 f hs1 h3 hW4 hW inst h2048 c hc
  have hN : 2 ^ 2047 ≤ inst.N := h2048.1
  have hd2 : 2 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by
      have : (2:ℕ) ^ 2 ≤ 2 ^ 2047 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega)
  have hxw : 2 ≤ (sfCtxTq tree P inst c).data.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width (L := ofTreeShaved P tree) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P tree) inst
      Reference.m2048).data.active
    rw [this]; exact hd2
  have hzw : 2 ≤ (sfCtxTq tree P inst c).work.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (L := ofTreeShaved P tree) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P tree) inst
      Reference.m2048).work.active
    rw [this]; omega
  set k := treeHybridRun P tree σ p inst Reference.m2048 with hk
  have hxL : regQubitSet (sfCtxTq tree P inst c).data.active ⊆ sfL0Tq tree P σ p inst :=
    data_sub_hybridBase.trans hsub
  have hzL : regQubitSet (sfCtxTq tree P inst c).work.active ⊆ sfL0Tq tree P σ p inst :=
    work_sub_hybridBase.trans hsub
  have hB : B2uWidthsOK f (sfCtxTq tree P inst c).data.active.width (sfCtxTq tree P inst c).work.active.width :=
    fun _ => ⟨hwid _ data_sub_hybridBase, hwid _ work_sub_hybridBase⟩
  have hT := regQubitSet_interval_one k.lay.t
  set L0 := sfL0Tq tree P σ p inst with hL0
  have hdisjT : _root_.Disjoint L0 (regQubitSet (Reg.interval k.lay.t 1)) := by
    rw [hT]; exact Finset.disjoint_singleton_right.mpr htL
  have hL' : L0 ⊆ L0 ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
  have hcarU : _root_.Disjoint (L0 ∪ regQubitSet (Reg.interval k.lay.t 1)) (regQubitSet k.lay.car) := by
    rw [hT]; exact hdisj
  have hg := sf_usingOps_LWEqL P hP tree k f hf (hfitL _ _ hs1) k.lay.t (some (sfCtxTq tree P inst c).ctrl)
    (step1Coefficient (sfCtxTq tree P inst c).c (sfCtxTq tree P inst c).N) (sfCtxTq tree P inst c).data.active
    (sfCtxTq tree P inst c).work.active (L0 ∪ regQubitSet (Reg.interval k.lay.t 1))
    (hxL.trans hL') (hzL.trans hL')
    (fun c' h => by cases h; exact ⟨hL' hctrlL, by rw [hT]; simp⟩) (hcatL.trans hL') hcarU hB hxw hzw hcar0
  have e : (afProviderK P tree (ofTreeShaved P tree) k (sfCtxTq tree P inst c)).load = inWindow (Reg.interval k.lay.t 1)
      (opsLow (.gadget k.p k.lay) (usingOps P tree (f.config k.p k.lay.t) (some (sfCtxTq tree P inst c).ctrl)
        (step1Coefficient (sfCtxTq tree P inst c).c (sfCtxTq tree P inst c).N) (sfCtxTq tree P inst c).data.active
        (sfCtxTq tree P inst c).work.active)) := by
    have e0 : (afProviderK P tree (ofTreeShaved P tree) k (sfCtxTq tree P inst c)).load = rootK P tree (ofTreeShaved P tree) k .step1 (some (sfCtxTq tree P inst c).ctrl) (step1Coefficient (sfCtxTq tree P inst c).c (sfCtxTq tree P inst c).N) (sfCtxTq tree P inst c).data.active (sfCtxTq tree P inst c).work.active := rfl
    rw [e0]
    unfold rootK; rw [show k.σ .step1 = some f from hs1]
    simp only [real_gadget k f hf hmode, Option.isSome_some, ite_true, KRun.tWindow, hfresh, hmode,
      Bool.true_and]
    simp only [show (KMode.gadget == KMode.gadget) = true from rfl, ite_true]
  rw [e]
  have h := sf_C2_N4b_eq (Reg.interval k.lay.t 1) _ L0 _ hdisjT hg
  have hr : regSize (Reg.interval k.lay.t 1) = 1 := regSize_interval _ _
  rw [hr] at h
  exact WalkFact.of_forward h.2.1 (by rw [h.2.2]; omega) h.1
end SF56

/-- **One round of the measured hybrid, mixed scope map.** It returns its live set and peaks at most
`k2hE σ car` above it; when the load is kicked it reaches `car + 1`. -/
private theorem k2hm_coreTq (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form)
    (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    let ctrl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P tree) inst Reference.m2048
    let L0 := measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet (treeHybridRun P tree σ p inst Reference.m2048).lay.cat
    kW P.negation (afTreeCoreAtK P tree σ p inst Reference.m2048 c ctrl) L0 L0 (L0.card + k2hE σ (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width) ∧
      ((σ .step1).isSome → L0.card + ((treeHybridRun P tree σ p inst Reference.m2048).lay.car.width + 1) ≤
        peak (scratchFor P.negation) (afTreeCoreAtK P tree σ p inst Reference.m2048 c ctrl) true L0) := by
  obtain ⟨hs, hcore, hbase⟩ := sf_N1Tq tree P σ p inst c hc
  obtain ⟨t, hW', hB⟩ := k2hm_N4Tq tree P hP σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  obtain ⟨hsub, -, -, -, -, -, -, -, -, -⟩ := k2hm_N2Tq tree P σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  have hwork : 0 < (sfCtxTq tree P inst c).work.width := sf_work_posTq tree P inst Reference.m2048 c _
  have hw := sf_N3cTq _ _ P.negation t _ hsub hW' ⟨hs.1, hs.2.1, hs.2.2⟩ hwork
  obtain ⟨hup, hlo⟩ := sf_N3dTq t (coreLayout (sfCtxTq tree P inst c)).highWork _ hB
  intro ctrl L0
  have hL0 : L0 = sfL0Tq tree P σ p inst := rfl
  rw [hL0, hcore]
  have w := hw true
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · rw [w.2.1]; omega
  · intro h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h1
    have h5 := k2hm_N5Tq tree P hP σ p g hg h3 hW4 hW inst h2048 c hc
    have hload : t.load = (treeHybridRun P tree σ p inst Reference.m2048).lay.car.width + 1 := by
      have a := (hW'.load true).2.1
      have b := (h5 true).2.1
      omega
    rw [w.2.1]; omega

/-- **The measured hybrid kick board at 2048, mixed scope map**: any σ with no AF-B3 scope and at least one kicked
scope (every tree and admissible policy, `4 ≤ W ≤ 64`, every 2048-bit instance). The base is the printed base plus the run's
catalyst. Lower: the kicked load's window. Upper: `k2hE σ car`. -/
theorem tree_hybrid_measured_mixed (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope)
    (f0 : Form) (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let k := treeHybridRun P tree σ p inst Reference.m2048
    let Q := MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P tree σ p inst Reference.m2048)
      (measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet k.lay.cat)
    4399 + regSize k.lay.cat + (if (σ .step1).isSome then k.lay.car.width + 1 else 0) ≤ Q ∧
      Q ≤ 4399 + regSize k.lay.cat + k2hE σ k.lay.car.width := by
  intro k Q
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P tree) inst Reference.m2048 with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P tree) inst Reference.m2048 with hctrl
  set ctx := refContextL (ofTreeShaved P tree) inst Reference.m2048 1 ctrl with hctx
  set L0 := measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hbase : measuredBaseKTree P tree inst Reference.m2048 = hybridBase ctx := rfl
  have hcatTop : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q := fun q hq =>
    SF16.lk_hybrid_hBTq tree P σ p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr ((QubitCount.mem_regQubitSet).1 hq))))
  have hdisj : _root_.Disjoint (measuredBaseKTree P tree inst Reference.m2048) (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 : q < layoutTop RL := k2_measuredBaseK_ltTq tree P inst Reference.m2048 q hq
    have h2 : layoutTop RL ≤ q := hcatTop q hq2
    omega
  have hcard : L0.card = 4399 + regSize k.lay.cat := by
    rw [hL0, Finset.card_union_of_disjoint hdisj, QubitCount.card_regQubitSet]
    have := Hybrid.AFP15.tree_base_card P tree inst hN
    exact congrArg (· + regSize k.lay.cat) this
  have hctrlL : ctrl ∈ L0 := Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inl rfl))
  have hyL : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := fun q hq =>
    Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inr (Or.inr (Or.inl hq))))
  set U : ℕ → LowGate := fun j => afTreeCoreAtK P tree σ p inst Reference.m2048
    (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl .gadget with hU
  have hR : ∀ j, kW P.negation (U j) L0 L0 (L0.card + k2hE σ k.lay.car.width) ∧
      ((σ .step1).isSome → L0.card + (k.lay.car.width + 1) ≤ peak (scratchFor P.negation) (U j) true L0) :=
    fun j => k2hm_coreTq tree P hP σ p s0 f0 hs0 h3 hW4 hW64 inst hN _
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
  set e : ℕ → ℕ := fun j => peak (scratchFor P.negation) (U j) true L0 - L0.card with he
  have hM : ∀ j < Reference.referenceXWidth inst, Readout.MFact P (.unitary (U j)) L0 L0 (L0.card + e j) := by
    intro j _
    refine ⟨(hR j).1.1, ?_⟩
    have := sf_N3aTq (scratchFor P.negation) (U j) true L0
    show peak (scratchFor P.negation) (U j) true L0 = L0.card + (peak (scratchFor P.negation) (U j) true L0 - L0.card)
    omega
  have hF := Readout.MFact.seq (Hybrid.initY1Low_fact (P := P) hyL)
    (Hybrid.lowRounds_fact (P := P) U e hctrlL (Reference.referenceXWidth inst) hM)
  have hpk : Q = L0.card + max 0 ((Finset.range (Reference.referenceXWidth inst)).sup e) := hF.2
  have hx0 : Reference.referenceXWidth inst ≠ 0 := by
    have := PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P tree) inst Reference.m2048
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width] at this
    exact Nat.pos_iff_ne_zero.1 this
  have hup : (Finset.range (Reference.referenceXWidth inst)).sup e ≤ k2hE σ k.lay.car.width :=
    Finset.sup_le fun j _ => by
      have := (hR j).1.2
      show peak (scratchFor P.negation) (U j) true L0 - L0.card ≤ _
      omega
  have h0 : e 0 ≤ (Finset.range (Reference.referenceXWidth inst)).sup e :=
    Finset.le_sup (Finset.mem_range.2 (Nat.pos_of_ne_zero hx0))
  refine ⟨?_, by rw [hpk, ← hcard]; omega⟩
  rw [hpk, ← hcard]
  split
  · rename_i h1
    have := (hR 0).2 h1
    have h0' : e 0 = peak (scratchFor P.negation) (U 0) true L0 - L0.card := rfl
    omega
  · omega

/-- **The measured hybrid kick board at 2048, partial scope map** (every tree and admissible policy, `4 ≤ W ≤ 64`, every
2048-bit instance; the kicked scopes share one non-AF-B3 form). The base is the printed base plus the run's
catalyst. Lower: the kicked load's window. Upper: `k2hE σ car`. -/
theorem tree_hybrid_measured_partial (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form)
    (s0 : KScope) (hs0 : σ s0 = some f) (hone : ∀ s g, σ s = some g → g = f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let k := treeHybridRun P tree σ p inst Reference.m2048
    let Q := MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P tree σ p inst Reference.m2048)
      (measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet k.lay.cat)
    4399 + regSize k.lay.cat + (if (σ .step1).isSome then k.lay.car.width + 1 else 0) ≤ Q ∧
      Q ≤ 4399 + regSize k.lay.cat + k2hE σ k.lay.car.width := by
  exact tree_hybrid_measured_mixed tree P hP σ p s0 f hs0
    (fun s g hg => by rw [hone s g hg]; exact hf) hW4 hW64 inst hN

/-- An active Step 1 attains the upper bound, including a B2u load in a
    mixed run with the wider B2r carry register. -/
theorem tree_hybrid_measured_load (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (f : Form) (hs : σ .step1 = some f)
    (hn : ∀ s g, σ s = some g → g ≠ .b3) (h4 : 4 ≤ p.W) (h64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let k := treeHybridRun P tree σ p inst Reference.m2048
    MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P tree σ p inst Reference.m2048)
      (measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet k.lay.cat) =
      4399 + regSize k.lay.cat + (k.lay.car.width + 1) := by
  obtain ⟨lo, hi⟩ := tree_hybrid_measured_mixed tree P hP σ p .step1 f hs hn h4 h64 inst hN
  have hE (n : ℕ) : k2hE σ n = n + 1 := by
    simp only [k2hE, k2hrK, hs, Option.isSome_some, Bool.true_or, ite_true]
    split <;> omega
  rw [hE] at hi
  simp only [hs, Option.isSome_some, ite_true] at lo
  exact le_antisymm hi lo

end Shor.AF.SF17p
