import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSkel

/-!
# The J5 kick board peaks: the two 2048-bit layout nodes (P-AF17pJ run 1, promoted by lane K)

`Shor.SF17pJ.sf_setupSC`, `sf_setupCoh` are the run's theorems, verbatim (`sf_runs/P-AF17pJ/run1/lean/Final.lean`). The
run stated them from the package prose (the node `Prop`s were judge-side only); the bridges at the end derive lane K's
node statements `SF17p.setupSC_Stmt`, `setupCoh_Stmt` from them.
-/

/-!
# Skeleton for P-AF17pJ: `thm:setupSC`, `thm:setupCoh`

The exact `setupSC` / `setupCoh` Props are judge-side; these statements are RECONSTRUCTED from the claim prose.
All objects are the workbench's (`j5Run`, `scratchHost`, `allocateReferenceLayout`, `ReferenceAF.allocateLayout`,
`orderFindingBaseSetSC`, `ReferenceAF.baseSet`, `QubitCount.MulSpace`, `KickLower.bigMstar`, ...).

Notes on the reconstruction:
* No `ScopesOK` hypothesis, no oddness hypothesis, no `LayoutOK` hypothesis (derivable from `ReferenceAF.layoutOK`).
* "Catalyst fit" is stated as `regQubitSet cat ⊆ L0` and `Disjoint (L0 ∪ reserves) (regQubitSet car)`; the widths
  of `cat`/`car` are not stated (they depend on `σ`).
* The three reserves are `(data.grow 1).reserve`, `work.reserve`, `scratch.reserve`.
* The run's transient is `k.lay.t` (a `ℕ`); "live" is `k.lay.t ∈ L0`, and it equals `scratchHost RL`.
* Coherent: "exponent register live" is `regQubitSet RL.x.active ⊆ L0`; its reserve is `regQubitSet RL.x.reserve`.
-/

namespace Shor.SF17pJ

open Shor.AF Shor.AF.KickLower Shor.AF.KickBoards PhaseProductLowerer

theorem sf17pj_interval_mem {lo n q : ℕ} : q ∈ (Reg.interval lo n).qubits ↔ lo ≤ q ∧ q < lo + n := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - lo, by omega, by omega⟩

theorem sf17pj_top (RL : _root_.Shor.Reference.ReferenceShorLayout) (q : ℕ)
    (h : q ∈ QubitCount.ownSet RL.x ∨ q ∈ QubitCount.ownSet RL.data ∨
      q ∈ QubitCount.ownSet RL.work ∨ q ∈ QubitCount.ownSet RL.scratch ∨ q = RL.flag) :
    q < KickBoards.layoutTop RL := by
  apply SF16.sf_layoutTop_gt
  simp only [QubitCount.ownSet, Finset.mem_union, QubitCount.mem_regQubitSet, ExtReg.ownedQubits,
    List.mem_append] at h ⊢
  tauto

theorem sf17pj_mul_union {D W S : ExtReg} {flag ctrl : ℕ} {B C : Finset ℕ}
    (h : QubitCount.MulSpace D W S flag ctrl B)
    (hd : _root_.Disjoint C (regQubitSet (D.grow 1).reserve))
    (hw : _root_.Disjoint C (regQubitSet W.reserve))
    (hs : _root_.Disjoint C (regQubitSet S.reserve)) :
    QubitCount.MulSpace D W S flag ctrl (B ∪ C) :=
  { ctrl_mem := Finset.mem_union_left _ h.ctrl_mem
    flag_mem := Finset.mem_union_left _ h.flag_mem
    data_live := h.data_live.trans Finset.subset_union_left
    work_live := h.work_live.trans Finset.subset_union_left
    scratch_live := h.scratch_live.trans Finset.subset_union_left
    data_res := Finset.disjoint_union_left.2 ⟨h.data_res, hd⟩
    work_res := Finset.disjoint_union_left.2 ⟨h.work_res, hw⟩
    scratch_res := Finset.disjoint_union_left.2 ⟨h.scratch_res, hs⟩
    data_work := h.data_work
    data_scratch := h.data_scratch
    work_scratch := h.work_scratch }


/-- **thm:setupSC.** The semiclassical 2048-bit layout. -/
theorem sf_setupSC (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hW4 : 4 ≤ p.W) (_hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    let c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    let k := j5Run σ p RL
    let L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat
    QubitCount.MulSpace RL.data RL.work RL.scratch RL.flag c L0 ∧
    k.lay.t ∈ L0 ∧ k.lay.t = scratchHost RL ∧
    regQubitSet k.lay.cat ⊆ L0 ∧
    _root_.Disjoint
      (L0 ∪ (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
        regQubitSet RL.scratch.reserve))
      (regQubitSet k.lay.car) ∧
    regSize (RL.data.grow 1).active < bigMstar ∧
    regSize RL.work.active < bigMstar ∧
    regSize RL.scratch.active < bigMstar ∧
    2 ≤ regSize RL.work.active ∧ 2 ≤ regSize RL.scratch.active ∧
    L0.card = 8796 + regSize k.lay.cat ∧
    0 < regSize RL.x.active ∧ 0 < regSize RL.data.active := by
  intro RL c k L0
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048
  have hsc : SemiclassicalLayout c RL.data RL.work RL.scratch RL.flag :=
    PhaseProductLowerer.Reference.referenceSemiclassicalLayout (ofPolicyShaved P) inst
      _root_.Shor.Reference.m2048
  have hmod : ModMulCircuitWorkspaceOK RL.data RL.work := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  have hxpos : 0 < regSize RL.x.active :=
    PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hdw : regSize RL.data.active = 2048 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ inst _).trans hdW
  have hww : regSize RL.work.active = 2347 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_work_width _ inst _).trans hwW
  have hsw : regSize RL.scratch.active = 4398 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width _ inst _).trans hsW
  have hcap1 : RL.data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hdg : regSize (RL.data.grow 1).active = 2049 := by
    have := ExtReg.width_grow RL.data 1 hcap1
    show (RL.data.grow 1).width = 2049
    rw [this]; show regSize RL.data.active + 1 = 2049
    omega
  have hyA := QubitCount.yGrow_active_sub RL.data
  have hyR := QubitCount.yGrow_reserve_sub RL.data
  have hcy := QubitCount.not_mem_ownSet hsc.c_not_mem_data
  have hcw := QubitCount.not_mem_ownSet hsc.c_not_mem_work
  have hcs := QubitCount.not_mem_ownSet hsc.c_not_mem_scratch
  have hcx : c ∈ regQubitSet RL.x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst
      _root_.Shor.Reference.m2048
    show c ∈ RL.x.active.qubits
    rw [this]; exact List.mem_cons_self
  have hms := Readout.mulSpace_baseSC hmod hs4 hsc
  have hcard : (orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag).card =
      1 + (RL.data.width + 1) + RL.work.width + RL.scratch.width + 1 :=
    Readout.orderFindingBaseSetSC_card hmod hs4 hsc
  -- shape of the run layout
  have hshape : ∃ catW carW : ℕ, k.lay.cat = Reg.interval (KickBoards.layoutTop RL) catW ∧
      k.lay.car = Reg.interval (KickBoards.layoutTop RL + catW) carW ∧
      k.lay.t = KickBoards.scratchHost RL := ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨catW, carW, hcat, hcar, ht⟩ := hshape
  have hcatq : ∀ q ∈ regQubitSet k.lay.cat, KickBoards.layoutTop RL ≤ q ∧
      q < KickBoards.layoutTop RL + catW := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf17pj_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet k.lay.car, KickBoards.layoutTop RL + catW ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, sf17pj_interval_mem] at hq
    exact hq.1
  have hcatw : regSize k.lay.cat = catW := by rw [hcat]; exact regSize_interval _ _
  -- every base qubit lies below the top
  have hbase_lt : ∀ q ∈ orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag,
      q < KickBoards.layoutTop RL := by
    intro q hq
    apply sf17pj_top
    simp only [orderFindingBaseSetSC, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact Or.inl (hq ▸ QubitCount.active_sub_own _ hcx)
    · exact Or.inr (Or.inl (hyA hq))
    · exact Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ hq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ hq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hq)))
  have hres_lt : ∀ q ∈ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
      regQubitSet RL.scratch.reserve, q < KickBoards.layoutTop RL := by
    intro q hq
    apply sf17pj_top
    rcases Finset.mem_union.1 hq with hq | hq
    · rcases Finset.mem_union.1 hq with hq | hq
      · exact Or.inr (Or.inl (hyR hq))
      · exact Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ hq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ hq))))
  have hcatres : ∀ q ∈ regQubitSet k.lay.cat, q ∉ regQubitSet (RL.data.grow 1).reserve ∪
      regQubitSet RL.work.reserve ∪ regQubitSet RL.scratch.reserve := by
    intro q hq hq2
    have := (hcatq q hq).1
    have := hres_lt q hq2
    omega
  have hcatbase : ∀ q ∈ regQubitSet k.lay.cat, q ∉ orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag := by
    intro q hq hq2
    have := (hcatq q hq).1
    have := hbase_lt q hq2
    omega
  have hdbc : _root_.Disjoint (orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag)
      (regQubitSet k.lay.cat) :=
    Finset.disjoint_left.mpr (fun q hq hq2 => hcatbase q hq2 hq)
  -- scratch is nonempty
  have hsne : RL.scratch.active.qubits ≠ [] := by
    intro h
    have : regSize RL.scratch.active = 0 := by simp [regSize, Reg.width, h]
    omega
  have hhost : KickBoards.scratchHost RL ∈ regQubitSet RL.scratch.active := by
    rw [QubitCount.mem_regQubitSet]
    unfold KickBoards.scratchHost
    cases hl : RL.scratch.active.qubits with
    | nil => exact absurd hl hsne
    | cons a l => simp
  have hhostL : KickBoards.scratchHost RL ∈ orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag := by
    simp only [orderFindingBaseSetSC, Finset.mem_union]
    exact Or.inl (Or.inr hhost)
  have hbig : (4398 : ℕ) < bigMstar := by unfold bigMstar; norm_num
  refine ⟨?_, ?_, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxpos, ?_⟩
  · exact sf17pj_mul_union hms
      (Finset.disjoint_left.mpr (fun q hq hq2 => hcatres q hq (by simp [hq2])))
      (Finset.disjoint_left.mpr (fun q hq hq2 => hcatres q hq (by simp [hq2])))
      (Finset.disjoint_left.mpr (fun q hq hq2 => hcatres q hq (by simp [hq2])))
  · rw [ht]; exact Finset.mem_union_left _ hhostL
  · exact Finset.subset_union_right
  · rw [Finset.disjoint_left]
    intro q hq hqc
    have h1 := hcarq q hqc
    rcases Finset.mem_union.1 hq with hq | hq
    · rcases Finset.mem_union.1 hq with hq | hq
      · have := hbase_lt q hq; omega
      · have := (hcatq q hq).2; omega
    · have := hres_lt q hq; omega
  · rw [hdg]; exact lt_trans (by norm_num) hbig
  · rw [hww]; exact lt_trans (by norm_num) hbig
  · rw [hsw]; exact hbig
  · rw [hww]; norm_num
  · rw [hsw]; norm_num
  · rw [Finset.card_union_of_disjoint hdbc, hcard, QubitCount.card_regQubitSet, hcatw]
    have h1 : RL.data.width = 2048 := hdw
    have h2 : RL.work.width = 2347 := hww
    have h3 : RL.scratch.width = 4398 := hsw
    rw [h1, h2, h3]
  · omega


theorem sf17pj_ext {D W S : ExtReg} {f c : ℕ} {B C : Finset ℕ}
    (h : QubitCount.MulSpace D W S f c B)
    (hD : _root_.Disjoint C (regQubitSet (D.grow 1).reserve))
    (hW : _root_.Disjoint C (regQubitSet W.reserve))
    (hS : _root_.Disjoint C (regQubitSet S.reserve)) :
    QubitCount.MulSpace D W S f c (B ∪ C) :=
  { ctrl_mem := Finset.mem_union_left _ h.ctrl_mem
    flag_mem := Finset.mem_union_left _ h.flag_mem
    data_live := h.data_live.trans Finset.subset_union_left
    work_live := h.work_live.trans Finset.subset_union_left
    scratch_live := h.scratch_live.trans Finset.subset_union_left
    data_res := Finset.disjoint_union_left.2 ⟨h.data_res, hD⟩
    work_res := Finset.disjoint_union_left.2 ⟨h.work_res, hW⟩
    scratch_res := Finset.disjoint_union_left.2 ⟨h.scratch_res, hS⟩
    data_work := h.data_work
    data_scratch := h.data_scratch
    work_scratch := h.work_scratch }

/-- **thm:setupCoh.** The coherent 2048-bit layout (the AF layout). -/
theorem sf_setupCoh (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hW4 : 4 ≤ p.W) (_hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    let k := j5CoherentRun P σ p inst _root_.Shor.Reference.m2048
    let L0 := ReferenceAF.baseSet (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ∪ regQubitSet k.lay.cat
    (∀ q ∈ regQubitSet RL.x.active, QubitCount.MulSpace RL.data RL.work RL.scratch RL.flag q L0) ∧
    k.lay.t ∈ L0 ∧ k.lay.t = scratchHost RL ∧
    regQubitSet k.lay.cat ⊆ L0 ∧
    _root_.Disjoint
      (L0 ∪ (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
        regQubitSet RL.scratch.reserve))
      (regQubitSet k.lay.car) ∧
    regSize (RL.data.grow 1).active < bigMstar ∧
    regSize RL.work.active < bigMstar ∧
    regSize RL.scratch.active < bigMstar ∧
    2 ≤ regSize RL.work.active ∧ 2 ≤ regSize RL.scratch.active ∧
    0 < regSize RL.data.active ∧
    regQubitSet RL.x.active ⊆ L0 ∧
    _root_.Disjoint L0 (regQubitSet RL.x.reserve) ∧
    _root_.Disjoint (regQubitSet RL.x.reserve) (regQubitSet k.lay.car) ∧
    2 ≤ regSize RL.x.active ∧ regSize RL.x.active < bigMstar ∧
    regSize RL.x.active = _root_.Shor.Reference.referenceXWidth inst ∧
    L0.card = _root_.Shor.Reference.referenceXWidth inst + 8795 + regSize k.lay.cat := by
  intro RL k L0
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := ReferenceAF.layoutOK (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag :=
    ReferenceAF.orderFindingSpaceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hmod : ModMulCircuitWorkspaceOK RL.data RL.work := hlayOK.modMul
  have hs4 : CmpLtNWWorkspace inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  have hxwid : regSize RL.x.active = _root_.Shor.Reference.referenceXWidth inst := by
    have := ReferenceAF.x_width (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    simp only [ExtReg.width] at this
    exact this
  have hdwid : regSize RL.data.active = 2048 := by
    have := ReferenceAF.data_width (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    simp only [ExtReg.width] at this
    rw [hdW] at this; exact this
  have hwwid : regSize RL.work.active = 2347 := by
    have := ReferenceAF.work_width (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    simp only [ExtReg.width] at this
    rw [hwW] at this; exact this
  have hswid : regSize RL.scratch.active = 4398 := by
    have := ReferenceAF.scratch_width (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    simp only [ExtReg.width] at this
    rw [hsW] at this; exact this
  have hcap1 : RL.data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hdg : regSize (RL.data.grow 1).active = 2049 := by
    have := ExtReg.width_grow RL.data 1 hcap1
    show (RL.data.grow 1).width = 2049
    rw [this]; show regSize RL.data.active + 1 = 2049
    omega
  have hxlo : 2 ≤ regSize RL.x.active := by rw [hxwid]; omega
  have hxhi : regSize RL.x.active < bigMstar := by
    rw [hxwid]; unfold bigMstar; omega
  have hxpos : 0 < regSize RL.x.active := by omega
  -- the run's layout
  obtain ⟨cw, cr, hcat, hcar, ht⟩ : ∃ cw cr, k.lay.cat = Reg.interval (layoutTop RL) cw ∧
      k.lay.car = Reg.interval (layoutTop RL + cw) cr ∧ k.lay.t = scratchHost RL :=
    ⟨_, _, rfl, rfl, rfl⟩
  have hcatw : regSize k.lay.cat = cw := by rw [hcat]; exact regSize_interval _ _
  have hcatq : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q ∧ q < layoutTop RL + cw := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf17pj_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet k.lay.car, layoutTop RL + cw ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, sf17pj_interval_mem] at hq
    exact hq.1
  -- everything of the layout lies below `layoutTop`
  have htop : ∀ q, (q ∈ QubitCount.ownSet RL.x ∨ q ∈ QubitCount.ownSet RL.data ∨
      q ∈ QubitCount.ownSet RL.work ∨ q ∈ QubitCount.ownSet RL.scratch ∨ q = RL.flag) →
      q < layoutTop RL := by
    intro q h
    apply SF16.sf_layoutTop_gt
    simp only [QubitCount.ownSet, Finset.mem_union, QubitCount.mem_regQubitSet, ExtReg.ownedQubits,
      List.mem_append] at h ⊢
    tauto
  have hyA := QubitCount.yGrow_active_sub RL.data
  have hyR := QubitCount.yGrow_reserve_sub RL.data
  have hBtop : ∀ q ∈ ReferenceAF.baseSet (ofPolicyShaved P) inst _root_.Shor.Reference.m2048,
      q < layoutTop RL := by
    intro q hq
    have hq' : q ∈ orderFindingBaseSet RL.x RL.data RL.work RL.scratch RL.flag := hq
    rcases QubitCount.mem_base hq' with h | h | h | h | h
    · exact htop q (Or.inl (QubitCount.active_sub_own _ h))
    · exact htop q (Or.inr (Or.inl (hyA h)))
    · exact htop q (Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ h))))
    · exact htop q (Or.inr (Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ h)))))
    · exact htop q (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hCtop : ∀ q ∈ regQubitSet k.lay.cat, ∀ r, r < layoutTop RL → q ≠ r := by
    intro q hq r hr h
    have := (hcatq q hq).1
    omega
  have hLtop : ∀ q ∈ L0, q < layoutTop RL + cw := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · have := hBtop q hq; omega
    · exact (hcatq q hq).2
  have hdisjC : ∀ R : Finset ℕ, (∀ q ∈ R, q < layoutTop RL) → _root_.Disjoint (regQubitSet k.lay.cat) R := by
    intro R hR
    rw [Finset.disjoint_left]
    intro q hq hqR
    have := hR q hqR
    have := (hcatq q hq).1
    omega
  have hdisjC' : ∀ R : Finset ℕ, (∀ q ∈ R, q < layoutTop RL) → _root_.Disjoint R (regQubitSet k.lay.cat) :=
    fun R hR => (hdisjC R hR).symm
  have hresD : ∀ q ∈ regQubitSet (RL.data.grow 1).reserve, q < layoutTop RL :=
    fun q h => htop q (Or.inr (Or.inl (hyR h)))
  have hresW : ∀ q ∈ regQubitSet RL.work.reserve, q < layoutTop RL :=
    fun q h => htop q (Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ h))))
  have hresS : ∀ q ∈ regQubitSet RL.scratch.reserve, q < layoutTop RL :=
    fun q h => htop q (Or.inr (Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ h)))))
  have hresX : ∀ q ∈ regQubitSet RL.x.reserve, q < layoutTop RL :=
    fun q h => htop q (Or.inl (QubitCount.reserve_sub_own _ h))
  -- the base set
  have hB : ReferenceAF.baseSet (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 =
      orderFindingBaseSet RL.x RL.data RL.work RL.scratch RL.flag := rfl
  have hBcard := QubitCount.base_card hmod hs4 hlay
  have hscr_ne : RL.scratch.active.qubits ≠ [] := by
    intro h
    have : regSize RL.scratch.active = 0 := by simp [regSize, Reg.width, h]
    omega
  have hhost : scratchHost RL ∈ regQubitSet RL.scratch.active := by
    rw [QubitCount.mem_regQubitSet]
    unfold scratchHost
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hscr_ne
    rw [hl]; simp
  have hcard : L0.card = _root_.Shor.Reference.referenceXWidth inst + 8795 + regSize k.lay.cat := by
    show (ReferenceAF.baseSet (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ∪ regQubitSet k.lay.cat).card = _
    rw [Finset.card_union_of_disjoint (hdisjC' _ hBtop).symm.symm, QubitCount.card_regQubitSet, hB, hBcard]
    have h1 : RL.x.width = _root_.Shor.Reference.referenceXWidth inst := hxwid
    have h2 : RL.data.width = 2048 := hdwid
    have h3 : RL.work.width = 2347 := hwwid
    have h4 : RL.scratch.width = 4398 := hswid
    omega
  refine ⟨?_, ?_, ht, Finset.subset_union_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxhi, hxwid, hcard⟩
  · intro c hc
    have h0 := QubitCount.mulSpace_base hmod hs4 hlay hc
    exact sf17pj_ext h0 (hdisjC _ hresD) (hdisjC _ hresW) (hdisjC _ hresS)
  · rw [ht]
    exact Finset.mem_union_left _ (QubitCount.mem_base_of (Or.inr (Or.inr (Or.inr (Or.inl hhost)))))
  · rw [Finset.disjoint_left]
    intro q hq hqc
    have h1 := hcarq q hqc
    rcases Finset.mem_union.1 hq with hq | hq
    · have := hLtop q hq; omega
    · rcases Finset.mem_union.1 hq with hq | hq
      · rcases Finset.mem_union.1 hq with hq | hq
        · have := hresD q hq; omega
        · have := hresW q hq; omega
      · have := hresS q hq; omega
  · rw [hdg]; unfold bigMstar; omega
  · rw [hwwid]; unfold bigMstar; omega
  · rw [hswid]; unfold bigMstar; omega
  · omega
  · omega
  · omega
  · exact Finset.subset_union_left.trans' (fun q hq => by
      show q ∈ orderFindingBaseSet RL.x RL.data RL.work RL.scratch RL.flag
      exact QubitCount.mem_base_of (Or.inl hq))
  · rw [Finset.disjoint_left]
    intro q hq hqR
    have := hresX q hqR
    have := hLtop q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · have := (QubitCount.base_x_reserve hmod hs4 hlay)
      exact Finset.disjoint_left.mp this hq hqR
    · have := (hcatq q hq).1; omega
  · rw [Finset.disjoint_left]
    intro q hq hqc
    have := hresX q hq
    have := hcarq q hqc
    omega
  · exact hxlo

end Shor.SF17pJ


namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- `setupSC_Stmt` from the run's `sf_setupSC`. -/
theorem setupSC_proof : setupSC_Stmt := by
  intro P hP σ p hW4 hW64 inst hN
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    Shor.SF17pJ.sf_setupSC P hP σ p hW4 hW64 inst hN
  exact ⟨h1, h2, by simpa only [Finset.union_assoc] using h5, h6, ⟨h9, h7⟩, ⟨h10, h8⟩, h11, h12, h13⟩

/-- `setupCoh_Stmt` from the run's `sf_setupCoh`. -/
theorem setupCoh_proof : setupCoh_Stmt := by
  intro P hP σ p hW4 hW64 inst hN
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8, h9, h10, -, h12, h13, h14, h15, h16, h17, h18⟩ :=
    Shor.SF17pJ.sf_setupCoh P hP σ p hW4 hW64 inst hN
  refine ⟨fun c hc => h1 c (List.mem_toFinset.2 hc), h2, ?_, h6, ⟨h9, h7⟩, ⟨h10, h8⟩, h12, h13, ⟨h15, h16⟩, h17, h18⟩
  rw [Finset.disjoint_left] at h5 h14 ⊢
  intro q hq hqc
  simp only [Finset.mem_union] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · exact h5 (Finset.mem_union_left _ (Finset.mem_union.2 hq)) hqc
  · exact h14 hq hqc
  · exact h5 (Finset.mem_union_right _ (by simp [hq])) hqc
  · exact h5 (Finset.mem_union_right _ (by simp [hq])) hqc
  · exact h5 (Finset.mem_union_right _ (by simp [hq])) hqc

end Shor.AF.SF17p
