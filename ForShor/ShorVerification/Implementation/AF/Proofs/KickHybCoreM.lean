import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakHand

/-!
# The hybrid kick board peak, measured: the round-core walk (P-AF17pHM run 1, promoted by lane K)

`sf_runs/P-AF17pHM/run1/lean/Final.lean`, approved (kernel 1/1, judges faithful). Its declarations are kept verbatim,
moved into the namespace `Shor.AF.SF17p.PHM` so that the run's helpers cannot clash with other runs'.
`PHM.hybCoreM_proof (h_mid h_root h_ct) : SF17p.hybCoreM_Stmt` is the claim.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace Shor.AF.SF17p.PHM

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq)

/-- Shorthands for the reference data of the claim. -/
abbrev sfCtx (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) : ArithmeticAQFT.ArithmeticContext :=
  refContextL (ofPolicyShaved P) inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)

abbrev sfL0 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) : Finset ℕ :=
  measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat

/-- Walk facts of a provider at an arbitrary live set `L ⊇ hybridBase ctx` (the fields of `SiteProvider.Walks`). -/
structure sf_WalksAt (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext) (m : NegationMethod) (L : Finset ℕ)
    (t : CoreTerms) : Prop where
  qft1 : WalkFact (scratchFor m) L (S.qft1 ctx.work.active) t.qft1
  qft2 : WalkFact (scratchFor m) L (S.qft2 (dataCarry ctx)) t.qft2
  qft5 : WalkFact (scratchFor m) L (S.qft5 ctx.work.active) t.qft5
  cmpWide : WalkFact (scratchFor m) L (S.cmpWide (wideOf ctx)) t.cmpWide
  cmpCarry : WalkFact (scratchFor m) L (S.cmpCarry (dataCarry ctx)) t.cmpCarry
  cmpAccum : WalkFact (scratchFor m) L (S.cmpAccum (coreLayout ctx).accum) t.cmpAccum
  cmpLowM : WalkFact (scratchFor m) L (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) t.cmpLowM
  cmpLow : WalkFact (scratchFor m) L (S.cmpLow (coreLayout ctx).lowWork) t.cmpLow
  site3 : ∀ θ, WalkFact (scratchFor m) L (S.site3 (qubitReg ctx.flag) (dataCarry ctx) θ) t.site3
  site4Low : ∀ θ, WalkFact (scratchFor m) L (S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum θ) t.site4Low
  site4High : regSize (coreLayout ctx).highWork ≠ 0 →
    ∀ θ, WalkFact (scratchFor m) L (S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum θ) t.site4High
  load : WalkFact (scratchFor m) L S.load t.load
  subtract : WalkFact (scratchFor m) L S.subtract t.subtract
  unload : WalkFact (scratchFor m) L S.unload t.unload

theorem sf_work_pos (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    0 < (refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).work.width := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  show 0 < Reg.width (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active
  have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active = Reg.width (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).work.active := rfl
  omega

theorem sf_N1 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (c : ℕ)
    (hc : Nat.Coprime c inst.N) :
    ∃ hs : step3Helper (sfCtx P inst c) ∉ ((sfCtx P inst c).data.grow 1).active.qubits ∧
        (sfCtx P inst c).flag ∉ ((sfCtx P inst c).data.grow 1).active.qubits ∧
        step3Helper (sfCtx P inst c) ≠ (sfCtx P inst c).flag,
      afCoreAtK P σ p inst Reference.m2048 c
          (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048) =
        (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c)).coreFor
          (sfCtx P inst c) ⟨hs.1, hs.2.1, hs.2.2⟩ ∧
      measuredBaseK P inst Reference.m2048 = hybridBase (sfCtx P inst c) := by
  have hctrl : HybridLayout.ControlOutside inst.N Reference.m2048 (Hybrid.AFP13.RR P inst Reference.m2048)
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048) :=
    HybridLayout.firstControl_outside (ℓ := Reference.m2048) (R := Hybrid.AFP13.RR P inst Reference.m2048) (Hybrid.AFP13.hN1' inst)
  have hs := coreStep3Layout (Hybrid.AFP13.cfgAt P inst Reference.m2048 c hc _ hctrl) HybridLayout.factoringProfile
  have hs' : step3Helper (sfCtx P inst c) ∉ ((sfCtx P inst c).data.grow 1).active.qubits ∧
        (sfCtx P inst c).flag ∉ ((sfCtx P inst c).data.grow 1).active.qubits ∧
        step3Helper (sfCtx P inst c) ≠ (sfCtx P inst c).flag :=
    ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩
  refine ⟨hs', ?_, rfl⟩
  unfold afCoreAtK
  dsimp only
  simp only [dite_eq_left hs']

theorem sf_base_lt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) :
    ∀ q ∈ hybridBase (sfCtx P inst c),
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048) := by
  intro q hq
  rw [mem_hybridBase] at hq
  rcases hq with h | h | h | h | h | h
  · have e := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst Reference.m2048
    apply SF16.sf_layoutTop_gt _ q (Or.inl _)
    rw [h]
    show PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 ∈ _
    rw [ExtReg.ownedQubits, e]; simp
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inl (List.mem_append_left _ h)))
  · rw [h]; exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inl (List.mem_append_right _ (dataTop_mem (sfCtx P inst c)))))
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h))))
  · rw [h]; exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inl (List.mem_append_right _ (step4Helper_mem (sfCtx P inst c))))))

theorem sf_kickSizeOK (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) :
    KickSizeOK inst Reference.m2048 := by
  have h1 : 2 ^ 2048 ≤ 2 ^ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 150 < 2 ^ 2 ^ 20 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le h2048.2 h1, ?_⟩
  unfold Reference.m2048
  omega

theorem sf_relabel_id (σ : KScopes) (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) : SF16.sf_relabel σ f = f := by
  cases f with
  | b3 => exact absurd rfl hf
  | b2r k => rfl
  | b2u =>
    have : σ.anyB2r = false := by
      simp only [KScopes.anyB2r, List.any_eq_false]
      intro s _; simp [hσ s]
    simp [SF16.sf_relabel, this]

theorem sf_N2 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (f : Form) (hσ : ∀ s, σ s = some f)
    (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64) (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N)
    (c : ℕ) (_hc : Nat.Coprime c inst.N) :
    let k := hybridRun P σ p inst Reference.m2048
    let L0 := sfL0 P σ p inst
    let ctx := sfCtx P inst c
    hybridBase ctx ⊆ L0 ∧ regQubitSet k.lay.cat ⊆ L0 ∧ k.lay.tFresh = true ∧ k.lay.t ∉ L0 ∧
      _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) ∧ ctx.ctrl ∈ L0 ∧ 0 < k.lay.car.width ∧
      k.mode = .gadget ∧ LayoutFits f k.p k.lay ∧
      (∀ r : Reg, regQubitSet r ⊆ hybridBase ctx → r.width < bigMstar) := by
  intro k L0 ctx
  have hσ' : ScopesOK σ p := ⟨hW4, hW⟩
  obtain ⟨hF, hT, hge, htop, -, -, -⟩ := SF16.sf_hyb_run_facts P σ p hσ' inst Reference.m2048 .gadget
  have hfit0 := SF16.sf_N8_layoutFits σ p hσ' (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) none .qftWork f (hσ _)
  rw [sf_relabel_id σ f hσ hf] at hfit0
  have hlt := sf_base_lt P inst c
  have hbaseEq : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hL0 : L0 = hybridBase ctx ∪ regQubitSet k.lay.cat := by
    show measuredBaseK P inst Reference.m2048 ∪ _ = _
    rw [hbaseEq]
  have hlay : k.lay = runLayout σ p (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) none := rfl
  have hfit : LayoutFits f k.p k.lay := hfit0
  obtain ⟨-, hdisj, hwid⟩ := hfit
  obtain ⟨cw, dw, hform⟩ : ∃ cw dw, k.lay = KLayout.above (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) cw dw none := ⟨_, _, rfl⟩
  have hcar : 0 < k.lay.car.width := by
    have hp : k.p = p := rfl
    rw [hp] at hwid
    cases f <;> simp at hwid hf ⊢ <;> omega
  have hcat_ge : ∀ q ∈ k.lay.cat.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_left _ h)
  have hcar_ge : ∀ q ∈ k.lay.car.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_right _ h)
  have htcat : k.lay.t ∉ k.lay.cat.qubits := by
    intro h; rw [hform] at h
    simp [KLayout.above, Reg.interval] at h
    obtain ⟨a, ha, he⟩ := h
    omega
  have htB : layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ k.lay.t := by rw [hT]; exact htop
  refine ⟨?_, ?_, hF, ?_, ?_, ?_, hcar, rfl, hfit0, ?_⟩
  · rw [hL0]; exact Finset.subset_union_left
  · rw [hL0]; exact Finset.subset_union_right
  · intro h
    rw [hL0, Finset.mem_union] at h
    rcases h with h | h
    · have := hlt _ h; omega
    · exact htcat (mem_regQubitSet.mp h)
  · rw [Finset.disjoint_left]
    intro q hq hq'
    have hq'' := mem_regQubitSet.mp hq'
    rw [Finset.mem_union, Finset.mem_singleton, hL0, Finset.mem_union] at hq
    rcases hq with (hq | hq) | hq
    · have := hlt _ hq; have := hcar_ge _ hq''; omega
    · exact (List.disjoint_left.mp hdisj) (mem_regQubitSet.mp hq) hq''
    · rw [hform] at hq hq''
      simp [KLayout.above, Reg.interval] at hq hq''
      omega
  · rw [hL0]; exact Finset.mem_union_left _ ctrl_mem_hybridBase
  · intro r hr
    obtain ⟨hx, hd, hw, -⟩ := SF16.sf_ref_widths inst Reference.m2048 (sf_kickSizeOK inst h2048)
    have hbig : (2:ℕ) ^ 24 < bigMstar := by unfold bigMstar; norm_num
    have hd' : (ctx.data.active).width < 2 ^ 21 := by
      show Reg.width (Reg.interval _ _) < _
      rw [SF16.sf_interval_width]; exact hd
    have hw' : (ctx.work.active).width < 2 ^ 23 := by
      show Reg.width (Reg.interval _ _) < _
      rw [SF16.sf_interval_width]; exact hw
    have h1 : r.width = (regQubitSet r).card := by
      unfold regQubitSet Reg.width
      exact (List.toFinset_card_of_nodup r.nodup).symm
    have h2 : (hybridBase ctx).card ≤ ctx.data.active.width + ctx.work.active.width + 4 := by
      have c1 : (regQubitSet ctx.data.active).card ≤ ctx.data.active.width := List.toFinset_card_le _
      have c2 : (regQubitSet ctx.work.active).card ≤ ctx.work.active.width := List.toFinset_card_le _
      unfold hybridBase
      have e1 := Finset.card_insert_le ctx.ctrl (insert ctx.flag (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪
        regQubitSet ctx.work.active ∪ {step4Helper ctx}))
      have e2 := Finset.card_insert_le ctx.flag (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪
        regQubitSet ctx.work.active ∪ {step4Helper ctx})
      have e3 := Finset.card_union_le (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪ regQubitSet ctx.work.active)
        {step4Helper ctx}
      have e4 := Finset.card_union_le (regQubitSet ctx.data.active ∪ {dataTop ctx}) (regQubitSet ctx.work.active)
      have e5 := Finset.card_union_le (regQubitSet ctx.data.active) {dataTop ctx}
      simp only [Finset.card_singleton] at e3 e5
      omega
    have h3 := Finset.card_le_card hr
    have h4 : (2:ℕ) ^ 23 + 2 ^ 21 + 4 ≤ 2 ^ 24 := by norm_num
    omega

example (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) : 0 < (sfCtx P inst c).work.width :=
  sf_work_pos P inst Reference.m2048 c _


theorem sf_N3a (anc : LowGate → ℕ) (g : LowGate) (d : Bool) (L : Finset ℕ) : L.card ≤ peak anc g d L := by
  induction g generalizing d L with
  | id => simp [peak]
  | seq U V ihU ihV =>
    cases d
    · simp only [peak]; exact le_trans (ihV false L) (le_max_left _ _)
    · simp only [peak]; exact le_trans (ihU true L) (le_max_left _ _)
  | adj U ih => simp only [peak]; exact ih _ L
  | zeroExtend r n => simp [peak]
  | signExtend r n => simp [peak]
  | zeroDealloc r n => simp [peak]
  | signDealloc r n => simp [peak]
  | _ =>
    simp only [peak]
    exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)

theorem sf_N3b (m : NegationMethod) (g : LowGate) (L : Finset ℕ) (e : ℕ) (h : sf_LW m g L e) :
    ∃ e' ≤ e, WalkFact (scratchFor m) L g e' := by
  obtain ⟨hw, ha, hp⟩ := h
  have h0 := sf_N3a (scratchFor m) g true L
  refine ⟨peak (scratchFor m) g true L - L.card, by omega, ?_⟩
  exact WalkFact.of_forward ha (by omega) hw

theorem sf_N3c (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext) (m : NegationMethod) (t : CoreTerms) (L : Finset ℕ)
    (hL : hybridBase ctx ⊆ L) (hW : sf_WalksAt S ctx m L t)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (hw : 0 < ctx.work.width) :
    WalkFact (scratchFor m) L (S.coreFor ctx s) (t.total (coreLayout ctx).highWork) := by
  have hTw : WalkFact (scratchFor m) L (S.cmpWide (Step3.wide s)) t.cmpWide := by
    rw [wide_eq_wideOf ctx s]; exact hW.cmpWide
  have f1 := load₂_fact m (fun q hq => hL (work_sub_hybridBase hq)) hW.load hW.qft1
  have f2 := subtract₂_fact m (z := dataCarry ctx) hW.subtract hW.qft2
  have f3 := Step3.step3G_fact m s ctx.N hTw hW.cmpCarry hW.site3
    (fun q hq => hL (wide_sub_hybridBase hw s hq))
    (hL (work_mem_hybridBase (step3Helper_mem_work ctx hw))) (hL flag_mem_hybridBase)
  have f4 := streamedComparatorG_fact m (M := oddPart ctx) hW.cmpAccum hW.site4Low hW.cmpLowM hW.cmpLow hW.site4High
    (hL dataTop_mem_hybridBase) (hL step4Helper_mem_hybridBase) (hL flag_mem_hybridBase)
  have f5 := (load₂_fact m (fun q hq => hL (work_sub_hybridBase hq)) hW.unload hW.qft5).adj
  exact f1.seq (f2.seq (f3.seq (f4.seq f5)))

theorem sf_N3d (t : CoreTerms) (high : Reg) (B : ℕ)
    (h : t.load ≤ B ∧ t.qft1 ≤ B ∧ t.qft2 ≤ B ∧ t.subtract ≤ B ∧ t.cmpWide ≤ B ∧ t.cmpCarry ≤ B ∧
      t.site3 ≤ B ∧ t.cmpAccum ≤ B ∧ t.site4Low ≤ B ∧ t.cmpLowM ≤ B ∧ t.cmpLow ≤ B ∧ t.site4High ≤ B ∧
      t.unload ≤ B ∧ t.qft5 ≤ B) :
    t.total high ≤ B ∧ t.load ≤ t.total high := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  constructor
  · unfold CoreTerms.total bodyTerm
    simp only [max_le_iff]
    refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9, ⟨h10, h11⟩, ?_⟩, h13, h14⟩
    split <;> omega
  · unfold CoreTerms.total
    exact le_trans (le_max_left _ _) (le_max_left _ _)


theorem sf4_expandAux_mem (F : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) (o : KOp)
    (ho : ∀ θ X Z, o ≠ KOp.child θ X Z) (ho' : ∀ c θ X Z, o ≠ KOp.cchild c θ X Z) :
    ∀ (ops : List KOp) (i : ℕ), o ∈ ops → o ∈ expandAux F i ops := by
  intro ops
  induction ops with
  | nil => intro i h; cases h
  | cons a os ih =>
    intro i h
    cases a with
    | child θ X Z =>
      rcases List.mem_cons.1 h with h | h
      · exact absurd h (ho _ _ _)
      · simp only [expandAux]; exact List.mem_append_right _ (ih _ h)
    | cchild c θ X Z =>
      rcases List.mem_cons.1 h with h | h
      · exact absurd h (ho' _ _ _ _)
      · simp only [expandAux]; exact List.mem_append_right _ (ih _ h)
    | cnot c t =>
      rcases List.mem_cons.1 h with h | h
      · subst h; simp [expandAux]
      · simp only [expandAux]; exact List.mem_cons_of_mem _ (ih _ h)
    | tof a b t =>
      rcases List.mem_cons.1 h with h | h
      · subst h; simp [expandAux]
      · simp only [expandAux]; exact List.mem_cons_of_mem _ (ih _ h)
    | kick q θ =>
      rcases List.mem_cons.1 h with h | h
      · subst h; simp [expandAux]
      · simp only [expandAux]; exact List.mem_cons_of_mem _ (ih _ h)
    | kreg Q s c =>
      rcases List.mem_cons.1 h with h | h
      · subst h; simp [expandAux]
      · simp only [expandAux]; exact List.mem_cons_of_mem _ (ih _ h)

theorem sf4_usingOps_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (phi : Angle) (x z : Reg)
    (hx : 1 ≤ x.width) (hz : 2 ≤ z.width) :
    ∃ o ∈ usingOps P t cfg none phi x z, SF17.sf_isKick o := by
  have hz' : z.qubits.take (z.width - 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take, Reg.width] at this
    unfold Reg.width at hz
    omega
  have hx0 : ¬ (x.width = 0 ∨ z.width = 0) := by omega
  have hsub : ∀ ops : List KOp, (∃ o ∈ ops, SF17.sf_isKick o) → ∃ o ∈ expandAux
      (fun _ c θ X Z => prodOps P t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0 ops, SF17.sf_isKick o := by
    rintro ops ⟨o, ho, hk⟩
    refine ⟨o, sf4_expandAux_mem _ o ?_ ?_ ops 0 ho, hk⟩
    · intro θ X Z h; subst h; exact hk
    · intro c θ X Z h; subst h; exact hk
  apply hsub
  have e : callChildK 0 none phi x z false false =
      [Ev.blk (lastQ x) [(z.qubits.take (z.width - 1), false, phi * 2 ^ x.width)],
       Ev.blk (lastQ z) [(x.qubits.take (x.width - 1), false, phi * 2 ^ z.width)], Ev.fl,
       Ev.op (.child 0 phi x z)] := by
    simp [callChildK, hx0]
  rw [e]
  simp only [realise, List.foldl_cons, List.foldl_nil]
  have hb : ∃ o ∈ (block cfg none (lastQ x) [(List.take (z.width - 1) z.qubits, false, phi * 2 ^ x.width)] { }).1,
      SF17.sf_isKick o := by
    have hne : [(List.take (z.width - 1) z.qubits, false, phi * 2 ^ x.width)].filter (·.1 ≠ []) ≠ [] := by
      simp [List.filter, hz']
    simp only [block, List.filter_cons, hz', List.filter_nil, ne_eq, not_false_eq_true, decide_true, ite_true]
    simp only [ublock]
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), trivial⟩
  obtain ⟨o, ho, hk⟩ := hb
  exact ⟨o, by simp only [List.mem_append, List.nil_append]; tauto, hk⟩

theorem sf4_usingOps_nil (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (hx : x.width = 0) : usingOps P t cfg ctrl phi x z = [] := by
  unfold usingOps
  simp [callChildK, hx, realise, expandAux]

theorem sf4_mid_walk (h_mid : mid_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (Lw : PhaseProductLowerer) (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget)
    (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay) (x z : Reg) (θ : Angle) (L : Finset ℕ)
    (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) (hB : B2uWidthsOK f x.width z.width)
    (hzw : 2 ≤ z.width) (hw : 0 < k.lay.car.width) :
    WalkFact (scratchFor P.negation) L (middleK P t Lw k s x z θ) (if x.width = 0 then 0 else k.lay.car.width) := by
  have e : middleK P t Lw k s x z θ =
      opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z) := by
    unfold middleK; rw [hσ]; simp only [real_gadget k f hf hmode]
  by_cases h0 : x.width = 0
  · rw [e, sf4_usingOps_nil _ _ _ _ _ _ _ h0]; simp only [h0, ite_true]
    exact WalkFact.id
  · simp only [h0, ite_false]
    have hm := h_mid P hP t Lw k s f hσ hmode hf hfit x z θ L hx hz hcat hcar hB
    rw [e] at hm ⊢
    have hs : SF17.sf_OpsSupp k.p k.lay L (usingOps P t (f.config k.p k.lay.tIdle) none θ x z) := by
      refine opsSupp_of_OKo f k.p k.lay L _ (SF17.sf_S (f.config k.p k.lay.tIdle) none x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
      · intro q hq
        rcases hq with hq | hq | ⟨h1, h2⟩
        · rcases List.mem_append.1 hq with hq | hq
          · exact hx (List.mem_toFinset.2 hq)
          · exact hz (List.mem_toFinset.2 hq)
        · exact absurd hq (by simp)
        · simp at h1
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hx (List.mem_toFinset.2 hq)
        · exact hz (List.mem_toFinset.2 hq)
      · intro o ho
        obtain ⟨h1, h2⟩ := SF17.lk_usingOps_ok P hP t (f.config k.p k.lay.tIdle) none θ x z o ho
        rw [config_mstar] at h2
        exact ⟨h1, h2⟩
      · intro hb o ho Q sg c
        subst hb
        exact SF17.peakNodes.usingNoKreg P hP t k.p k.lay.tIdle none θ x z hB o ho Q sg c
    have fwd := SF17.sf_opsLow_gadget_fwd P.negation k.p k.lay L _ hw hcar.symm hs
    obtain ⟨o, ho, hk⟩ := sf4_usingOps_kick P t (f.config k.p k.lay.tIdle) θ x z (by omega) hzw
    exact WalkFact.of_forward fwd.1 (by rw [fwd.2.2 ⟨o, ho, hk⟩]) hm.1

theorem sf4_dims (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    1 ≤ regSize (refContextL (ofPolicyShaved P) inst m c ctrl).data.active ∧
      0 < (refContextL (ofPolicyShaved P) inst m c ctrl).work.width := by
  have hd := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width
    (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd1 : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  refine ⟨?_, ?_⟩
  · show 1 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).data.active
    rw [hd]; unfold Reference.referenceDataWidth at hd1; exact hd1
  · show 0 < regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).work.active
    omega

/-- N4: all fourteen slot walks at `L0` (from `h_mid`, `h_root`, `h_ct`), every term at most `carries + 1`. -/
theorem sf_N4 (h_mid : mid_Stmt) (h_root : root_Stmt) (h_ct : ct_Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form)
    (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    ∃ t : CoreTerms,
      sf_WalksAt (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c))
        (sfCtx P inst c) P.negation (sfL0 P σ p inst) t ∧
      (t.load ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.qft1 ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.qft2 ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.subtract ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.cmpWide ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.cmpCarry ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.site3 ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.cmpAccum ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.site4Low ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.cmpLowM ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.cmpLow ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.site4High ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.unload ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 ∧
       t.qft5 ≤ (hybridRun P σ p inst Reference.m2048).lay.car.width + 1) := by
  obtain ⟨hsub, hcat, htF, htL, hdisj, hctrl, hcar, hmode, hfit, hwid⟩ :=
    sf_N2 P σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hd1, hwork⟩ := sf4_dims P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)
  set k := hybridRun P σ p inst Reference.m2048 with hk
  set ctx := sfCtx P inst c with hctx
  set L0 := sfL0 P σ p inst with hL0d
  have hcarD : _root_.Disjoint L0 (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
  have ct : ∀ s a r, regQubitSet r ⊆ hybridBase ctx →
      ∃ e ≤ k.lay.car.width, WalkFact (scratchFor P.negation) L0
        (scaledCT (middleK P .bands (ofPolicyShaved P) k s) a r) e := by
    intro s a r hr
    exact sf_N3b _ _ _ _ (h_ct P hP .bands (ofPolicyShaved P) k s f (hσ s) hmode hf hfit a r L0
      (hr.trans hsub) hcat hcarD (hwid r hr))
  have rt : ∀ s (ctl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      (∀ c', ctl = some c' → c' ∈ L0) →
      ∃ e ≤ k.lay.car.width + (if ctl.isSome then 1 else 0), WalkFact (scratchFor P.negation) L0
        (rootK P .bands (ofPolicyShaved P) k s ctl phi x z) e := by
    intro s ctl phi x z hx hz hcl
    exact sf_N3b _ _ _ _ (h_root P hP .bands (ofPolicyShaved P) k s f (hσ s) hmode hf hfit htF ctl phi x z L0
      (hx.trans hsub) (hz.trans hsub) hcl htL hcat hdisj (fun _ => ⟨hwid x hx, hwid z hz⟩))
  have md : ∀ s (x z : Reg) (θ : Angle), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      2 ≤ z.width → WalkFact (scratchFor P.negation) L0 (middleK P .bands (ofPolicyShaved P) k s x z θ)
        (if x.width = 0 then 0 else k.lay.car.width) := by
    intro s x z θ hx hz hzw
    exact sf4_mid_walk h_mid P hP .bands (ofPolicyShaved P) k s f (hσ s) hmode hf hfit x z θ L0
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
  have hcL : ∀ c', some ctx.ctrl = some c' → c' ∈ L0 := fun c' h => by
    cases h; exact hctrl
  have hnone : ∀ c', (none : Option ℕ) = some c' → c' ∈ L0 := fun c' h => by cases h
  obtain ⟨eq1, bq1, wq1⟩ := ct .qftWork 1 _ sW
  obtain ⟨eq2, bq2, wq2⟩ := ct .qftData 1 _ sC
  obtain ⟨eq5, bq5, wq5⟩ := ct .qftWork 1 _ sW
  obtain ⟨ecw, bcw, wcw⟩ := ct .qftComparator 1 _ sWide
  obtain ⟨ecc, bcc, wcc⟩ := ct .qftComparator 1 _ sC
  obtain ⟨eca, bca, wca⟩ := ct .qftComparator 1 _ sA
  obtain ⟨ecm, bcm, wcm⟩ := ct .qftComparator (-(oddPart ctx : ℤ)) _ sLo
  obtain ⟨ecl, bcl, wcl⟩ := ct .qftComparator 1 _ sLo
  obtain ⟨eld, bld, wld⟩ := rt .step1 (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) _ _ sD sW hcL
  obtain ⟨esb, bsb, wsb⟩ := rt .step2 none (step2Coefficient ctx.N ctx.data ctx.work) _ _ sW sC hnone
  obtain ⟨eul, bul, wul⟩ := rt .step5 (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) _ _ sC sW hcL
  have w3 := fun θ => md .hybridSite (qubitReg ctx.flag) (dataCarry ctx) θ sF sC hzC
  have w4l := fun θ => md .hybridSite (coreLayout ctx).lowWork (coreLayout ctx).accum θ sLo sA hzA
  have w4h := fun θ => md .hybridSite (coreLayout ctx).highWork (coreLayout ctx).accum θ sHi sA hzA
  refine ⟨CoreTerms.mk eld eq1 eq2 esb ecw ecc
      (if (qubitReg ctx.flag).width = 0 then 0 else k.lay.car.width) eca
      (if (coreLayout ctx).lowWork.width = 0 then 0 else k.lay.car.width) ecm ecl
      (if (coreLayout ctx).highWork.width = 0 then 0 else k.lay.car.width) eul eq5, ⟨wq1, wq2, wq5, wcw, wcc, wca, wcm, wcl, w3, w4l, fun _ => w4h, wld, wsb, wul⟩, ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false] at bld bul bsb
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> omega

section SF56
theorem sf_ublock_kick (cfg : Cfg) (b : ℕ) (regs acc : List Part) :
    ∃ o ∈ (ublock cfg b regs acc).1, SF17.sf_isKick o := by
  unfold ublock
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), trivial⟩

theorem sf_block_kick (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (Q : List ℕ) (s : Bool) (a : ℚ) (A : Acc)
    (hQ : Q ≠ []) : ∃ o ∈ (block cfg ctrl b [(Q, s, a)] A).1, SF17.sf_isKick o := by
  unfold block
  have hf : List.filter (fun x : Part => decide (x.1 ≠ [])) [(Q, s, a)] = [(Q, s, a)] := by
    simp [hQ]
  simp only [hf]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
  cases ctrl with
  | none => exact sf_ublock_kick _ _ _ _
  | some c =>
    by_cases hc : cfg.ctlAnd
    · simp only [hc, ite_true]
      obtain ⟨o, ho, hk⟩ := sf_ublock_kick cfg cfg.t [(Q, s, a)] A.acc
      exact ⟨o, by simp [ho], hk⟩
    · simp only [hc]
      obtain ⟨o, ho, hk⟩ := sf_ublock_kick cfg b [(Q, s, a / 2)] A.acc
      exact ⟨o, by simp [ho], hk⟩

theorem sf_expandAux_mem (f : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) :
    ∀ (xs : List KOp) (i : ℕ) (ys : List KOp) (o : KOp), o ∈ xs → SF17.sf_isKick o →
      o ∈ expandAux f i (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro i ys o h; simp at h
  | cons x xs ih =>
    intro i ys o ho hk
    rcases List.mem_cons.1 ho with h | ho2
    · subst h
      cases o <;> simp [SF17.sf_isKick] at hk <;> simp [expandAux]
    · cases x <;> simp only [expandAux, List.cons_append, List.mem_append, List.mem_cons] <;> exact Or.inr (ih _ _ _ ho2 hk)

/-- N6: angle-free kick existence in `usingOps` (also for `phi = 0`, i.e. `c % N = 1`). -/
theorem sf_N6 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (hx : 2 ≤ x.width) (hz : 2 ≤ z.width) :
    ∃ o ∈ usingOps P t cfg ctrl phi x z, SF17.sf_isKick o := by
  have hQ : z.qubits.take (z.width - 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    have hl : z.qubits.length = z.width := rfl
    omega
  obtain ⟨o, ho, hk⟩ := sf_block_kick cfg ctrl (lastQ x) _ false (phi * 2 ^ x.width) {} hQ
  refine ⟨o, ?_, hk⟩
  unfold usingOps callChildK
  have h0 : ¬ (x.width = 0 ∨ z.width = 0) := by omega
  simp only [h0, ite_false, Bool.not_false, Bool.and_self, ite_true, List.cons_append, List.nil_append]
  unfold realise
  simp only [List.foldl_cons]
  simp only [List.nil_append, List.append_assoc]
  exact sf_expandAux_mem _ _ _ _ _ ho hk

open Shor.AF.Quotient.PQ5 (sf_C2_N4b_eq)
open SF17
theorem sf_usingOps_LWEq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (f : Form)
    (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay) (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (L : Finset ℕ) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L ∧ tc ∈ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) (hB : B2uWidthsOK f x.width z.width)
    (hx2 : 2 ≤ x.width) (hz2 : 2 ≤ z.width) (hw : 0 < k.lay.car.width) :
    sf_LWEq P.negation (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p tc) ctrl phi x z)) L
      k.lay.car.width := by
  have hlw := usingOps_LW P hP t k f hf hfit tc ctrl phi x z L hx hz hc hcat hcar hB
  have hs : SF17.sf_OpsSupp k.p k.lay L (usingOps P t (f.config k.p tc) ctrl phi x z) := by
    refine opsSupp_of_OKo f k.p k.lay L _ (SF17.sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
    · intro q hq
      rcases hq with hq | hq | ⟨h1, h2⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact hx (List.mem_toFinset.2 hq)
        · exact hz (List.mem_toFinset.2 hq)
      · exact (hc q hq).1
      · obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 h1
        rw [h2, sf_cfg_t]
        exact (hc c hcs).2
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hx (List.mem_toFinset.2 hq)
      · exact hz (List.mem_toFinset.2 hq)
    · intro o ho
      obtain ⟨h1, h2⟩ := lk_usingOps_ok P hP t (f.config k.p tc) ctrl phi x z o ho
      rw [config_mstar] at h2
      exact ⟨h1, h2⟩
    · intro hb o ho Q sg c
      subst hb
      exact peakNodes.usingNoKreg P hP t k.p tc ctrl phi x z hB o ho Q sg c
  have hfw := SF17.sf_opsLow_gadget_fwd P.negation k.p k.lay L _ hw hcar.symm hs
  exact ⟨hlw.1, hfw.1, hfw.2.2 (sf_N6 P t _ ctrl phi x z hx2 hz2)⟩

/-- N5: the controlled load root reaches `carries + 1` exactly (needs N6). -/
theorem sf_N5 (_h_root : root_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (scratchFor P.negation)
      (sfL0 P σ p inst)
      (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c)).load
      ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) := by
  obtain ⟨hsub, hcatL, hfresh, htL, hdisj, hctrlL, hcar0, hmode, hfit, hwid⟩ :=
    sf_N2 P σ p f hσ hf hW4 hW inst h2048 c hc
  have hN : 2 ^ 2047 ≤ inst.N := h2048.1
  have hd2 : 2 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by
      have : (2:ℕ) ^ 2 ≤ 2 ^ 2047 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega)
  have hxw : 2 ≤ (sfCtx P inst c).data.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width (L := ofPolicyShaved P) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst
      Reference.m2048).data.active
    rw [this]; exact hd2
  have hzw : 2 ≤ (sfCtx P inst c).work.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (L := ofPolicyShaved P) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst
      Reference.m2048).work.active
    rw [this]; omega
  set k := hybridRun P σ p inst Reference.m2048 with hk
  have hxL : regQubitSet (sfCtx P inst c).data.active ⊆ sfL0 P σ p inst :=
    data_sub_hybridBase.trans hsub
  have hzL : regQubitSet (sfCtx P inst c).work.active ⊆ sfL0 P σ p inst :=
    work_sub_hybridBase.trans hsub
  have hB : B2uWidthsOK f (sfCtx P inst c).data.active.width (sfCtx P inst c).work.active.width :=
    fun _ => ⟨hwid _ data_sub_hybridBase, hwid _ work_sub_hybridBase⟩
  have hT := regQubitSet_interval_one k.lay.t
  set L0 := sfL0 P σ p inst with hL0
  have hdisjT : _root_.Disjoint L0 (regQubitSet (Reg.interval k.lay.t 1)) := by
    rw [hT]; exact Finset.disjoint_singleton_right.mpr htL
  have hL' : L0 ⊆ L0 ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
  have hcarU : _root_.Disjoint (L0 ∪ regQubitSet (Reg.interval k.lay.t 1)) (regQubitSet k.lay.car) := by
    rw [hT]; exact hdisj
  have hg := sf_usingOps_LWEq P hP .bands k f hf hfit k.lay.t (some (sfCtx P inst c).ctrl)
    (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active
    (sfCtx P inst c).work.active (L0 ∪ regQubitSet (Reg.interval k.lay.t 1))
    (hxL.trans hL') (hzL.trans hL')
    (fun c' h => by cases h; exact ⟨hL' hctrlL, by rw [hT]; simp⟩) (hcatL.trans hL') hcarU hB hxw hzw hcar0
  have e : (afProviderK P .bands (ofPolicyShaved P) k (sfCtx P inst c)).load = inWindow (Reg.interval k.lay.t 1)
      (opsLow (.gadget k.p k.lay) (usingOps P .bands (f.config k.p k.lay.t) (some (sfCtx P inst c).ctrl)
        (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active
        (sfCtx P inst c).work.active)) := by
    have e0 : (afProviderK P .bands (ofPolicyShaved P) k (sfCtx P inst c)).load = rootK P .bands (ofPolicyShaved P) k .step1 (some (sfCtx P inst c).ctrl) (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active (sfCtx P inst c).work.active := rfl
    rw [e0]
    unfold rootK; rw [show k.σ .step1 = some f from hσ _]
    simp only [real_gadget k f hf hmode, Option.isSome_some, ite_true, KRun.tWindow, hfresh, hmode,
      Bool.true_and]
    simp only [show (KMode.gadget == KMode.gadget) = true from rfl, ite_true]
  rw [e]
  have h := sf_C2_N4b_eq (Reg.interval k.lay.t 1) _ L0 _ hdisjT hg
  have hr : regSize (Reg.interval k.lay.t 1) = 1 := regSize_interval _ _
  rw [hr] at h
  exact WalkFact.of_forward h.2.1 (by rw [h.2.2]; omega) h.1
end SF56

/-- The measured hybrid core node, from `mid`, `root`, `ct`. -/
theorem hybCoreM_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    SF17p.hybCoreM_Stmt := by
  intro P hP σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hs, hcore, hbase⟩ := sf_N1 P σ p inst c hc
  obtain ⟨t, hW', hB⟩ := sf_N4 h_mid h_root h_ct P hP σ p f hσ hf hW4 hW inst h2048 c hc
  have h5 := sf_N5 h_root P hP σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hsub, -, -, -, -, -, -, -, -, -⟩ := sf_N2 P σ p f hσ hf hW4 hW inst h2048 c hc
  have hwork : 0 < (sfCtx P inst c).work.width := sf_work_pos P inst Reference.m2048 c _
  have hw := sf_N3c _ _ P.negation t _ hsub hW' ⟨hs.1, hs.2.1, hs.2.2⟩ hwork
  have hload : t.load = (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 := by
    have a := (hW'.load true).2.1
    have b := (h5 true).2.1
    omega
  obtain ⟨hup, hlo⟩ := sf_N3d t (coreLayout (sfCtx P inst c)).highWork _ hB
  intro ctrl L0
  have hL0 : L0 = sfL0 P σ p inst := rfl
  rw [hL0, hcore]
  have w := hw true
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · rw [w.2.1]; omega
  · rw [w.2.1]; omega

end Shor.AF.SF17p.PHM
