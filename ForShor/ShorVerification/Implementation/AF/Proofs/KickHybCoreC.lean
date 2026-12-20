import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakHand

/-!
# The hybrid kick board peak, coherent: the step-core walk (P-AF17pHC run 1, promoted by lane K)

`sf_runs/P-AF17pHC/run1/lean/Final.lean`, approved (kernel 1/1, judges faithful). Its declarations are kept verbatim,
moved into the namespace `Shor.AF.SF17p.PHC` so that the run's helpers (`sf_seq`, `sf_coreFor`, …) cannot clash with
those of other runs. `PHC.hybCoreC_proof (h_mid h_root h_ct) : SF17p.hybCoreC_Stmt` is the claim.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace Shor.AF.SF17p.PHC

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_C2_N4d sf_LW_mono sf_LWEq.toLW)

section Constructs
variable {m : NegationMethod} {L : Finset ℕ} {e : ℕ}

theorem sf_ofWF {g : LowGate} (h : Hybrid.WalkFact (scratchFor m) L g 0) : sf_LW m g L e :=
  ⟨(h true).2.2, (h true).1, by rw [(h true).2.1]; omega⟩

theorem sf_seq {a b : LowGate} (ha : sf_LW m a L e) (hb : sf_LW m b L e) : sf_LW m (a ;; b) L e := by
  have := sf_C2_N4a ha hb
  rwa [max_self] at this

theorem sf_seq3 {a b c : LowGate} (ha : sf_LW m a L e) (hb : sf_LW m b L e) (hc : sf_LW m c L e) :
    sf_LW m (a ;; b ;; c) L e := sf_seq ha (sf_seq hb hc)

theorem sf_load₂ {F : QFTSlot} {r : LowGate} {z : Reg} (hz : ∀ q ∈ z.qubits, q ∈ L)
    (hF : sf_LW m (F z) L e) (hr : sf_LW m r L e) : sf_LW m (load₂ F r z) L e := by
  unfold load₂
  exact sf_seq3 (sf_ofWF (retainedHadamards_fact m hz)) hr (sf_C2_N4d hF)

theorem sf_subtract₂ {F : QFTSlot} {r : LowGate} {z : Reg}
    (hF : sf_LW m (F z) L e) (hr : sf_LW m r L e) : sf_LW m (subtract₂ F r z) L e := by
  unfold subtract₂
  exact sf_seq3 hF hr (sf_C2_N4d hF)

theorem sf_fourierTranslate {F U : LowGate} (hF : sf_LW m F L e) (hU : sf_LW m U L e) :
    sf_LW m (fourierTranslate F U) L e := by
  unfold fourierTranslate; exact sf_seq3 hF hU (sf_C2_N4d hF)

theorem sf_computeCopyUncompute {C Y : LowGate} (hC : sf_LW m C L e) (hY : sf_LW m Y L e) :
    sf_LW m (computeCopyUncompute C Y) L e := by
  unfold computeCopyUncompute; exact sf_seq3 hC hY (sf_C2_N4d hC)

theorem sf_splitActions {F a b c : LowGate} (hF : sf_LW m F L e) (ha : sf_LW m a L e)
    (hb : sf_LW m b L e) (hc : sf_LW m c L e) : sf_LW m (splitActions F a b c) L e := by
  unfold splitActions
  exact sf_seq hF (sf_seq ha (sf_seq hb (sf_seq hc (sf_C2_N4d hF))))

theorem sf_fourierMulG {Fa F1 : LowGate} (ha : sf_LW m Fa L e) (h1 : sf_LW m F1 L e) :
    sf_LW m (fourierMulG Fa F1) L e := by
  unfold fourierMulG; exact sf_seq ha (sf_C2_N4d h1)

/-- A middle walks at the operand pair `(x, z)` for every angle. -/
def sf_SiteW (m : NegationMethod) (L : Finset ℕ) (e : ℕ) (M : Middle) (x z : Reg) : Prop :=
  ∀ θ, sf_LW m (M x z θ) L e

theorem sf_splitTransferWithHighG {M : Middle} {a : ℤ} {x high z : Reg} {Fz Fa F1 : LowGate}
    (hs1 : sf_SiteW m L e M high z) (hs : sf_SiteW m L e M x z)
    (hFz : sf_LW m Fz L e) (hFa : sf_LW m Fa L e) (hF1 : sf_LW m F1 L e) :
    sf_LW m (splitTransferWithHighG M a x high z Fz Fa F1) L e := by
  unfold splitTransferWithHighG
  split_ifs
  · unfold splitTransferG
    exact sf_splitActions hFz (hs _) (sf_fourierMulG hFa hF1) (hs _)
  · unfold splitTransferRegionG
    exact sf_splitActions hFz (sf_seq (hs1 _) (hs _)) (sf_fourierMulG hFa hF1) (hs _)

theorem sf_streamedComparatorG {M : Middle} {l : Hybrid.Layout} {N : ℕ} {Fz Fa F1 : LowGate}
    (hs1 : sf_SiteW m L e M l.highWork l.accum) (hs : sf_SiteW m L e M l.lowWork l.accum)
    (hFz : sf_LW m Fz L e) (hFa : sf_LW m Fa L e) (hF1 : sf_LW m F1 L e)
    (ht : l.top ∈ L) (hh : l.helper ∈ L) (hf : l.flag ∈ L) :
    sf_LW m (streamedComparatorG M l N Fz Fa F1) L e := by
  unfold streamedComparatorG streamBodyG
  have hm : sf_LW m (maskedCopy l) L e := sf_ofWF (maskedCopy_fact m l ht hh hf)
  exact sf_seq hm (sf_computeCopyUncompute (sf_splitTransferWithHighG hs1 hs hFz hFa hF1) hm)

theorem sf_scaledTranslationG {M : Middle} {a : ℤ} {source accum : Reg} {F : LowGate}
    (hs : sf_SiteW m L e M source accum) (hF : sf_LW m F L e) :
    sf_LW m (scaledTranslationG M a source accum F) L e := by
  unfold scaledTranslationG; exact sf_fourierTranslate hF (hs _)

theorem sf_step3G {M : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Hybrid.Step3.Layout data helper flag) {N : ℕ} {Fw Fd : LowGate}
    (hs : sf_SiteW m L e M (qubitReg flag) data)
    (hFw : sf_LW m Fw L e) (hFd : sf_LW m Fd L e)
    (hh : helper ∈ L) (hf : flag ∈ L) (hw : regQubitSet (Step3.wide layout) ⊆ L) :
    sf_LW m (Step3.step3G M layout N Fw Fd) L e := by
  unfold Step3.step3G Step3.comparisonG constantTranslationG
  have hC : sf_LW m (LowGate.CNOT helper flag) L e := sf_ofWF (WalkFact.CNOT m hh hf)
  exact sf_seq (sf_seq (sf_seq hC (sf_computeCopyUncompute
      (sf_fourierTranslate hFw (sf_ofWF (phaseGradient_fact m _ hw))) hC))
    (sf_ofWF (WalkFact.X m hf))) (sf_scaledTranslationG hs hFd)

theorem sf_coreFor {S : SiteProvider} {ctx : ArithmeticAQFT.ArithmeticContext}
    {s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag}
    (hW : ∀ q ∈ ctx.work.active.qubits, q ∈ L)
    (hh3 : step3Helper ctx ∈ L) (hfl : ctx.flag ∈ L) (hwide : regQubitSet (Step3.wide s) ⊆ L)
    (htop : dataTop ctx ∈ L) (hh4 : step4Helper ctx ∈ L)
    (h1 : sf_LW m (S.qft1 ctx.work.active) L e) (hload : sf_LW m S.load L e)
    (h2 : sf_LW m (S.qft2 (ctx.data.grow 1).active) L e) (hsub : sf_LW m S.subtract L e)
    (hw : sf_LW m (S.cmpWide (Step3.wide s)) L e) (hc : sf_LW m (S.cmpCarry (ctx.data.grow 1).active) L e)
    (hs3 : sf_SiteW m L e S.site3 (qubitReg ctx.flag) (ctx.data.grow 1).active)
    (ha : sf_LW m (S.cmpAccum (coreLayout ctx).accum) L e)
    (hsc : sf_LW m (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) L e)
    (hlow : sf_LW m (S.cmpLow (coreLayout ctx).lowWork) L e)
    (hs4h : sf_SiteW m L e S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum)
    (hs4l : sf_SiteW m L e S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum)
    (h5 : sf_LW m (S.qft5 ctx.work.active) L e) (hunload : sf_LW m S.unload L e) :
    sf_LW m (S.coreFor ctx s) L e := by
  unfold SiteProvider.coreFor SiteProvider.stage3 SiteProvider.stage4
  refine sf_seq (sf_load₂ hW h1 hload) (sf_seq (sf_subtract₂ h2 hsub) (sf_seq ?_ (sf_seq ?_
    (sf_C2_N4d (sf_load₂ hW h5 hunload)))))
  · exact sf_step3G s hs3 hw hc hh3 hfl hwide
  · exact sf_streamedComparatorG hs4h hs4l ha hsc hlow htop hh4 hfl

end Constructs

theorem sf_kickSize (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    KickSizeOK inst Reference.m2048 := by
  refine ⟨lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) (by norm_num)), ?_⟩
  unfold Reference.m2048
  exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem sf_take1 {l : List ℕ} {q : ℕ} (h : q ∈ l.take 1) : q = l[0]! := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; simp [h]

theorem sf_grow_mem (e : ExtReg) {q : ℕ} (h : q ∈ (e.grow 1).active.qubits) :
    q ∈ e.active.qubits ∨ q = e.reserve.qubits[0]! := by
  simp only [ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (sf_take1 h)

theorem hybCoreC_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    SF17p.hybCoreC_Stmt := by
  intro P hP σ p f hσ hf hW4 hW64 inst h2048 c hc q hq L0
  apply kW_of_LW
  have hσOK : ScopesOK σ p := ⟨hW4, hW64⟩
  have hK := sf_kickSize inst h2048
  obtain ⟨hF, hT, hge, htI, -, -, -⟩ := SF16.sf_hyb_run_facts P σ p hσOK inst Reference.m2048 .gadget
  set Lw := PhaseProductLowerer.ofPolicyShaved P with hLw
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048 with hRL
  set k := hybridRun P σ p inst Reference.m2048 with hk
  have hfit : ∀ s, LayoutFits f p k.lay := fun s => by
    have := SF16.sf_N8_layoutFits σ p hσOK (layoutTop RL) none s f (hσ s)
    have e : SF16.sf_relabel σ f = f := by
      cases f with
      | b2u => simp [SF16.sf_relabel, KScopes.anyB2r, hσ]
      | b2r j => rfl
      | b3 => exact absurd rfl hf
    rw [e] at this; exact this
  set ctx := refContextL Lw inst Reference.m2048 c q with hctx
  set ctx' := refContextL Lw inst Reference.m2048 1 (RL.x.active.qubits.headD 0) with hctx'
  have hCL : IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 =
      regQubitSet RL.x.active ∪ regQubitSet RL.data.active ∪ regQubitSet RL.work.active ∪
        {RL.flag, dataTop ctx', step4Helper ctx'} := rfl
  have hL0 : L0 = IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 ∪ regQubitSet k.lay.cat := rfl
  have hdT : dataTop ctx = dataTop ctx' := rfl
  have h4T : step4Helper ctx = step4Helper ctx' := rfl
  have hlt : ∀ x ∈ IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048, x < layoutTop RL := by
    intro x hx
    rw [hCL] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, QubitCount.mem_regQubitSet] at hx
    rcases hx with ((hx | hx) | hx) | hx | hx | hx
    · exact SF16.sf_layoutTop_gt _ _ (Or.inl (List.mem_append_left _ hx))
    · exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inl (List.mem_append_left _ hx)))
    · exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hx))))
    · exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inr (Or.inr hx))))
    · subst hx
      exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inl (List.mem_append_right _ (dataTop_mem ctx'))))
    · subst hx
      exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inl (List.mem_append_right _ (step4Helper_mem ctx')))))
  have hcl : ∀ x, x ∈ IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 → x ∈ L0 :=
    fun x hx => Finset.mem_union_left _ hx
  have hcatL0 : regQubitSet k.lay.cat ⊆ L0 := Finset.subset_union_right
  have hcc : Shor.Disjoint k.lay.cat k.lay.car := (hfit .qftWork).2.1
  have hcar : _root_.Disjoint L0 (regQubitSet k.lay.car) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [QubitCount.mem_regQubitSet] at hx'
    rw [hL0, Finset.mem_union] at hx
    rcases hx with hx | hx
    · have := hlt x hx
      have := hge x (List.mem_append_right _ hx')
      omega
    · exact hcc (QubitCount.mem_regQubitSet.mp hx) hx'
  have ht1 : k.lay.tIdle ∉ k.lay.cat.qubits := by
    intro h
    simp [k, hybridRun, runLayout, KLayout.above, Reg.interval] at h
    omega
  have ht2 : k.lay.tIdle ∉ k.lay.car.qubits := by
    intro h
    simp [k, hybridRun, runLayout, KLayout.above, Reg.interval] at h
  have ht : k.lay.t ∉ L0 := by
    rw [hT, hL0, Finset.mem_union, not_or]
    refine ⟨fun h => ?_, fun h => ht1 (QubitCount.mem_regQubitSet.mp h)⟩
    have := hlt _ h
    omega
  have hcar' : _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) := by
    rw [Finset.disjoint_union_left]
    refine ⟨hcar, ?_⟩
    rw [Finset.disjoint_singleton_left, hT, QubitCount.mem_regQubitSet]
    exact ht2
  -- registers of the call context inside `L0`
  have mX : ∀ x ∈ RL.x.active.qubits, x ∈ L0 := fun x hx => hcl x (by
    rw [hCL]; simp only [Finset.mem_union, QubitCount.mem_regQubitSet]; exact Or.inl (Or.inl (Or.inl hx)))
  have mD : ∀ x ∈ ctx.data.active.qubits, x ∈ L0 := fun x hx => hcl x (by
    rw [hCL]; simp only [Finset.mem_union, QubitCount.mem_regQubitSet]; exact Or.inl (Or.inl (Or.inr hx)))
  have mW : ∀ x ∈ ctx.work.active.qubits, x ∈ L0 := fun x hx => hcl x (by
    rw [hCL]; simp only [Finset.mem_union, QubitCount.mem_regQubitSet]; exact Or.inl (Or.inr hx))
  have mF : ctx.flag ∈ L0 := hcl _ (by rw [hCL]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have mT : dataTop ctx ∈ L0 := hcl _ (by rw [hCL, hdT]; simp)
  have m4 : step4Helper ctx ∈ L0 := hcl _ (by rw [hCL, h4T]; simp)
  have mC : ∀ x ∈ (ctx.data.grow 1).active.qubits, x ∈ L0 := by
    intro x hx
    rcases sf_grow_mem _ hx with h | h
    · exact mD x h
    · rw [h]; exact mT
  have mLow : ∀ x ∈ (coreLayout ctx).lowWork.qubits, x ∈ L0 := fun x h => mW x (by
    simp only [coreLayout, Reg.take] at h; exact List.mem_of_mem_take h)
  have mHigh : ∀ x ∈ (coreLayout ctx).highWork.qubits, x ∈ L0 := fun x h => mW x (by
    simp only [coreLayout, Reg.drop] at h; exact List.mem_of_mem_drop h)
  have mAcc : ∀ x ∈ (coreLayout ctx).accum.qubits, x ∈ L0 := by
    intro x h
    simp only [Layout.accum_qubits, coreLayout, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact mD x h
    · rw [h]; exact m4
  have mFl : ∀ x ∈ (qubitReg ctx.flag).qubits, x ∈ L0 := by
    intro x h; simp only [qubitReg, Reg.singleton, List.mem_singleton] at h; rw [h]; exact mF
  have hq0 : q ∈ L0 := mX q hq
  -- widths
  obtain ⟨-, hd21, hw23, -⟩ := SF16.sf_ref_widths inst Reference.m2048 hK
  have hbig : (2:ℕ) ^ 23 + 4 < bigMstar := by unfold bigMstar; norm_num
  have h2123 : (2:ℕ) ^ 21 < 2 ^ 23 := by norm_num
  have wD : regSize ctx.data.active < 2 ^ 21 := by
    show Reg.width (Reg.interval _ _) < _
    rw [SF16.sf_interval_width]; exact hd21
  have wW : regSize ctx.work.active < 2 ^ 23 := by
    show Reg.width (Reg.interval _ _) < _
    rw [SF16.sf_interval_width]; exact hw23
  have wC : regSize (ctx.data.grow 1).active < bigMstar := by
    have := SF16.sf_regSize_grow_le ctx.data; omega
  have wLow : regSize (coreLayout ctx).lowWork < bigMstar := by
    have : regSize (coreLayout ctx).lowWork ≤ regSize ctx.work.active := by
      simp only [coreLayout, regSize, Reg.width, Reg.take, List.length_take]; omega
    omega
  have wHigh : regSize (coreLayout ctx).highWork < bigMstar := by
    have : regSize (coreLayout ctx).highWork ≤ regSize ctx.work.active := by
      simp only [coreLayout, regSize, Reg.width, Reg.drop, List.length_drop]; omega
    omega
  have wAcc : regSize (coreLayout ctx).accum < bigMstar := by
    have : regSize (coreLayout ctx).accum = regSize ctx.data.active + 1 := by
      simp [Layout.accum, regSize, Reg.width, Reg.append, qubitReg, Reg.singleton, coreLayout]
    omega
  have wFl : regSize (qubitReg ctx.flag) < bigMstar := by
    simp [qubitReg, Reg.singleton, regSize, Reg.width, bigMstar]
  have wWk : regSize ctx.work.active < bigMstar := by omega
  have m3 : step3Helper ctx ∈ L0 := by
    apply mW
    refine Hybrid.getElem!_zero_mem _ ?_
    have hN : 1 ≤ inst.N := by have := inst.range; omega
    have hd : 1 ≤ Reference.referenceDataWidth inst := by
      unfold Reference.referenceDataWidth
      exact (Nat.le_log2 (by omega)).mpr (by omega)
    have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
      (L := Lw) (inst := inst) (m := Reference.m2048)
    show 0 < regSize RL.work.active
    rw [hRL, hw]; omega
  -- kicked slots
  have rq : ∀ r : Reg, (∀ x ∈ r.qubits, x ∈ L0) → regQubitSet r ⊆ L0 :=
    fun r h x hx => h x (QubitCount.mem_regQubitSet.mp hx)
  have CT : ∀ s (a : ℤ) (r : Reg), (∀ x ∈ r.qubits, x ∈ L0) → regSize r < bigMstar →
      sf_LW P.negation (scaledCT (middleK P .bands Lw k s) a r) L0 (k.lay.car.width + 1) :=
    fun s a r hr hw => sf_LW_mono (h_ct P hP .bands Lw k s f (hσ s) rfl hf (hfit s) a r L0 (rq r hr) hcatL0
      hcar hw) (by omega)
  have MID : ∀ (s : KScope) (x z : Reg), (∀ y ∈ x.qubits, y ∈ L0) → (∀ y ∈ z.qubits, y ∈ L0) →
      regSize x < bigMstar → regSize z < bigMstar →
      sf_SiteW P.negation L0 (k.lay.car.width + 1) (middleK P .bands Lw k s) x z :=
    fun s x z hx hz wx wz θ => sf_LW_mono (h_mid P hP .bands Lw k s f (hσ s) rfl hf (hfit s) x z θ L0
      (rq x hx) (rq z hz) hcatL0 hcar (fun _ => ⟨wx, wz⟩)) (by omega)
  have ROOT : ∀ s (ctrl : Option ℕ) phi (x z : Reg), (∀ y ∈ x.qubits, y ∈ L0) → (∀ y ∈ z.qubits, y ∈ L0) →
      regSize x < bigMstar → regSize z < bigMstar → (∀ c, ctrl = some c → c ∈ L0) →
      sf_LW P.negation (rootK P .bands Lw k s ctrl phi x z) L0 (k.lay.car.width + 1) := by
    intro s ctrl phi x z hx hz wx wz hc'
    refine sf_LW_mono (h_root P hP .bands Lw k s f (hσ s) rfl hf (hfit s) hF ctrl phi x z L0 (rq x hx) (rq z hz)
      hc' ht hcatL0 hcar' (fun _ => ⟨wx, wz⟩)) ?_
    split <;> omega
  unfold afCoreAtK
  dsimp only
  split
  next hs =>
    have lay : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag := ⟨hs.1, hs.2.1, hs.2.2⟩
    have mWide : ∀ x ∈ (Step3.wide lay).qubits, x ∈ L0 := by
      intro x h
      simp only [Step3.wide, Reg.append, qubitReg, Reg.singleton, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact mC x h
      · rw [h]; exact m3
    have wWide : regSize (Step3.wide lay) < bigMstar := by
      have e : regSize (Step3.wide lay) = regSize (ctx.data.grow 1).active + 1 := by
        simp [Step3.wide, regSize, Reg.width, Reg.append, qubitReg, Reg.singleton]
      have := SF16.sf_regSize_grow_le ctx.data
      omega
    exact sf_coreFor (S := afProviderK P .bands Lw k ctx) (s := lay) mW m3 mF (rq _ mWide) mT m4
      (CT .qftWork 1 _ mW wWk)
      (ROOT .step1 (some ctx.ctrl) _ _ _ mD mW (by omega) wWk (fun c h => by cases h; exact hq0))
      (CT .qftData 1 _ mC wC)
      (ROOT .step2 none _ _ _ mW mC wWk wC (fun c h => by cases h))
      (CT .qftComparator 1 _ mWide wWide) (CT .qftComparator 1 _ mC wC)
      (MID .hybridSite _ _ mFl mC wFl wC)
      (CT .qftComparator 1 _ mAcc wAcc) (CT .qftComparator _ _ mLow wLow) (CT .qftComparator 1 _ mLow wLow)
      (MID .step4 _ _ mHigh mAcc wHigh wAcc) (MID .step4 _ _ mLow mAcc wLow wAcc)
      (CT .qftWork 1 _ mW wWk)
      (ROOT .step5 (some ctx.ctrl) _ _ _ mC mW wC wWk (fun c h => by cases h; exact hq0))
  next =>
    exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L0 (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)

end Shor.AF.SF17p.PHC
