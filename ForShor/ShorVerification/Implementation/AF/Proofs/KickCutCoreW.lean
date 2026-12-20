import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybCoreM
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybCoreC
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutPeakA

/-!
# #17h: the cut and flag core walks at 2048, by hand (lane K; package P-AF17hW not run)

The four core-walk nodes `SF17h.cutCoreM_Stmt`, `cutCoreC_Stmt`, `flagCoreM_Stmt`, `flagCoreC_Stmt`, reusing the
approved P-AF17pHM / HC proofs:
* the upper bound is P-AF17pHC's `PHC.sf_coreFor` (the core over any provider at a live set `L`, every slot at most
  `carries + 1`) and its flag-carry twin `sf_coreForFlag` (here), over `afCutProviderK` with the cut slots
  (`cutSlot_LW`, `memberSlot_LW`: kicked Cooley-Tukey `ct_proof`, kicked truncated `approxCT_LW`, the printed
  leading-bit / classic plans at `+0`), from `hybridBase ctx ⊆ L` (`cutCore_LW`);
* the lower bound is P-AF17pHM's `PHM.sf_N5` (the controlled load root reaches `carries + 1`): the load root and its
  slot are the hybrid's, and both cores begin with them;
* the flag hybrid's core is the cut core with no cut and the flag-carry Step 3 (`afFlagCoreAtLK_eq`).
Helpers are in `Shor.AF.SF17h.PW`.
-/

set_option autoImplicit false

namespace Shor.AF.SF17h.PW

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid ArithmeticAQFT
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4c sf_C2_N4d sf_C2_N4e sf_LW_mono sf_LWEq.toLW)
open Shor.AF.SF17p.PHC (sf_ofWF sf_seq sf_load₂ sf_subtract₂ sf_fourierTranslate sf_scaledTranslationG
  sf_streamedComparatorG sf_SiteW sf_coreFor)

/-- A truncated Cooley-Tukey slot over a kicked middle (`approxCTWith`, the retained terms on `highReg` operands). -/
theorem approxCT_LW (h_mid : SF17p.mid_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (Lw : PhaseProductLowerer) (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget)
    (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay) (tt : ℕ) (L : Finset ℕ) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regQubitSet r ⊆ L → regSize r < bigMstar →
      sf_LW P.negation (approxCTWith (middleK P t Lw k s) tt r) L k.lay.car.width := by
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    change sf_LW _ (leadingCTWith (middleK P t Lw k s) tt r) L _
    rw [leadingCTWith_of_zero _ _ (by omega)]
    exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
  | succ n ih =>
    intro r hr hL hB
    change sf_LW _ (leadingCTWith (middleK P t Lw k s) tt r) L _
    by_cases h0 : regSize r = 0
    · rw [leadingCTWith_of_zero _ _ h0]
      exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
    by_cases h1 : regSize r = 1
    · rw [leadingCTWith_of_one _ _ h1]
      refine sf_LW_mono (sf_C2_N4c _ _ rfl L ?_).toLW (Nat.zero_le _)
      simp only [LowGate.usedQubits, Finset.singleton_subset_iff]
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    rw [leadingCTWith_of_two _ _ h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) ((regQubitSet_rightReg r).trans hL)
      (by rw [regSize_rightReg]; omega)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) ((regQubitSet_leftReg r).trans hL)
      (by rw [regSize_leftReg]; omega)
    have hxw : (highReg (leftReg r) tt).width < bigMstar := by
      show regSize (highReg (leftReg r) tt) < bigMstar
      rw [regSize_highReg', regSize_leftReg]; omega
    have hzw : (highReg (rightReg r) tt).width < bigMstar := by
      show regSize (highReg (rightReg r) tt) < bigMstar
      rw [regSize_highReg', regSize_rightReg]; omega
    have fM := h_mid P hP t Lw k s f hσ hmode hf hfit (highReg (leftReg r) tt) (highReg (rightReg r) tt)
      (2 / (ASize (highReg (leftReg r) tt) * ASize (highReg (rightReg r) tt))) L
      (((regQubitSet_highReg _ tt).trans (regQubitSet_leftReg r)).trans hL)
      (((regQubitSet_highReg _ tt).trans (regQubitSet_rightReg r)).trans hL) hcat hcar (fun _ => ⟨hxw, hzw⟩)
    have fX : sf_LW P.negation (LowGate.RadixReverse r (regSize r / 2)) L 0 :=
      (sf_C2_N4c _ _ rfl L (by simpa [LowGate.usedQubits, regQubitSet] using hL)).toLW
    have := sf_C2_N4a fR (sf_C2_N4a fM (sf_C2_N4a fL fX))
    exact sf_LW_mono this (by simp)

section Slots

variable (h_mid : SF17p.mid_Stmt) (h_ct : SF17p.ct_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
  (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun) (f : Form) (hσ : ∀ s, k.σ s = some f)
  (hmode : k.mode = .gadget) (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay) (L : Finset ℕ)
  (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint L (regQubitSet k.lay.car))
include h_mid h_ct hP hσ hmode hf hfit hcat hcar

/-- A `work` / `data` slot under a cut, kicked or printed: at most `carries + 1`. -/
theorem cutSlot_LW (s : KScope) (c : Option _root_.Shor.HybridCut) (r : Reg) (hr : regQubitSet r ⊆ L)
    (hw : regSize r < bigMstar) :
    sf_LW P.negation (afCutSlotK P t Lw k s c r) L (k.lay.car.width + 1) := by
  rcases c with _ | ⟨tt⟩ | ⟨tt⟩ | ⟨mm⟩
  · exact sf_LW_mono (h_ct P hP t Lw k s f (hσ s) hmode hf hfit 1 r L hr hcat hcar hw) (by omega)
  · exact sf_LW_mono (approxCT_LW h_mid P hP t Lw k s f (hσ s) hmode hf hfit tt L hcat hcar _ r le_rfl hr hw)
      (by omega)
  · exact sf_ofWF (aqftSlot_fact P.negation tt hr)
  · exact sf_ofWF (classicSlot_fact P.negation mm hr)

/-- A comparator member under a cut: at most `carries + 1`. -/
theorem memberSlot_LW (c : Option ℕ) (r : Reg) (hr : regQubitSet r ⊆ L) (hw : regSize r < bigMstar) :
    sf_LW P.negation (afMemberSlotK P t Lw k c r) L (k.lay.car.width + 1) := by
  rcases c with _ | tt
  · exact sf_LW_mono (h_ct P hP t Lw k .qftComparator f (hσ _) hmode hf hfit 1 r L hr hcat hcar hw) (by omega)
  · exact sf_LW_mono (approxCT_LW h_mid P hP t Lw k .qftComparator f (hσ _) hmode hf hfit tt L hcat hcar _ r le_rfl
      hr hw) (by omega)

end Slots

section Flag
variable {m : NegationMethod} {L : Finset ℕ} {e : ℕ}

/-- The flag-carry Step 3 (`Step3.step3FlagG`) on its slots. -/
theorem sf_step3FlagG {M : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Hybrid.Step3.Layout data helper flag) {N : ℕ} {Fw Fd : LowGate}
    (hs : sf_SiteW m L e M (qubitReg flag) data) (hFw : sf_LW m Fw L e) (hFd : sf_LW m Fd L e)
    (hf : flag ∈ L) (hfL : regQubitSet (Step3.flagWord data flag layout.flagOutside) ⊆ L) :
    sf_LW m (Step3.step3FlagG M layout N Fw Fd) L e := by
  unfold Step3.step3FlagG constantTranslationG
  exact sf_seq (sf_fourierTranslate hFw (sf_ofWF (phaseGradient_fact m _ hfL)))
    (sf_seq (sf_scaledTranslationG hs hFd) (sf_ofWF (WalkFact.X m hf)))

/-- The flag-carry core over any provider (`PHC.sf_coreFor` with `stage3Flag`). -/
theorem sf_coreForFlag {S : SiteProvider} {ctx : ArithmeticAQFT.ArithmeticContext}
    {s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag}
    (hW : ∀ q ∈ ctx.work.active.qubits, q ∈ L) (hfl : ctx.flag ∈ L)
    (hFW : regQubitSet (flagWordOf ctx) ⊆ L) (htop : dataTop ctx ∈ L) (hh4 : step4Helper ctx ∈ L)
    (h1 : sf_LW m (S.qft1 ctx.work.active) L e) (hload : sf_LW m S.load L e)
    (h2 : sf_LW m (S.qft2 (ctx.data.grow 1).active) L e) (hsub : sf_LW m S.subtract L e)
    (hw : sf_LW m (S.cmpWide (flagWordOf ctx)) L e) (hc : sf_LW m (S.cmpCarry (ctx.data.grow 1).active) L e)
    (hs3 : sf_SiteW m L e S.site3 (qubitReg ctx.flag) (ctx.data.grow 1).active)
    (ha : sf_LW m (S.cmpAccum (coreLayout ctx).accum) L e)
    (hsc : sf_LW m (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) L e)
    (hlow : sf_LW m (S.cmpLow (coreLayout ctx).lowWork) L e)
    (hs4h : sf_SiteW m L e S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum)
    (hs4l : sf_SiteW m L e S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum)
    (h5 : sf_LW m (S.qft5 ctx.work.active) L e) (hunload : sf_LW m S.unload L e) :
    sf_LW m (S.coreForFlag ctx s) L e := by
  unfold SiteProvider.coreForFlag SiteProvider.stage3Flag SiteProvider.stage4
  have hfw : regQubitSet (Step3.flagWord (ctx.data.grow 1).active ctx.flag s.flagOutside) ⊆ L := by
    rw [flagWord_eq_flagWordOf ctx s]; exact hFW
  refine sf_seq (sf_load₂ hW h1 hload) (sf_seq (sf_subtract₂ h2 hsub) (sf_seq ?_ (sf_seq ?_
    (sf_C2_N4d (sf_load₂ hW h5 hunload)))))
  · exact sf_step3FlagG s hs3 hw hc hfl hfw
  · exact sf_streamedComparatorG hs4h hs4l ha hsc hlow htop hh4 hfl

end Flag

/-- **The cut core, either Step 3, at a live set over the core's base** (any tree `t` and lowerer `Lw`). -/
theorem cutCore_LW (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (f : Form) (hσ : ∀ s, k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay)
    (hF : k.lay.tFresh = true) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (ctx : ArithmeticAQFT.ArithmeticContext) (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (hwork : 0 < ctx.work.width) (L : Finset ℕ) (hsub : hybridBase ctx ⊆ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcard : L.card < bigMstar) (ht : k.lay.t ∉ L)
    (hcar' : _root_.Disjoint (L ∪ {k.lay.t}) (regQubitSet k.lay.car)) :
    sf_LW P.negation (if flag then (afCutProviderK P t Lw k ctx a).coreForFlag ctx s
      else (afCutProviderK P t Lw k ctx a).coreFor ctx s) L (k.lay.car.width + 1) := by
  have hcar : _root_.Disjoint L (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hcar'
  have rw' : ∀ r : Reg, regQubitSet r ⊆ L → regSize r < bigMstar := fun r hr => by
    have := Finset.card_le_card hr
    rw [QubitCount.card_regQubitSet] at this
    omega
  have pt : ∀ {r : Reg}, regQubitSet r ⊆ L → ∀ q ∈ r.qubits, q ∈ L := fun hr q hq =>
    hr (QubitCount.mem_regQubitSet.mpr hq)
  have sW := work_sub_hybridBase.trans hsub
  have sD := data_sub_hybridBase.trans hsub
  have sC := dataCarry_sub_hybridBase.trans hsub
  have sA := accum_sub_hybridBase.trans hsub
  have sLo := lowWork_sub_hybridBase.trans hsub
  have sHi := highWork_sub_hybridBase.trans hsub
  have sFW := flagWordOf_sub_hybridBase.trans hsub
  have sWide := (wide_sub_hybridBase hwork s).trans hsub
  have mF := hsub flag_mem_hybridBase
  have mT := hsub dataTop_mem_hybridBase
  have m4 := hsub step4Helper_mem_hybridBase
  have m3 := hsub (work_mem_hybridBase (step3Helper_mem_work ctx hwork))
  have mC := hsub ctrl_mem_hybridBase
  have sFl : regQubitSet (qubitReg ctx.flag) ⊆ L := by
    intro q hq
    simp only [QubitCount.mem_regQubitSet, qubitReg, Reg.singleton, List.mem_singleton] at hq
    rw [hq]; exact mF
  have CS := fun s' c r hr => cutSlot_LW h_mid h_ct P hP t Lw k f hσ hmode hf hfit L hcat hcar s' c r hr (rw' r hr)
  have MS := fun c r hr => memberSlot_LW h_mid h_ct P hP t Lw k f hσ hmode hf hfit L hcat hcar c r hr (rw' r hr)
  have CT : ∀ (aa : ℤ) (r : Reg), regQubitSet r ⊆ L →
      sf_LW P.negation (scaledCT (middleK P t Lw k .qftComparator) aa r) L (k.lay.car.width + 1) :=
    fun aa r hr => sf_LW_mono (h_ct P hP t Lw k .qftComparator f (hσ _) hmode hf hfit aa r L hr hcat hcar
      (rw' r hr)) (by omega)
  have MID : ∀ (s : KScope) (x z : Reg), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      sf_SiteW P.negation L (k.lay.car.width + 1) (middleK P t Lw k s) x z :=
    fun s x z hx hz θ => sf_LW_mono (h_mid P hP t Lw k s f (hσ s) hmode hf hfit x z θ L hx hz hcat hcar
      (fun _ => ⟨rw' x hx, rw' z hz⟩)) (by omega)
  have ROOT : ∀ s' (ctrl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      (∀ c, ctrl = some c → c ∈ L) →
      sf_LW P.negation (rootK P t Lw k s' ctrl phi x z) L (k.lay.car.width + 1) := by
    intro s' ctrl phi x z hx hz hc'
    refine sf_LW_mono (h_root P hP t Lw k s' f (hσ s') hmode hf hfit hF ctrl phi x z L hx hz hc' ht hcat hcar'
      (fun _ => ⟨rw' x hx, rw' z hz⟩)) ?_
    split <;> omega
  have hLoad := ROOT .step1 (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) _ _ sD sW (fun c h => by cases h; exact mC)
  have hSub := ROOT .step2 none (step2Coefficient ctx.N ctx.data ctx.work) _ _ sW sC (fun c h => by cases h)
  have hUnl := ROOT .step5 (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) _ _ sC sW
    (fun c h => by cases h; exact mC)
  cases flag with
  | false =>
    exact sf_coreFor (S := afCutProviderK P t Lw k ctx a) (s := s) (pt sW) m3 mF sWide mT m4
      (CS .qftWork a.t1 _ sW) hLoad (CS .qftData a.t2 _ sC) hSub
      (MS a.wide _ sWide) (MS a.carry _ sC) (MID .hybridSite _ _ sFl sC) (MS a.accum _ sA) (CT _ _ sLo) (MS a.low _ sLo)
      (MID .step4 _ _ sHi sA) (MID .step4 _ _ sLo sA) (CS .qftWork a.t5 _ sW) hUnl
  | true =>
    exact sf_coreForFlag (S := afCutProviderK P t Lw k ctx a) (s := s) (pt sW) mF sFW mT m4
      (CS .qftWork a.t1 _ sW) hLoad (CS .qftData a.t2 _ sC) hSub
      (MS a.wide _ sFW) (MS a.carry _ sC) (MID .hybridSite _ _ sFl sC) (MS a.accum _ sA) (CT _ _ sLo) (MS a.low _ sLo)
      (MID .step4 _ _ sHi sA) (MID .step4 _ _ sLo sA) (CS .qftWork a.t5 _ sW) hUnl

/-- Every core over a provider begins with the load root after the retained Hadamards: its peak is below the core's. -/
theorem load_lb (m : NegationMethod) (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext) (L : Finset ℕ)
    (rest : LowGate) (hW : ∀ q ∈ ctx.work.active.qubits, q ∈ L) :
    peak (scratchFor m) S.load true L ≤
      peak (scratchFor m) (LowGate.seq (load₂ S.qft1 S.load ctx.work.active) rest) true L := by
  have hH := retainedHadamards_fact m hW
  unfold load₂
  refine le_trans ?_ (sf_C2_N4e m _ _ L).1
  refine le_trans ?_ (sf_C2_N4e m _ _ L).2
  rw [(hH true).1]
  exact (sf_C2_N4e m _ _ L).1

end Shor.AF.SF17h.PW

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4c)

/-- The flag hybrid's core is the cut core with no cut and the flag-carry Step 3. -/
theorem afFlagCoreAtLK_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) (mode : KMode) :
    afFlagCoreAtLK P t Lw σ p inst m c ctrl mode = afCutCoreAtLK P t Lw σ p {} true inst m c ctrl mode := rfl

/-- **cutCoreM**, from `mid`, `root`, `ct` (P-AF17pHM's facts `PHM.sf_N1`, `sf_N2`, `sf_N5`). -/
theorem cutCoreM_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    cutCoreM_Stmt := by
  intro P hP σ p f hσ hf hW4 hW64 a flag inst hN c hc
  dsimp only
  obtain ⟨hs, -, hbase⟩ := SF17p.PHM.sf_N1 P σ p inst c hc
  obtain ⟨hsub, hcat, hF, ht, hcar', -, -, hmode, hfit, -⟩ := SF17p.PHM.sf_N2 P σ p f hσ hf hW4 hW64 inst hN c hc
  have h5 := SF17p.PHM.sf_N5 h_root P hP σ p f hσ hf hW4 hW64 inst hN c hc
  have hwork := SF17p.PHM.sf_work_pos P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)
  set k := hybridRun P σ p inst Reference.m2048 with hk
  set ctx := SF17p.PHM.sfCtx P inst c with hctx
  set L0 := SF17p.PHM.sfL0 P σ p inst with hL0
  have hcard : L0.card < bigMstar := by
    have h2 : (measuredBaseK P inst Reference.m2048).card = 4399 := Hybrid.AFP15.base_card P inst hN
    have h3 : (regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat).card ≤ 64 := by
      rw [QubitCount.card_regQubitSet, (h17_hybRun_lay P σ p inst Reference.m2048 f hσ hf hW4 .gadget).1]
      cases f <;> simp only [catW] <;> omega
    have h4 : L0.card ≤ 4399 + 64 :=
      (Finset.card_union_le _ _).trans (by rw [h2]; omega)
    unfold bigMstar; omega
  have e : afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst Reference.m2048 c
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048) =
      if flag then (afCutProviderK P .bands (ofPolicyShaved P) k ctx a).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
      else (afCutProviderK P .bands (ofPolicyShaved P) k ctx a).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩ := by
    unfold afCutCoreAtLK
    exact dite_eq_left_of_eq_true (eq_true hs)
  have hup := PW.cutCore_LW h_mid h_root h_ct P hP .bands (ofPolicyShaved P) k f hσ hmode hf hfit hF a flag ctx
    ⟨hs.1, hs.2.1, hs.2.2⟩ hwork L0 hsub hcat hcard ht hcar'
  have hW : ∀ q ∈ ctx.work.active.qubits, q ∈ L0 := fun q hq =>
    hsub (work_sub_hybridBase (QubitCount.mem_regQubitSet.mpr hq))
  have hlb : L0.card + (k.lay.car.width + 1) ≤ peak (scratchFor P.negation)
      (if flag then (afCutProviderK P .bands (ofPolicyShaved P) k ctx a).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
      else (afCutProviderK P .bands (ofPolicyShaved P) k ctx a).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩) true L0 := by
    rw [← (h5 true).2.1]
    cases flag
    · exact PW.load_lb _ (afCutProviderK P .bands (ofPolicyShaved P) k ctx a) ctx L0 _ hW
    · exact PW.load_lb _ (afCutProviderK P .bands (ofPolicyShaved P) k ctx a) ctx L0 _ hW
  show SF17p.kW P.negation (afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst Reference.m2048 c
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)) L0 L0
      (L0.card + (k.lay.car.width + 1)) ∧ _
  rw [e]
  exact ⟨SF17p.kW_of_LW hup, hlb⟩


/-- **cutCoreC**, from `mid`, `root`, `ct`. -/
theorem cutCoreC_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    cutCoreC_Stmt := by
  intro P hP σ p f hσ hf hW4 hW64 a flag inst hN c hc q hq
  dsimp only
  obtain ⟨-, -, hF, -, -, -, -, hmode, hfit, -⟩ := SF17p.PHM.sf_N2 P σ p f hσ hf hW4 hW64 inst hN c hc
  obtain ⟨-, hT, hge, htI, -, -, -⟩ := SF16.sf_hyb_run_facts P σ p ⟨hW4, hW64⟩ inst Reference.m2048 .gadget
  set Lw := ofPolicyShaved P with hLw
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048 with hRL
  set k := hybridRun P σ p inst Reference.m2048 with hk
  set ctx := refContextL Lw inst Reference.m2048 c q with hctx
  set ctx' := refContextL Lw inst Reference.m2048 1 (RL.x.active.qubits.headD 0) with hctx'
  set Lc := IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 with hLc
  set L0 := Lc ∪ regQubitSet k.lay.cat with hL0
  have hCL : Lc = regQubitSet RL.x.active ∪ regQubitSet RL.data.active ∪ regQubitSet RL.work.active ∪
      {RL.flag, dataTop ctx', step4Helper ctx'} := rfl
  have hlt : ∀ x ∈ Lc, x < layoutTop RL := h17_coherentLive_lt P inst Reference.m2048
  have hcl : ∀ x, x ∈ Lc → x ∈ L0 := fun x hx => Finset.mem_union_left _ hx
  have hsub : hybridBase ctx ⊆ L0 := by
    intro x hx
    apply hcl
    rw [hCL]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, QubitCount.mem_regQubitSet]
    rcases mem_hybridBase.1 hx with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (by rw [h]; exact hq)))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hcatL0 : regQubitSet k.lay.cat ⊆ L0 := Finset.subset_union_right
  have hcc : Shor.Disjoint k.lay.cat k.lay.car := hfit.2.1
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
  have hcard : L0.card < bigMstar := by
    have h2 : Lc.card = Reference.referenceXWidth inst + 4398 := Hybrid.AFP14.sf_card P inst hN
    have h3 : (regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat).card ≤ 64 := by
      rw [QubitCount.card_regQubitSet, (h17_hybRun_lay P σ p inst Reference.m2048 f hσ hf hW4 .gadget).1]
      cases f <;> simp only [catW] <;> omega
    have h3' : (regQubitSet k.lay.cat).card ≤ 64 := h3
    obtain ⟨-, -, -, hxW⟩ := QubitCount.reference_widths_2048 hN
    have h4 : L0.card ≤ Reference.referenceXWidth inst + 4398 + 64 :=
      (Finset.card_union_le _ _).trans (by rw [h2]; omega)
    unfold bigMstar; omega
  have hwork := SF17p.PHM.sf_work_pos P inst Reference.m2048 c q
  show SF17p.kW P.negation (afCutCoreAtLK P .bands Lw σ p a flag inst Reference.m2048 c q) L0 L0
    (L0.card + (k.lay.car.width + 1))
  unfold afCutCoreAtLK
  dsimp only
  split
  next hs =>
    exact SF17p.kW_of_LW (PW.cutCore_LW h_mid h_root h_ct P hP .bands Lw k f hσ hmode hf hfit hF a flag ctx
      ⟨hs.1, hs.2.1, hs.2.2⟩ hwork L0 hsub hcatL0 hcard ht hcar')
  next =>
    exact ⟨by simp [after], by simp [peak]⟩

/-- **flagCoreM**: the cut core with no cut and the flag-carry Step 3. -/
theorem flagCoreM_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    flagCoreM_Stmt := fun P hP σ p f hσ hf hW4 hW64 inst hN c hc =>
  cutCoreM_proof h_mid h_root h_ct P hP σ p f hσ hf hW4 hW64 {} true inst hN c hc

/-- **flagCoreC**: the same, coherent. -/
theorem flagCoreC_proof (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    flagCoreC_Stmt := fun P hP σ p f hσ hf hW4 hW64 inst hN c hc q hq =>
  cutCoreC_proof h_mid h_root h_ct P hP σ p f hσ hf hW4 hW64 {} true inst hN c hc q hq

end Shor.AF.SF17h
