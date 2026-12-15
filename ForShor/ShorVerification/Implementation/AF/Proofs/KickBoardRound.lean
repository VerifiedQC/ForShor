import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand

/-!
# The J5 kick board peaks: one multiplication from the walk nodes (lane K, P-AF17p)

`round_of : site_Stmt → qft_Stmt → qftPre_Stmt → step3_Stmt → diff_Stmt → round_Stmt`, by hand: the five steps
(`sf_C2_N7c`), Steps 1, 2, 5 from the kicked sites and QFTs (`≤ 2 + carries`), Step 3 (ends with the scratch's first
reserve qubit live, `step3Peak`), Step 4 (`mul ;; diff ;; CNOT ;; †diff ;; †mul`, its first QFT from the Step-3 set),
composed with `kW_seq`; the peak reaches Step 1's kicked work QFT and Step 3.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4c sf_C2_N4d sf_C2_N4e sf_C2_N7c sf_LW_mono sf_LWEq.toLW
  sf8_seq3 sf8_adj sf8_IQFT sf8_Hreg_LW sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq
  sf8_macro_qft sf8_plainQFT sf8_strip_LW)

section Round

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout} {f : Form}
  {c : ℕ} {L : Finset ℕ}

theorem J5Ctx.carL (C : J5Ctx P σ p RL f c L) : _root_.Disjoint L (regQubitSet (j5Run σ p RL).lay.car) :=
  Finset.disjoint_of_subset_left
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) C.car_apart

theorem J5Ctx.carD (C : J5Ctx P σ p RL f c L) :
    _root_.Disjoint (L ∪ regQubitSet (RL.data.grow 1).reserve) (regQubitSet (j5Run σ p RL).lay.car) :=
  Finset.disjoint_of_subset_left (Finset.subset_union_left.trans Finset.subset_union_left) C.car_apart

theorem J5Ctx.carW (C : J5Ctx P σ p RL f c L) :
    _root_.Disjoint (L ∪ regQubitSet RL.work.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
  refine Finset.disjoint_of_subset_left ?_ C.car_apart
  intro q hq
  simp only [Finset.mem_union] at hq ⊢
  tauto

theorem J5Ctx.carS (C : J5Ctx P σ p RL f c L) :
    _root_.Disjoint (L ∪ regQubitSet RL.scratch.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
  refine Finset.disjoint_of_subset_left ?_ C.car_apart
  intro q hq
  simp only [Finset.mem_union] at hq ⊢
  tauto

theorem J5Ctx.dataActW (C : J5Ctx P σ p RL f c L) : RL.data.active.width < bigMstar := by
  have h := C.dataW
  have : RL.data.active.width ≤ (RL.data.grow 1).active.width := by
    simp [Reg.width, ExtReg.grow, Reg.append]
  exact lt_of_le_of_lt this h

/-- A QFT on the J5 run: kicked (`qft_Stmt`) or plain (`+2`), at most `2 + carries`. -/
theorem rd_qft (hq : qft_Stmt) (C : J5Ctx P σ p RL f c L) (r : ExtReg)
    (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (j5Run σ p RL).lay.car))
    (hw : r.width < bigMstar) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) h) L
      (2 + (j5Run σ p RL).lay.car.width) := by
  cases hc : (j5Classifier RL).qft r with
  | none =>
    simp only [lowerGateK, hc]
    exact sf_LW_mono (sf8_plainQFT P C.adm r h L hr hres) (by omega)
  | some s =>
    simp only [lowerGateK, hc]
    obtain ⟨w, a, pk⟩ := hq P C.adm (j5Run σ p RL) s f (C.form s) rfl C.nb3 C.fits r h L hr hres C.cat_sub hcar hw
    refine ⟨w, a, ?_⟩
    rw [pk]; split <;> omega

/-- A macro site on the J5 run: kicked (`site_Stmt`) or the plain strip (`+0`), at most `carries`. -/
theorem rd_site (hs : site_Stmt) (C : J5Ctx P σ p RL f c L) (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate)
    (hG : macroArgs? G = some (ctrl, φ, x, z)) (h : (ofPolicyShaved P).GateWorkspaceOK G)
    (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L) (hc : ∀ c', ctrl = some c' → c' ∈ L)
    (hB : x.width < bigMstar ∧ z.width < bigMstar) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) G h) L
      (j5Run σ p RL).lay.car.width := by
  cases G with
  | seq U V =>
    cases hcs : (j5Classifier RL).site ctrl x z with
    | none =>
      simp only [lowerGateK, hG, hcs]
      exact sf_LW_mono (sf8_strip_LW P P.negation ctrl φ x z L hx hz hc) (Nat.zero_le _)
    | some s =>
      simp only [lowerGateK, hG, hcs]
      exact hs P C.adm .bands (ofPolicyShaved P) (j5Run σ p RL) s f (C.form s) rfl C.nb3 C.fits C.hosted ctrl φ x z L
        hx hz (fun c' h' => ⟨hc c' h', C.t_mem⟩) C.cat_sub C.carL (fun _ => hB)
  | _ => simp [macroArgs?] at hG

theorem rd_prim (g : LowGate) (hg : g.primOnly = true) (hL : g.usedQubits ⊆ L) (m : NegationMethod) (e : ℕ) :
    sf_LW m g L e :=
  sf_LW_mono (sf_C2_N4c m g hg L hL).toLW (Nat.zero_le _)

theorem rd_seq (A B : Gate) (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.seq A B))
    (hn : macroArgs? (Gate.seq A B) = none) :
    lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.seq A B) h =
      LowGate.seq (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) A h.1)
        (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) B h.2) := by
  simp only [lowerGateK, hn]

/-- Steps 1, 2 and 5. -/
theorem rd_steps125 (hs : site_Stmt) (hq : qft_Stmt) (C : J5Ctx P σ p RL f c L)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L (2 + (j5Run σ p RL).lay.car.width) ∧
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2) L (2 + (j5Run σ p RL).lay.car.width) ∧
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L (2 + (j5Run σ p RL).lay.car.width) := by
  have hM := C.mul
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hM.ctrl_mem
  have hwW : RL.work.active.width < bigMstar := C.workW.2
  have hdW : (RL.data.grow 1).active.width < bigMstar := C.dataW
  refine ⟨?_, ?_, ?_⟩
  · rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.H_reg RL.work.active)
        (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
          hmod.step1Workspace)
        (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
      hM.work_live h1.1
    have f2 := rd_site hs C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h1.2.1
      hM.data_active_live hM.work_live hcL ⟨C.dataActW, hwW⟩
    have f3 := rd_qft hq C hmod.step1Workspace.zExt h1.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := rd_qft hq C hmod.step2Workspace.zExt h2.1 hM.data_live hM.data_res C.carD hdW
    have f2 := rd_site hs C none _ RL.work.active (RL.data.grow 1).active _ (sf8_macro_u _ _ _ _) h2.2.1
      hM.work_live hM.data_live (fun c' hc' => by cases hc') ⟨hwW, hdW⟩
    have f3 := rd_qft hq C hmod.step2Workspace.zExt h2.2.2 hM.data_live hM.data_res C.carD hdW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5 = _ from
      sf8_adj P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5]
    apply sf_C2_N4d
    rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        _ _ _ h5 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
      hM.work_live h5.1
    have f2 := rd_site hs C (some c) _ (RL.data.grow 1).active RL.work.active _ (sf8_macro_c _ _ _ _ _) h5.2.1
      hM.data_live hM.work_live hcL ⟨hdW, hwW⟩
    have f3 := rd_qft hq C hmod.step5Workspace.zExt h5.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- Step 1 reaches `2 + carries` (its inverse work QFT is kicked: every scope is). -/
theorem rd_step1_lb (hs : site_Stmt) (hq : qft_Stmt) (C : J5Ctx P σ p RL f c L)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + (2 + (j5Run σ p RL).lay.car.width) ≤ peak (scratchFor P.negation)
      (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hM := C.mul
  rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
    hM.work_live h1.1
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hqc : (j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [j5Classifier, e1]
  have hQ : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hmod.step1Workspace.zExt) h1.2.2 =
      lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) .qftWork hmod.step1Workspace.zExt h1.2.2 := by
    simp only [lowerGateK, hqc]
  obtain ⟨w6, a6, p6⟩ := hq P C.adm (j5Run σ p RL) .qftWork f (C.form _) rfl C.nb3 C.fits
    hmod.step1Workspace.zExt h1.2.2 L hM.work_live hM.work_res C.cat_sub C.carW C.workW.2
  have hw2 : 2 ≤ hmod.step1Workspace.zExt.width := C.workW.1
  rw [ite_eq_left hw2] at p6
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) w6 a6
  have f2a := (rd_site hs C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h1.2.1
    hM.data_active_live hM.work_live (fun c' hc' => by cases hc'; exact hM.ctrl_mem) ⟨C.dataActW, C.workW.2⟩).2.1
  rw [sf8_IQFT, hQ]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2a]
  simp only [QubitCount.peak, Bool.not_true, hbk, p6]
  exact le_refl _

/-- The comparator's sign qubit is a scratch qubit. -/
theorem rd_sign_mem {N : ℕ} {D W S : ExtReg} {flag : ℕ} (_hs4 : CmpLtNWWorkspace N D W S flag) (hlt) :
    cmpLtNWSignQubit S hlt ∈ regQubitSet S.active := by
  rw [mem_regQubitSet]; exact List.get_mem _ _

/-- Step 4 from the Step-3 live set (the scratch's first reserve qubit live): ends at `L`. -/
theorem rd_step4 (hs : site_Stmt) (hq : qft_Stmt) (hqp : qftPre_Stmt) (hd : diff_Stmt) (C : J5Ctx P σ p RL f c L)
    (N : ℕ) (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)) :
    kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) h)
      (L ∪ allocBits RL.scratch 1) L
      (L.card + max (2 + (j5Run σ p RL).lay.car.width) (1 + negationScratch P.negation RL.scratch.width)) := by
  have hM := C.mul
  have hz := mulWs_zExt hs4
  have hzA : regQubitSet hs4.mulWorkspace.zExt.active ⊆ L := by rw [hz]; exact hM.scratch_live
  have hzR : _root_.Disjoint L (regQubitSet hs4.mulWorkspace.zExt.reserve) := by rw [hz]; exact hM.scratch_res
  have hzC : _root_.Disjoint (L ∪ regQubitSet hs4.mulWorkspace.zExt.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
    rw [hz]; exact C.carS
  have hzW : hs4.mulWorkspace.zExt.width < bigMstar := by rw [hz]; exact C.scrW.2
  have hz2 : 2 ≤ hs4.mulWorkspace.zExt.width := by rw [hz]; exact C.scrW.1
  have hb : allocBits RL.scratch 1 = allocBits hs4.mulWorkspace.zExt 1 := by rw [hz]
  set φ : Angle := (2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ) with hφ
  set Gm := Gate.seq (Gate.QFT hs4.mulWorkspace.zExt)
    (Gate.seq (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace)
      (Gate.adj (Gate.QFT hs4.mulWorkspace.zExt))) with hGm
  set Gd := cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow with hGd
  set sq := cmpLtNWSignQubit RL.scratch
    (hs4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)) with hsq
  have e4 : _root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4 =
      Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm)))) := rfl
  have h' : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) := e4 ▸ h
  have eG : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) h =
      lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) h' := rfl
  rw [eG]
  have n1 : macroArgs? (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag)
      (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) = none := rfl
  have n2 : macroArgs? (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm)))) = none := by
    simp [hGd, cmpLtNWDifference, macroArgs?]
  have n3 : macroArgs? (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))) = none := rfl
  have n4 : macroArgs? (Gate.seq (Gate.adj Gd) (Gate.adj Gm)) = none := rfl
  rw [rd_seq _ _ h' n1, rd_seq _ _ h'.2 n2, rd_seq _ _ h'.2.2 n3, rd_seq _ _ h'.2.2.2 n4]
  -- the multiplication `mul`, from `L` and from the Step-3 set
  have hMul : ∀ hm : (ofPolicyShaved P).GateWorkspaceOK Gm,
      lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) Gm hm =
        LowGate.seq (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
            (Gate.QFT hs4.mulWorkspace.zExt) hm.1)
          (LowGate.seq (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
              (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace) hm.2.1)
            (LowGate.adj (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
              (Gate.QFT hs4.mulWorkspace.zExt) hm.2.2))) := fun hm =>
    sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) _ _ _ hm (sf8_macro_qft _ _)
      (sf8_macro_useq _ _ _ _ _)
  have fS : ∀ hm, sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace) hm) L (j5Run σ p RL).lay.car.width :=
    fun hm => rd_site hs C none _ RL.work.active RL.scratch.active _ (sf8_macro_u _ _ _ _) hm hM.work_live
      hM.scratch_live (fun c' hc' => by cases hc') ⟨C.workW.2, C.scrW.2⟩
  have fQ : ∀ hm, sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hs4.mulWorkspace.zExt) hm) L (2 + (j5Run σ p RL).lay.car.width) :=
    fun hm => rd_qft hq C _ hm hzA hzR hzC hzW
  have fMulL : ∀ hm, sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      Gm hm) L (2 + (j5Run σ p RL).lay.car.width) := by
    intro hm
    rw [hMul hm]
    exact sf_LW_mono (sf_C2_N4a (fQ _) (sf_C2_N4a (fS _) (sf_C2_N4d (fQ _)))) (by omega)
  -- the first QFT from the Step-3 set
  have fQpre : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hs4.mulWorkspace.zExt) h'.1.1) (L ∪ allocBits RL.scratch 1) L
      (L.card + (2 + (j5Run σ p RL).lay.car.width)) := by
    rw [hb]
    cases hc : (j5Classifier RL).qft hs4.mulWorkspace.zExt with
    | none =>
      have : (j5Classifier RL).qft hs4.mulWorkspace.zExt ≠ none := by
        have e : hs4.mulWorkspace.zExt.active = RL.scratch.active := by rw [hz]
        simp only [j5Classifier, e]
        split_ifs <;> simp
      exact absurd hc this
    | some s =>
      simp only [lowerGateK, hc]
      exact hqp P C.adm (j5Run σ p RL) s f (C.form s) rfl C.nb3 C.fits _ h'.1.1 L hz2 hzA hzR C.cat_sub hzC hzW
  have fMul : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) Gm h'.1)
      (L ∪ allocBits RL.scratch 1) L (L.card + (2 + (j5Run σ p RL).lay.car.width)) := by
    rw [hMul h'.1]
    have := kW_seq fQpre (kW_of_LW (sf_C2_N4a (fS h'.1.2.1) (sf_C2_N4d (fQ h'.1.2.2))))
    exact kW_mono this (by simp only [max_le_iff]; omega)
  -- the difference block, its inverse, the CNOT, the inverse multiplication
  have hdif := hd P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) (RL.data.grow 1) RL.work RL.scratch
    hs4.data_can_grow L hM.data_live hM.scratch_live hM.data_res
  have fD : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) Gd h'.2.1) L L
      (L.card + (1 + negationScratch P.negation RL.scratch.width)) :=
    ⟨(hdif true h'.2.1).1, (hdif true h'.2.1).2.le⟩
  have fDa : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.adj Gd) h'.2.2.2.1) L L (L.card + (1 + negationScratch P.negation RL.scratch.width)) := by
    rw [sf8_adj]
    exact ⟨by simpa [QubitCount.after] using (hdif false h'.2.2.2.1).1,
      by simpa [QubitCount.peak] using (hdif false h'.2.2.2.1).2.le⟩
  have fX : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.CNOT sq RL.flag) h'.2.2.1) L L L.card := by
    have e : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CNOT sq RL.flag) h'.2.2.1 = LowGate.CNOT sq RL.flag := rfl
    rw [e]
    have hu : (LowGate.CNOT sq RL.flag).usedQubits ⊆ L := by
      simp only [LowGate.usedQubits, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hM.scratch_live (rd_sign_mem hs4 _), hM.flag_mem⟩
    have := kW_of_LW (rd_prim (m := P.negation) (L := L) _ rfl hu 0)
    simpa using this
  have fMa : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.adj Gm) h'.2.2.2.2) L L (L.card + (2 + (j5Run σ p RL).lay.car.width)) := by
    rw [sf8_adj]
    exact kW_of_LW (sf_C2_N4d (fMulL _))
  have := kW_seq fMul (kW_seq fD (kW_seq fX (kW_seq fDa fMa)))
  exact kW_mono this (by simp only [max_le_iff]; omega)

end Round

/-- **round**, from the walk nodes. -/
theorem round_of (hs : site_Stmt) (hq : qft_Stmt) (hqp : qftPre_Stmt) (h3 : step3_Stmt) (hd : diff_Stmt) :
    round_Stmt := by
  intro P σ p RL f c L C a N hw hs4 h
  have e := sf_C2_N7c P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) a N c RL.data RL.work
    RL.scratch RL.flag hw hs4 h
  rw [e]
  obtain ⟨f1, f2, f5⟩ := rd_steps125 hs hq C hw a N (_root_.Shor.step5Constant a N) h.1 h.2.1 h.2.2.2.2
  obtain ⟨a3, p3⟩ := h3 P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) N RL.data RL.work RL.scratch RL.flag c L
    hs4 C.mul h.2.2.1
  have f4 := rd_step4 hs hq hqp hd C N hs4 h.2.2.2.1
  have hneg : 1 + negationScratch P.negation RL.scratch.width ≤ step3Peak P.negation RL.scratch.width := by
    unfold step3Peak; omega
  have f3 : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step3 N (RL.data.grow 1) RL.scratch RL.flag) h.2.2.1) L (L ∪ allocBits RL.scratch 1)
      (L.card + step3Peak P.negation RL.scratch.width) := ⟨a3, p3.le⟩
  refine ⟨?_, ?_⟩
  · have := kW_seq (kW_of_LW f1) (kW_seq (kW_of_LW f2) (kW_seq f3 (kW_seq f4 (kW_of_LW f5))))
    exact kW_mono this (by simp only [max_le_iff]; omega)
  · rcases le_total (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width) with hl | hl
    · rw [max_eq_right hl]
      exact le_trans (rd_step1_lb hs hq C hw a N h.1) (sf_C2_N4e P.negation _ _ L).1
    · rw [max_eq_left hl]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
      rw [f1.2.1]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
      rw [f2.2.1]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
      rw [p3]

end Shor.AF.SF17p
