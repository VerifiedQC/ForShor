import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N2

/-!
# The J5 kick board peaks: the coherent assembly (P-AF17pC, by hand; lane K2)

`LaneK.j5_coherent_peak (h_round : SF17p.round_Stmt) (h_qft : SF17p.qft_Stmt) (h_setupCoh : SF17p.setupCoh_Stmt) P :
KickCert.J5CoherentKickPeak2048Stmt P`, the package's claim, verbatim.

The coherent J5 gate is `H_reg x ;; initY1 y ;; modExp ;; IQFT x`; `lowerGateK` lowers each `seq` part by part (no
macro at the top). The Hadamards and `initY1` walk at `+0` on live qubits, each multiplication is `round_Stmt` (its
`J5Ctx` from `setupCoh_Stmt`, every exponent qubit as control), the exponent inverse QFT is `qft_Stmt` reversed
(`backward_of_forward`). The peak is reached at the first multiplication (`round_Stmt`'s lower bound).
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16

theorem k2_kW_id (m : NegationMethod) (L : Finset ℕ) (B : ℕ) (hB : L.card ≤ B) : kW m LowGate.id L L B :=
  ⟨by simp [QubitCount.after], by simpa [QubitCount.peak] using hB⟩

/-- The kick lowering of `H_reg W` on live qubits: `+0`. -/
theorem k2_Hreg_kW (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (m : NegationMethod) (W : Reg) (L : Finset ℕ) (hW : ∀ q ∈ W.qubits, q ∈ L)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (H_reg W)) :
    kW m (lowerGateK P t (ofPolicyShaved P) k 1 cls (H_reg W) hws) L L L.card := by
  have key : ∀ (l : List ℕ) (acc : Gate)
      (hws : (ofPolicyShaved P).GateWorkspaceOK (l.foldl (fun acc q => Gate.H q ;; acc) acc)),
      (∀ q ∈ l, q ∈ L) → (∀ hws', kW m (lowerGateK P t (ofPolicyShaved P) k 1 cls acc hws') L L L.card) →
      kW m (lowerGateK P t (ofPolicyShaved P) k 1 cls (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws) L L
        L.card := by
    intro l
    induction l with
    | nil => intro acc hws _ h; exact h hws
    | cons q l ih =>
      intro acc hws hl h
      refine ih (Gate.H q ;; acc) hws (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) (fun hws' => ?_)
      have hm := sf_macro_none (Gate.H q) acc (by intro r n h; cases h)
      rw [sf16r2_lowerGateK_seq P t k 1 cls _ _ hws' hm]
      have h1 : kW m (lowerGateK P t (ofPolicyShaved P) k 1 cls (Gate.H q) hws'.1) L L L.card := by
        have hH := (Hybrid.WalkFact.H m (hl q List.mem_cons_self)) true
        exact ⟨hH.1, hH.2.1.le⟩
      have := kW_seq h1 (h hws'.2)
      rwa [max_self] at this
  exact key (regQubits W) Gate.id hws hW (fun _ => k2_kW_id m L L.card le_rfl)

/-- The kick lowering of `initY1 W` on live qubits: `+0`. -/
theorem k2_initY1_kW (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (m : NegationMethod) (W : Reg) (L : Finset ℕ) (hW : ∀ q ∈ W.qubits, q ∈ L)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (initY1 W)) :
    kW m (lowerGateK P t (ofPolicyShaved P) k 1 cls (initY1 W) hws) L L L.card := by
  generalize hG : initY1 W = G at hws ⊢
  have hGs : G = Gate.id ∨ ∃ q, G = Gate.X q ∧ q ∈ W.qubits := by
    rw [← hG]; unfold initY1
    cases hqq : W.qubits with
    | nil => exact Or.inl rfl
    | cons q l => exact Or.inr ⟨q, rfl, List.mem_cons_self⟩
  rcases hGs with rfl | ⟨q, rfl, hqW⟩
  · exact k2_kW_id m L L.card le_rfl
  · have hX := (Hybrid.WalkFact.X m (hW q hqW)) true
    exact ⟨hX.1, hX.2.1.le⟩

/-- The kick lowering of the multiplication chain, each multiplication a `kW` walk returning `L` within `B`. -/
theorem k2_modExp_kW (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (m : NegationMethod) (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (L : Finset ℕ) (B : ℕ)
    (hB : L.card ≤ B) (X : List ℕ)
    (hcore : ∀ c ∈ X, ∀ (a' : ℕ)
      (h : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore a' N c RL.data RL.work RL.scratch RL.flag hw hs4)),
      kW m (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore a' N c RL.data RL.work RL.scratch RL.flag hw hs4) h) L L B) :
    ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ X) →
    ∀ hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l),
      kW m (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws) L L B := by
  intro l
  induction l with
  | nil => intro e _ hws; exact k2_kW_id m L B hB
  | cons q l ih =>
    intro e hq hws
    have hne : ∀ r n, CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ≠
        Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
    have hm := sf_macro_none _ (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hne
    show kW m (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
        modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws) L L B
    rw [sf16r2_lowerGateK_seq P .bands (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws hm]
    have h1 := hcore q (hq q List.mem_cons_self) _ hws.1
    have h2 := ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2
    have := kW_seq h1 h2
    rwa [max_self] at this

/-- The J5 classifier sends the exponent register to some scope. -/
theorem k2_cls_qft_x (RL : Reference.ReferenceShorLayout) : ∃ s, (j5Classifier RL).qft RL.x = some s := by
  unfold j5Classifier
  simp only
  split_ifs <;> exact ⟨_, rfl⟩

end Shor.AF.SF17p

namespace Shor
namespace AF
namespace LaneK

open KickForm KickLower KickCert KickBoards QubitCount PhaseProductLowerer SF17p SF16
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

/-- `thm:j5co`. -/
theorem j5_coherent_peak (h_round : SF17p.round_Stmt) (h_qft : SF17p.qft_Stmt) (h_setupCoh : SF17p.setupCoh_Stmt)
    (P : ShorLoweringPolicy) :
    KickCert.J5CoherentKickPeak2048Stmt P := by
  intro hAdm hNeg l f p hLF hW4 hW64 inst hN h hws
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  set RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  obtain ⟨hfit, -, hcatW, hcarW⟩ := j5Run_lay (leafScopes l) p RL f hσ hf hW4 .gadget
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hxL, hxres, hxw, hxW, hcard⟩ :=
    h_setupCoh P hAdm (leafScopes l) p hW4 hW64 inst hN
  set k := j5Run (leafScopes l) p RL with hk
  set L0 := ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hcatL : regQubitSet k.lay.cat ⊆ L0 := Finset.subset_union_right
  have hcarJ : _root_.Disjoint (L0 ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
      regQubitSet RL.scratch.reserve) (regQubitSet k.lay.car) := by
    refine Finset.disjoint_of_subset_left ?_ hcar
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · rcases Finset.mem_union.1 hq with hq | hq
      · rcases Finset.mem_union.1 hq with hq | hq
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    · exact Finset.mem_union_right _ hq
  have hcarQ : _root_.Disjoint (L0 ∪ regQubitSet RL.x.reserve) (regQubitSet k.lay.car) := by
    refine Finset.disjoint_of_subset_left ?_ hcar
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hctx : ∀ c ∈ RL.x.active.qubits, J5Ctx P (leafScopes l) p RL f c L0 := fun c hc =>
    J5Ctx.mk' hAdm hσ hf hW4 (hmul c hc) ht hcatL hcarJ hd hw hs
  set E := max 3 (2 + carW f p.W) with hE
  have hlay := ReferenceAF.layoutOK (ofPolicyShaved P) inst Reference.m2048
  have hround : ∀ c ∈ RL.x.active.qubits, ∀ (a' : ℕ)
      (h' : (ofPolicyShaved P).GateWorkspaceOK
        (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)),
      kW P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
          (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) h') L0 L0 (L0.card + E) ∧
        L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
          (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) h') true L0 := by
    intro c hc a' h'
    have := h_round P (leafScopes l) p RL f c L0 (hctx c hc) a' inst.N h.modMul h.step4Workspace h'
    have h3 : step3Peak P.negation RL.scratch.width = 3 := by rw [hNeg]; rfl
    rw [h3, hcarW] at this
    exact this
  -- the gate, part by part
  have hws' : (ofPolicyShaved P).GateWorkspaceOK ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;; (IQFT RL.x)))) :=
    hws
  have hne1 : ∀ r n, (H_reg RL.x.active) ≠ Gate.zeroExtend r n := AFP12.sf_Hreg_ne_zE _
  have hne2 : ∀ r n, (initY1 RL.data.active) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold initY1 at h; split at h <;> cases h
  have hne3 : ∀ r n, (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ≠
      Gate.zeroExtend r n := by
    intro r n h; unfold modExpApproxValid at h
    generalize RL.x.active.qubits = l at h
    cases l <;> simp [modExpApproxStepsValid] at h
  have hm1 := sf_macro_none _ ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;; (IQFT RL.x))) hne1
  have hm2 := sf_macro_none _
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;; (IQFT RL.x)) hne2
  have hm3 := sf_macro_none _ (IQFT RL.x) hne3
  have eG : j5CoherentK P (leafScopes l) p h hws =
      (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (H_reg RL.x.active) hws'.1 ;;
        (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (initY1 RL.data.active) hws'.2.1 ;;
          (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
            (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
            lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2))) := by
    show lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;; (IQFT RL.x)))) hws' = _
    rw [sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws' hm1, sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws'.2 hm2,
      sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws'.2.2 hm3]
  -- the four walks
  have hxq : ∀ q ∈ RL.x.active.qubits, q ∈ L0 := fun q hq => hxL ((QubitCount.mem_regQubitSet).2 hq)
  have hxlen : 2 ≤ RL.x.active.qubits.length := hxw.1
  have hyq : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := by
    intro q hq
    obtain ⟨c, hc⟩ : ∃ c, c ∈ RL.x.active.qubits := by
      cases hl : RL.x.active.qubits with
      | nil => rw [hl] at hxlen; simp at hxlen
      | cons c _ => exact ⟨c, List.mem_cons_self⟩
    exact (hmul c hc).data_active_live ((QubitCount.mem_regQubitSet).2 hq)
  have fH := k2_Hreg_kW P .bands k (j5Classifier RL) P.negation RL.x.active L0 hxq hws'.1
  have fI := k2_initY1_kW P .bands k (j5Classifier RL) P.negation RL.data.active L0 hyq hws'.2.1
  have fM : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1) L0 L0
      (L0.card + E) :=
    k2_modExp_kW P (leafScopes l) p RL P.negation inst.a inst.N h.modMul h.step4Workspace L0 (L0.card + E) (by omega)
      RL.x.active.qubits (fun c hc a' h' => (hround c hc a' h').1) RL.x.active.qubits 0 (fun _ h => h) hws'.2.2.1
  obtain ⟨s, hsx⟩ := k2_cls_qft_x RL
  have hQws : (ofPolicyShaved P).QFTReserveOK RL.x := hws'.2.2.2
  have eQ : lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2 =
      LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k s RL.x hQws) := by
    simp only [IQFT, lowerGateK, hsx]
  have hQ := h_qft P hAdm k s f (hσ s) rfl hf hfit RL.x hQws L0 hxL hxres hcatL hcarQ hxw.2
  have hx2 : 2 ≤ RL.x.width := hxw.1
  simp only [hx2, ↓reduceIte, hcarW] at hQ
  obtain ⟨hQw, hQa, hQp⟩ := hQ
  obtain ⟨hQa', hQp'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) hQw hQa
  have fQ : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)
      L0 L0 (L0.card + (2 + carW f p.W)) := by
    rw [eQ]
    exact ⟨by simpa [QubitCount.after] using hQa', by simpa [QubitCount.peak, hQp'] using hQp.le⟩
  have hall := kW_seq fH (kW_seq fI (kW_seq fM fQ))
  -- the lower bound: the first multiplication
  obtain ⟨c0, rest, hx0⟩ : ∃ c0 rest, RL.x.active.qubits = c0 :: rest := by
    cases hl : RL.x.active.qubits with
    | nil => rw [hl] at hxlen; simp at hxlen
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hlbM : L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) k 1
      (j5Classifier RL) (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1) true L0 := by
    have hws0 : (ofPolicyShaved P).GateWorkspaceOK
        (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0 (c0 :: rest)) := by
      have := hws'.2.2.1
      unfold modExpApproxValid at this
      rw [hx0] at this
      exact this
    have e0 : lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
        (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 =
        lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
          (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0 (c0 :: rest)) hws0 := by
      unfold modExpApproxValid
      congr 1
      rw [hx0]
    rw [e0]
    have hne : ∀ r n, CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag
        h.modMul h.step4Workspace ≠ Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
    have hm := sf_macro_none _
      (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1) rest) hne
    show L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace ;;
        modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1) rest) hws0) true L0
    rw [sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws0 hm]
    exact le_trans (hround c0 (by rw [hx0]; exact List.mem_cons_self) _ hws0.1).2 (sf_C2_N4e _ _ _ _).1
  have hcard' : L0.card = Reference.referenceXWidth inst + 8795 + catW f p.W := by rw [hcard, hcatW]
  show LowGate.peakQubitsFor P.negation (j5CoherentK P (leafScopes l) p h hws) L0 = _
  unfold LowGate.peakQubitsFor
  rw [eG]
  apply le_antisymm
  · refine hall.2.trans ?_
    rw [hcard']; omega
  · have l3 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1)
      (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0).1
    have l2 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (initY1 RL.data.active) hws'.2.1) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
      lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0).2
    have l1 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (H_reg RL.x.active) hws'.1) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (initY1 RL.data.active) hws'.2.1 ;; (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
      lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)) L0).2
    rw [fH.1] at l1
    rw [fI.1] at l2
    rw [hcard'] at hlbM
    omega

end LaneK
end AF
end Shor
