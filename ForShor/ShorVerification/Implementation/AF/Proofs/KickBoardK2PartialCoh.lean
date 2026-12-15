import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Partial
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2J5

/-!
# The coherent J5 kick board at 2048 for every scope map (lane K2)

`j5_coherent_partial` is the coherent twin of `j5_semiclassical_partial`. The scope map is arbitrary (no J5 scope is
AF-B3), and the layout is the run's own, off-board scopes included. The exponent inverse QFT adds its window: `2`
plain, `2 + car` kicked. Write `qKc` for "a work, data, scratch or exponent QFT is kicked", and set
`qTc = qKc ? 2 + car : 2`. Then:

`xW + 8795 + |cat| + (qKc ? max 3 (2 + car) : 3) ≤ peak ≤ xW + 8795 + |cat| + max 3 (max qTc sT)`.

The two sides are equal unless a step site is kicked, no QFT is, and `car > 3`.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4d sf_C2_N4e sf8_plainQFT)

/-- A work, data, scratch or exponent QFT is kicked. -/
def k2qKc (σ : KScopes) : Bool := k2qK σ || (σ .qftExponent).isSome

def k2qTc (σ : KScopes) (car : ℕ) : ℕ := if k2qKc σ then 2 + car else 2

theorem k2_qT_le_qTc (σ : KScopes) (car : ℕ) : k2qT σ car ≤ k2qTc σ car := by
  unfold k2qT k2qTc
  by_cases h : k2qK σ = true
  · have h' : k2qKc σ = true := by simp [k2qKc, h]
    simp only [h, h', ↓reduceIte, le_refl]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

/-- The AF layout's registers at 2048: data (grown) 2049, work 2347, scratch 4398, exponent 4095 or 4096 wide. -/
theorem k2_regsAF (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst Reference.m2048
    2 ≤ (RL.data.grow 1).width ∧
    ((RL.data.grow 1).active ≠ RL.work.active ∧ RL.scratch.active ≠ RL.work.active ∧
      RL.scratch.active ≠ (RL.data.grow 1).active) ∧
    RL.x.active ≠ RL.work.active ∧ RL.x.active ≠ (RL.data.grow 1).active ∧ RL.x.active ≠ RL.scratch.active := by
  intro RL
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := ReferenceAF.layoutOK (ofPolicyShaved P) inst Reference.m2048
  have hmod : ModMulCircuitWorkspaceOK RL.data RL.work := hlayOK.modMul
  have hx : regSize RL.x.active = Reference.referenceXWidth inst := by
    have := ReferenceAF.x_width (ofPolicyShaved P) inst Reference.m2048
    simp only [ExtReg.width] at this
    exact this
  have hd : regSize RL.data.active = 2048 := by
    have := ReferenceAF.data_width (ofPolicyShaved P) inst Reference.m2048
    simp only [ExtReg.width] at this
    rw [hdW] at this; exact this
  have hw : regSize RL.work.active = 2347 := by
    have := ReferenceAF.work_width (ofPolicyShaved P) inst Reference.m2048
    simp only [ExtReg.width] at this
    rw [hwW] at this; exact this
  have hs : regSize RL.scratch.active = 4398 := by
    have := ReferenceAF.scratch_width (ofPolicyShaved P) inst Reference.m2048
    simp only [ExtReg.width] at this
    rw [hsW] at this; exact this
  have hcap1 : RL.data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hdg : regSize (RL.data.grow 1).active = 2049 := by
    have := ExtReg.width_grow RL.data 1 hcap1
    show (RL.data.grow 1).width = 2049
    rw [this]; show regSize RL.data.active + 1 = 2049
    omega
  refine ⟨by show 2 ≤ regSize (RL.data.grow 1).active; omega, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg regSize h; omega)

/-- **The coherent J5 kick board at 2048, any scope map** (no J5 scope AF-B3; every policy at the one-qubit
negation, `4 ≤ W ≤ 64`, every 2048-bit instance, every AF layout and workspace of the upstream gate). -/
theorem j5_coherent_partial (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (σ : KScopes) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hσ3 : ∀ s, k2J5Scope s → σ s ≠ some .b3)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    let k := j5CoherentRun P σ p inst Reference.m2048
    let Q := (j5CoherentK P σ p h hws).peakQubitsFor P.negation
      (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪ regQubitSet k.lay.cat)
    Reference.referenceXWidth inst + 8795 + regSize k.lay.cat +
        (if k2qKc σ then max 3 (2 + k.lay.car.width) else 3) ≤ Q ∧
      Q ≤ Reference.referenceXWidth inst + 8795 + regSize k.lay.cat +
        max 3 (max (k2qTc σ k.lay.car.width) (k2sT σ k.lay.car.width)) := by
  intro k Q
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hxL, hxres, hxw, hxW, hcard⟩ :=
    setupCoh_proof P hAdm σ p hW4 hW64 inst hN
  obtain ⟨hdw2, hregs, hxw', hxd', hxs'⟩ := k2_regsAF P inst hN
  set RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  set car := k.lay.car.width with hcarDef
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
  have hfit : ∀ s f, σ s = some f → k2J5Scope s → f ≠ .b3 ∧ k2LooseFits f p k.lay := fun s f hf hs' =>
    ⟨fun e => hσ3 s hs' (e ▸ hf), k2_looseFits_runLayout σ p _ _ s f hf (fun e => hσ3 s hs' (e ▸ hf)) hW4⟩
  have hctx : ∀ c ∈ RL.x.active.qubits, J5CtxP P σ p RL c L0 := fun c hc =>
    ⟨hAdm, hfit, hmul c hc, rfl, ht, hcatL, hcarJ, hd, hdw2, hw, hs, hregs⟩
  have h3 : step3Peak P.negation RL.scratch.width = 3 := by rw [hNeg]; rfl
  set Em := max 3 (max (k2qT σ car) (k2sT σ car)) with hEm
  -- the gate, part by part
  have hws' : (ofPolicyShaved P).GateWorkspaceOK ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;;
        (IQFT RL.x)))) := hws
  have hne1 : ∀ r n, (H_reg RL.x.active) ≠ Gate.zeroExtend r n := AFP12.sf_Hreg_ne_zE _
  have hne2 : ∀ r n, (initY1 RL.data.active) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold initY1 at h; split at h <;> cases h
  have hne3 : ∀ r n, (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul
      h.step4Workspace) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold modExpApproxValid at h
    generalize RL.x.active.qubits = l at h
    cases l <;> simp [modExpApproxStepsValid] at h
  have hm1 := sf_macro_none _ ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;;
        (IQFT RL.x))) hne1
  have hm2 := sf_macro_none _
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;;
        (IQFT RL.x)) hne2
  have hm3 := sf_macro_none _ (IQFT RL.x) hne3
  have eG : j5CoherentK P σ p h hws =
      (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (H_reg RL.x.active) hws'.1 ;;
        (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (initY1 RL.data.active) hws'.2.1 ;;
          (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
            (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul
              h.step4Workspace) hws'.2.2.1 ;;
            lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2))) := by
    show lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;;
        (IQFT RL.x)))) hws' = _
    rw [sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws' hm1, sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws'.2 hm2,
      sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws'.2.2 hm3]
  have hxq : ∀ q ∈ RL.x.active.qubits, q ∈ L0 := fun q hq => hxL ((QubitCount.mem_regQubitSet).2 hq)
  have hxlen : 2 ≤ RL.x.active.qubits.length := hxw.1
  obtain ⟨c0, rest, hx0⟩ : ∃ c0 rest, RL.x.active.qubits = c0 :: rest := by
    cases hl : RL.x.active.qubits with
    | nil => rw [hl] at hxlen; simp at hxlen
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hc0 : c0 ∈ RL.x.active.qubits := by rw [hx0]; exact List.mem_cons_self
  have hyq : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := fun q hq =>
    (hmul c0 hc0).data_active_live ((QubitCount.mem_regQubitSet).2 hq)
  have fH := k2_Hreg_kW P .bands k (j5Classifier RL) P.negation RL.x.active L0 hxq hws'.1
  have fI := k2_initY1_kW P .bands k (j5Classifier RL) P.negation RL.data.active L0 hyq hws'.2.1
  have fM : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1) L0 L0 (L0.card + Em) :=
    k2_modExp_kW P σ p RL P.negation inst.a inst.N h.modMul h.step4Workspace L0 (L0.card + Em) (by omega)
      RL.x.active.qubits (fun c hc a' h' => by
        have := k2_round_partial (hctx c hc) a' inst.N h.modMul h.step4Workspace h'
        rw [h3] at this
        exact this) RL.x.active.qubits 0 (fun _ h => h) hws'.2.2.1
  -- the exponent inverse transform
  have hQws : (ofPolicyShaved P).QFTReserveOK RL.x := hws'.2.2.2
  have hsx : (j5Classifier RL).qft RL.x = some .qftExponent := by
    simp [j5Classifier, hxw', hxd', hxs']
  have eQ : lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2 =
      LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hQws) := by
    simp only [IQFT, lowerGateK, hsx]
  have hxe : k2J5Scope .qftExponent := ⟨by decide, by decide, by decide⟩
  -- the exponent transform's walk: `2` plain, `2 + car` kicked (and then reached)
  have fQ : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)
        L0 L0 (L0.card + k2qTc σ car) ∧
      ((σ .qftExponent).isSome = true → L0.card + (2 + car) ≤ peak (scratchFor P.negation)
        (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) true L0) := by
    rw [eQ]
    cases hf : σ .qftExponent with
    | none =>
      have e : lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hQws = (ofPolicyShaved P).lowerQFT RL.x hQws := by
        simp only [lowerQFTK, k, j5CoherentRun, j5Run, hf]
      rw [e]
      have hp := sf_C2_N4d (sf8_plainQFT P hAdm RL.x hQws L0 hxL hxres)
      refine ⟨⟨hp.2.1, hp.2.2.trans ?_⟩, fun h' => by simp at h'⟩
      unfold k2qTc; split <;> omega
    | some f =>
      obtain ⟨hb3, hlf⟩ := hfit .qftExponent f hf hxe
      obtain ⟨hQw, hQa, hQp⟩ := qft_proofL P hAdm k .qftExponent f hf rfl hb3 hlf RL.x hQws L0 hxL hxres hcatL hcarQ
        hxw.2
      have hx2 : 2 ≤ RL.x.width := hxw.1
      rw [ite_eq_left hx2] at hQp
      obtain ⟨hQa', hQp'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) hQw hQa
      have hK : k2qKc σ = true := by simp [k2qKc, hf]
      refine ⟨⟨by simpa [QubitCount.after] using hQa', ?_⟩, fun _ => ?_⟩
      · unfold k2qTc; rw [hK]
        simpa [QubitCount.peak, hQp'] using hQp.le
      · simpa [QubitCount.peak, hQp'] using hQp.ge
  have hall := kW_seq fH (kW_seq fI (kW_seq fM fQ.1))
  -- the first multiplication
  have hws0 : (ofPolicyShaved P).GateWorkspaceOK
      (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0
        (c0 :: rest)) := by
    have := hws'.2.2.1
    unfold modExpApproxValid at this
    rw [hx0] at this
    exact this
  have e0 : lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1 =
      lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
        (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0
          (c0 :: rest)) hws0 := by
    unfold modExpApproxValid
    congr 1
    rw [hx0]
  have hne : ∀ r n, CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag
      h.modMul h.step4Workspace ≠ Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
  have hm := sf_macro_none _
    (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1) rest) hne
  have e1 : lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
      (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0
        (c0 :: rest)) hws0 =
      (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
        (CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag h.modMul
          h.step4Workspace) hws0.1 ;;
       lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
        (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1)
          rest) hws0.2) :=
    sf16r2_lowerGateK_seq _ _ _ _ _ _ _ hws0 hm
  have hlbM : ∀ B, (∀ h0, L0.card + B ≤ peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) k 1
      (j5Classifier RL) (CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag
        h.modMul h.step4Workspace) h0) true L0) →
      L0.card + B ≤ peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
        (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
        hws'.2.2.1) true L0 := by
    intro B hB
    rw [e0, e1]
    exact le_trans (hB hws0.1) (sf_C2_N4e _ _ _ _).1
  have hlb3 := hlbM 3 (fun h0 => by
    have := k2_round_lb3 (hctx c0 hc0) _ _ _ _ h0
    rw [h3] at this
    exact this)
  have hcard' : L0.card = Reference.referenceXWidth inst + 8795 + regSize k.lay.cat := hcard
  have hqq := k2_qT_le_qTc σ car
  show Reference.referenceXWidth inst + 8795 + regSize k.lay.cat +
        (if k2qKc σ then max 3 (2 + car) else 3) ≤ LowGate.peakQubitsFor P.negation (j5CoherentK P σ p h hws) L0 ∧
      LowGate.peakQubitsFor P.negation (j5CoherentK P σ p h hws) L0 ≤ Reference.referenceXWidth inst + 8795 +
        regSize k.lay.cat + max 3 (max (k2qTc σ car) (k2sT σ car))
  unfold LowGate.peakQubitsFor
  rw [eG]
  have l3 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1)
    (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0)
  have l2 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (initY1 RL.data.active) hws'.2.1) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1 ;;
    lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0).2
  have l1 := (sf_C2_N4e P.negation (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (H_reg RL.x.active) hws'.1) (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (initY1 RL.data.active) hws'.2.1 ;; (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL)
    (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1 ;;
    lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)) L0).2
  rw [fH.1] at l1
  rw [fI.1] at l2
  rw [fM.1] at l3
  refine ⟨?_, ?_⟩
  · rw [← hcard']
    split
    · rename_i hK
      simp only [k2qKc, Bool.or_eq_true] at hK
      rcases hK with hK | hK
      · have hlbQ := hlbM (2 + car) (fun h0 => k2_round_lbQ (hctx c0 hc0) hK _ _ _ _ h0)
        have : L0.card + max 3 (2 + car) = max (L0.card + 3) (L0.card + (2 + car)) := by omega
        rw [this]
        exact max_le (le_trans hlb3 (le_trans l3.1 (le_trans l2 l1)))
          (le_trans hlbQ (le_trans l3.1 (le_trans l2 l1)))
      · have hq := fQ.2 hK
        have : L0.card + max 3 (2 + car) = max (L0.card + 3) (L0.card + (2 + car)) := by omega
        rw [this]
        exact max_le (le_trans hlb3 (le_trans l3.1 (le_trans l2 l1)))
          (le_trans hq (le_trans l3.2 (le_trans l2 l1)))
    · exact le_trans hlb3 (le_trans l3.1 (le_trans l2 l1))
  · refine hall.2.trans ?_
    rw [hcard']
    simp only [max_le_iff]
    omega

end Shor.AF.SF17p
