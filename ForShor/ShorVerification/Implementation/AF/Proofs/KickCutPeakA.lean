import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybSkel

/-!
# #17h: the cut and flag kick peaks at 2048 (policy board), by hand (lane K; package P-AF17hA)

`meas_peak_gen` / `coh_peak_gen`: the hybrid's two peak assemblies (lane K2's `LaneK.hybrid_measured_peak` /
`hybrid_coherent_peak`, P-AF17pHA) for any round core meeting the round node. The four #17h peaks are their instances at
the cut core (`afCutCoreAtLK … a flag`) and the flag core (`afFlagCoreAtLK`), from the core-walk nodes
`SF17h.cutCoreM/C_Stmt`, `flagCoreM/C_Stmt` and `SF17p.qft_Stmt`. On the policy board `cutRunL` is the hybrid's run
and `measuredBaseAtL` / `coherentLiveAtL` are the hybrid's base and live set, by definition.
-/

set_option autoImplicit false

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17p
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

/-- The hybrid run's catalyst and carries have the leaf form's widths. -/
theorem h17_hybRun_lay (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW : 4 ≤ p.W) (mode : KMode) :
    regSize (hybridRun P σ p inst m mode).lay.cat = catW f p.W ∧
      (hybridRun P σ p inst m mode).lay.car.width = carW f p.W := by
  obtain ⟨-, -, h1, h2⟩ := j5Run_lay σ p
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) f hσ hf hW mode
  exact ⟨h1, h2⟩

/-- Every qubit of the printed measured base lies below the reference layout's top. -/
theorem h17_measuredBaseK_lt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ measuredBaseK P inst m,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hq
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  set ctx := refContextL (ofPolicyShaved P) inst m 1
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) with hctx
  have hq' : q ∈ hybridBase ctx := hq
  apply SF16.sf_layoutTop_gt RL q
  rcases mem_hybridBase.1 hq' with h | h | h | h | h | h
  · left
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    show q ∈ RL.x.active.qubits ++ RL.x.reserve.qubits
    rw [h]
    exact List.mem_append_left _ (hx ▸ List.mem_cons_self ..)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inl (List.mem_append_right _ (h ▸ dataTop_mem ctx)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_right _ (h ▸ step4Helper_mem ctx))))


/-- Every qubit of the printed coherent live set lies below the reference layout's top. -/
theorem h17_coherentLive_lt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ IR.HRSHybrid.ShaveCert.coherentLiveAt P inst m,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hq
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  set ctx := refContextL (ofPolicyShaved P) inst m 1 (RL.x.active.qubits.headD 0) with hctx
  apply SF16.sf_layoutTop_gt RL q
  unfold IR.HRSHybrid.ShaveCert.coherentLiveAt at hq
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, QubitCount.mem_regQubitSet] at hq
  rcases hq with ((h | h) | h) | h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (List.mem_append_right _ (h ▸ dataTop_mem ctx)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_right _ (h ▸ step4Helper_mem ctx))))

/-- A chain of steps, each a forward walk returning `L` within `B`. -/
theorem h17_lowSteps_kW {m : NegationMethod} (A : ℕ → ℕ → LowGate) (L : Finset ℕ) (B : ℕ) (hB : L.card ≤ B) :
    ∀ (l : List ℕ) (e : ℕ), (∀ e', ∀ c ∈ l, kW m (A e' c) L L B) → kW m (lowSteps A e l) L L B
  | [], _, _ => ⟨by simp [lowSteps, QubitCount.after], by simpa [lowSteps, QubitCount.peak] using hB⟩
  | c :: l, e, h => by
    have h1 := h e c List.mem_cons_self
    have h2 := h17_lowSteps_kW A L B hB l (e + 1) (fun e' c' hc' => h e' c' (List.mem_cons_of_mem _ hc'))
    have := kW_seq h1 h2
    rw [max_self] at this
    exact this

theorem h17_kW_of_walk {m : NegationMethod} {g : LowGate} {L : Finset ℕ} {e : ℕ}
    (h : Hybrid.WalkFact (scratchFor m) L g e) : kW m g L L (L.card + e) :=
  ⟨(h true).1, (h true).2.1.le⟩

/-- The measured assembly for any round core `core c ctrl` meeting the round node at the reference control. -/
theorem meas_peak_gen (P : ShorLoweringPolicy) (_hP : P.Admissible) (l : PhaseLeaf) (f : Form) (p : KParams)
    (hLF : LeafForm l f) (hW4 : 4 ≤ p.W) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (core : ℕ → ℕ → LowGate)
    (hcore : ∀ c : ℕ, Nat.Coprime c inst.N →
      let ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
      let L0 := measuredBaseK P inst Reference.m2048 ∪
        regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat
      kW P.negation (core c ctrl) L0 L0
          (L0.card + ((hybridRun P (leafScopes l) p inst Reference.m2048).lay.car.width + 1)) ∧
        L0.card + ((hybridRun P (leafScopes l) p inst Reference.m2048).lay.car.width + 1) ≤
          peak (scratchFor P.negation) (core c ctrl) true L0) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048
    let ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
    MLowGate.peakQubitsFor P.negation (measuredCircuit RL.data.active
        (fun j => core (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl) ctrl
        (Reference.referenceXWidth inst))
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat) =
      4399 + catW f p.W + carW f p.W + 1 := by
  intro RL ctrl
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨hcatW, hcarW⟩ := h17_hybRun_lay P (leafScopes l) p inst Reference.m2048 f hσ hf hW4 .gadget
  set k := hybridRun P (leafScopes l) p inst Reference.m2048 with hk
  set ctx := refContextL (ofPolicyShaved P) inst Reference.m2048 1 ctrl with hctx
  set L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hbase : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hcatTop : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q := fun q hq =>
    SF16.lk_hybrid_hB P (leafScopes l) p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr ((QubitCount.mem_regQubitSet).1 hq))))
  have hdisj : _root_.Disjoint (measuredBaseK P inst Reference.m2048) (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 : q < layoutTop RL := h17_measuredBaseK_lt P inst Reference.m2048 q hq
    have h2 : layoutTop RL ≤ q := hcatTop q hq2
    omega
  have hcard : L0.card = 4399 + catW f p.W := by
    rw [hL0, Finset.card_union_of_disjoint hdisj, QubitCount.card_regQubitSet, hcatW]
    have := Hybrid.AFP15.base_card P inst hN
    exact congrArg (· + catW f p.W) this
  have hctrlL : ctrl ∈ L0 := Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inl rfl))
  have hyL : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := fun q hq =>
    Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inr (Or.inr (Or.inl hq))))
  have hU : ∀ j < Reference.referenceXWidth inst,
      Readout.MFact P (.unitary (core
        (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl)) L0 L0
        (L0.card + (carW f p.W + 1)) := by
    intro j _
    obtain ⟨⟨ha, hp⟩, hlb⟩ := hcore _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
    rw [hcarW] at hp hlb
    exact ⟨ha, le_antisymm hp hlb⟩
  have hM := Hybrid.measuredCircuit_fact (P := P) RL.data.active _ hyL hctrlL _ hU
  have hx0 : Reference.referenceXWidth inst ≠ 0 := by
    have := PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst Reference.m2048
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width] at this
    exact Nat.pos_iff_ne_zero.1 this
  have hpk := hM.2
  have e : (if Reference.referenceXWidth inst = 0 then 0 else carW f p.W + 1) = carW f p.W + 1 := by simp [hx0]
  rw [e, hcard] at hpk
  show MLowGate.peakQubitsFor P.negation (measuredCircuit RL.data.active
      (fun j => core (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl) ctrl
      (Reference.referenceXWidth inst)) L0 = _
  rw [hpk]
  omega

/-- The coherent assembly for any step core `core c q` meeting the step node for every exponent qubit. -/
theorem coh_peak_gen (h_qft : SF17p.qft_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (l : PhaseLeaf) (f : Form)
    (p : KParams) (hLF : LeafForm l f) (hW4 : 4 ≤ p.W) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x)
    (core : ℕ → ℕ → LowGate)
    (hcore : ∀ c : ℕ, Nat.Coprime c inst.N →
      ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x.active.qubits,
      let L0 := IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 ∪
        regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat
      kW P.negation (core c q) L0 L0
        (L0.card + ((hybridRun P (leafScopes l) p inst Reference.m2048).lay.car.width + 1))) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048
    LowGate.peakQubitsFor P.negation (coherentCircuit RL.x.active RL.data.active
        (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q)
        (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) (hybridRun P (leafScopes l) p inst Reference.m2048)
          .qftExponent RL.x hq)))
      (IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 ∪
        regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  intro RL
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨hcatW, hcarW⟩ := h17_hybRun_lay P (leafScopes l) p inst Reference.m2048 f hσ hf hW4 .gadget
  set k := hybridRun P (leafScopes l) p inst Reference.m2048 with hk
  set Lc := IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 with hLc
  set L0 := Lc ∪ regQubitSet k.lay.cat with hL0
  have hfits : LayoutFits f p k.lay := (j5Run_lay (leafScopes l) p RL f hσ hf hW4 .gadget).1
  obtain ⟨cw, cr, hcat, hcar⟩ : ∃ cw cr, k.lay.cat = Reg.interval (layoutTop RL) cw ∧
      k.lay.car = Reg.interval (layoutTop RL + cw) cr := ⟨_, _, rfl, rfl⟩
  have hcatq : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q ∧ q < layoutTop RL + cw := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, Shor.SF17pJ.sf17pj_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet k.lay.car, layoutTop RL + cw ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, Shor.SF17pJ.sf17pj_interval_mem] at hq
    exact hq.1
  have hLc_lt : ∀ q ∈ Lc, q < layoutTop RL := h17_coherentLive_lt P inst Reference.m2048
  have hxres_lt : ∀ q ∈ regQubitSet RL.x.reserve, q < layoutTop RL := fun q hq =>
    SF16.sf_layoutTop_gt RL q (Or.inl (List.mem_append_right _ ((QubitCount.mem_regQubitSet).1 hq)))
  have hdisj : _root_.Disjoint Lc (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 := hLc_lt q hq
    have h2 := (hcatq q hq2).1
    omega
  have hcard : L0.card = Reference.referenceXWidth inst + 4398 + catW f p.W := by
    rw [hL0, Finset.card_union_of_disjoint hdisj, QubitCount.card_regQubitSet, hcatW, hLc,
      Hybrid.AFP14.sf_card P inst hN]
  -- the exponent register
  have hxw : RL.x.width = Reference.referenceXWidth inst := by
    show regSize RL.x.active = _
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width]
    rfl
  obtain ⟨-, -, -, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hx2 : 2 ≤ RL.x.width := by rw [hxw]; omega
  have hxB : RL.x.width < bigMstar := by rw [hxw]; unfold bigMstar; omega
  have hxL : regQubitSet RL.x.active ⊆ L0 := by
    intro q hq
    apply Finset.mem_union_left
    rw [hLc]; unfold IR.HRSHybrid.ShaveCert.coherentLiveAt
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hq))
  have hres : _root_.Disjoint L0 (regQubitSet RL.x.reserve) := by
    have hd := Hybrid.ScratchFreeConfig.coherentLive_reserve (Hybrid.AFP14.sf_hx P inst Reference.m2048)
    rw [← Hybrid.AFP14.sf_live_eq P inst] at hd
    refine Finset.disjoint_union_left.2 ⟨hd, ?_⟩
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 := hxres_lt q hq2
    have h2 := (hcatq q hq).1
    omega
  have hcarL : _root_.Disjoint (L0 ∪ regQubitSet RL.x.reserve) (regQubitSet k.lay.car) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 := hcarq q hq2
    rcases Finset.mem_union.1 hq with h | h
    · rcases Finset.mem_union.1 h with h | h
      · have := hLc_lt q h; omega
      · have := (hcatq q h).2; omega
    · have := hxres_lt q h; omega
  have hQ := h_qft P hP k .qftExponent f (hσ .qftExponent) rfl hf hfits RL.x hq L0 hxL hres Finset.subset_union_right
    hcarL hxB
  simp only [hx2, ↓reduceIte, hcarW] at hQ
  obtain ⟨hQw, hQa, hQp⟩ := hQ
  obtain ⟨hQa', hQp'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) hQw hQa
  have fQ : kW P.negation (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)) L0 L0
      (L0.card + (2 + carW f p.W)) :=
    ⟨by simpa [QubitCount.after] using hQa', by simpa [QubitCount.peak, hQp'] using hQp.le⟩
  have hQpk : QubitCount.peak (scratchFor P.negation)
      (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)) true L0 =
      L0.card + (2 + carW f p.W) := by
    simpa [QubitCount.peak, hQp'] using hQp
  -- the walk
  have hxq : ∀ q ∈ RL.x.active.qubits, q ∈ L0 := fun q hq => hxL ((QubitCount.mem_regQubitSet).2 hq)
  have hyq : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := by
    intro q hq
    apply Finset.mem_union_left
    rw [hLc]; unfold IR.HRSHybrid.ShaveCert.coherentLiveAt
    simp only [Finset.mem_union, QubitCount.mem_regQubitSet]
    exact Or.inl (Or.inl (Or.inr hq))
  have fH := h17_kW_of_walk (Hybrid.retainedHadamards_fact P.negation hxq)
  have fI : kW P.negation (initY1Low RL.data.active) L0 L0 (L0.card + 0) := by
    unfold initY1Low
    split
    · exact h17_kW_of_walk Hybrid.WalkFact.id
    · rename_i q rest hy
      exact h17_kW_of_walk (Hybrid.WalkFact.X P.negation (hyq q (by rw [hy]; exact List.mem_cons_self)))
  have fM := h17_lowSteps_kW (m := P.negation)
    (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q) L0
    (L0.card + (carW f p.W + 1)) (by omega) RL.x.active.qubits 0 (fun e c hc => by
      have := hcore (inst.a ^ (2 ^ e) % inst.N)
        (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime (2 ^ e)) c hc
      rw [hcarW] at this
      exact this)
  have hall := kW_seq fH (kW_seq fI (kW_seq fM fQ))
  have e : coherentCircuit RL.x.active RL.data.active (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q)
        (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)) =
      LowGate.seq (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
        (LowGate.seq (lowSteps (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)))) := rfl
  unfold LowGate.peakQubitsFor
  rw [e]
  apply le_antisymm
  · refine hall.2.trans ?_
    rw [hcard]; omega
  · have l3 := (sf_C2_N4e P.negation (lowSteps (fun e q => core
          (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)) L0).2
    have l2 := (sf_C2_N4e P.negation (initY1Low RL.data.active) (LowGate.seq (lowSteps (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq))) L0).2
    have l1 := (sf_C2_N4e P.negation (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
          (LowGate.seq (lowSteps (fun e q => core
          (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) k .qftExponent RL.x hq)))) L0).2
    have hA1 : QubitCount.after (hRegLow RL.x.active) true L0 = L0 := fH.1
    have hA2 : QubitCount.after (initY1Low RL.data.active) true L0 = L0 := fI.1
    rw [hA1] at l1
    rw [hA2] at l2
    rw [fM.1, hQpk] at l3
    rw [hcard] at l3
    omega


/-- **thm:pcm.** -/
theorem cut_measured_peak (h : SF17h.cutCoreM_Stmt) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag := by
  intro hP l f p hLF hW4 hW64 inst hN
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact meas_peak_gen P hP l f p hLF hW4 inst hN
    (fun c ctrl => afCutCoreAtLK P .bands (ofPolicyShaved P) (leafScopes l) p a flag inst Reference.m2048 c ctrl)
    (fun c hc => h P hP (leafScopes l) p f hσ hf hW4 hW64 a flag inst hN c hc)

/-- **thm:pcc.** -/
theorem cut_coherent_peak (h : SF17h.cutCoreC_Stmt) (h_qft : SF17p.qft_Stmt) (P : ShorLoweringPolicy)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag := by
  intro hP l f p hLF hW4 hW64 inst hN _hodd hq
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact coh_peak_gen h_qft P hP l f p hLF hW4 inst hN hq
    (fun c q => afCutCoreAtLK P .bands (ofPolicyShaved P) (leafScopes l) p a flag inst Reference.m2048 c q)
    (fun c hc q hq' => h P hP (leafScopes l) p f hσ hf hW4 hW64 a flag inst hN c hc q hq')

/-- **thm:pfm.** -/
theorem flag_measured_peak (h : SF17h.flagCoreM_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) := by
  intro hP l f p hLF hW4 hW64 inst hN
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact meas_peak_gen P hP l f p hLF hW4 inst hN
    (fun c ctrl => afFlagCoreAtLK P .bands (ofPolicyShaved P) (leafScopes l) p inst Reference.m2048 c ctrl)
    (fun c hc => h P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN c hc)

/-- **thm:pfc.** -/
theorem flag_coherent_peak (h : SF17h.flagCoreC_Stmt) (h_qft : SF17p.qft_Stmt) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P) := by
  intro hP l f p hLF hW4 hW64 inst hN _hodd hq
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact coh_peak_gen h_qft P hP l f p hLF hW4 inst hN hq
    (fun c q => afFlagCoreAtLK P .bands (ofPolicyShaved P) (leafScopes l) p inst Reference.m2048 c q)
    (fun c hc q hq' => h P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN c hc q hq')

end Shor.AF.SF17h
