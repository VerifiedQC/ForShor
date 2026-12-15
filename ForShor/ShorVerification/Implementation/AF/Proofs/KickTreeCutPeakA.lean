import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutPeakA
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTree

/-!
# #17h tree peak assembly

K20a's measured assembly takes an arbitrary round circuit, and the reference
layout is definitionally the tree layout. Coherent readout instead requires
the actual tree exponent IQFT; its attained peak comes from Q20b.
-/

set_option autoImplicit false

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17p
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

variable (t : ShorLoweringTree)

/-- **cutCoreM.** One measured round of the cut hybrid in kick form (tree board, 2048-bit, every scope in the form
`f`, reference control), from the measured base plus the run's catalyst: returns it, peaks `carries + 1` above it, and
reaches that (as `SF17p.hybCoreM_Stmt`). -/
abbrev cutCoreM_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (a : _root_.Shor.HybridApproxCT) (flag : Bool),
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let Lw := ofTreeShaved P t
      let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst Reference.m2048
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afCutCoreAtLK P t Lw σ p a flag inst Reference.m2048 c ctrl) L0 L0
          (L0.card + (k.lay.car.width + 1)) ∧
        L0.card + (k.lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afCutCoreAtLK P t Lw σ p a flag inst Reference.m2048 c ctrl) true L0

/-- **cutCoreC.** One coherent step of the cut hybrid (every exponent qubit as control) from the coherent live set plus
the catalyst: returns it, peaks at most `carries + 1` above it. -/
abbrev cutCoreC_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (a : _root_.Shor.HybridApproxCT) (flag : Bool),
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x.active.qubits,
      let Lw := ofTreeShaved P t
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afCutCoreAtLK P t Lw σ p a flag inst Reference.m2048 c q) L0 L0
        (L0.card + (k.lay.car.width + 1))

/-- **flagCoreM.** `cutCoreM_StmtTq` for the flag hybrid's core. -/
abbrev flagCoreM_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let Lw := ofTreeShaved P t
      let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst Reference.m2048
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afFlagCoreAtLK P t Lw σ p inst Reference.m2048 c ctrl) L0 L0
          (L0.card + (k.lay.car.width + 1)) ∧
        L0.card + (k.lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afFlagCoreAtLK P t Lw σ p inst Reference.m2048 c ctrl) true L0

/-- **flagCoreC.** `cutCoreC_StmtTq` for the flag hybrid's core. -/
abbrev flagCoreC_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x.active.qubits,
      let Lw := ofTreeShaved P t
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afFlagCoreAtLK P t Lw σ p inst Reference.m2048 c q) L0 L0
        (L0.card + (k.lay.car.width + 1))

/-- The coherent assembly for any step core `core c q` meeting the step node for every exponent qubit. -/
theorem coh_peak_genTq (P : ShorLoweringPolicy) (hP : P.Admissible) (l : PhaseLeaf) (f : Form)
    (p : KParams) (hLF : LeafForm l f) (hW4 : 4 ≤ p.W) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x)
    (core : ℕ → ℕ → LowGate)
    (hcore : ∀ c : ℕ, Nat.Coprime c inst.N →
      ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x.active.qubits,
      let L0 := IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
        regQubitSet (treeHybridRun P t (leafScopes l) p inst Reference.m2048).lay.cat
      kW P.negation (core c q) L0 L0
        (L0.card + ((treeHybridRun P t (leafScopes l) p inst Reference.m2048).lay.car.width + 1))) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048
    LowGate.peakQubitsFor P.negation (coherentCircuit RL.x.active RL.data.active
        (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q)
        (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) (treeHybridRun P t (leafScopes l) p inst Reference.m2048)
          .qftExponent RL.x hq)))
      (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
        regQubitSet (treeHybridRun P t (leafScopes l) p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  intro RL
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨hcatW, hcarW⟩ := k2_hybRun_layTq t P (leafScopes l) p inst Reference.m2048 f hσ hf hW4 .gadget
  set k := treeHybridRun P t (leafScopes l) p inst Reference.m2048 with hk
  set Lc := IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 with hLc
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
  have hLc_lt : ∀ q ∈ Lc, q < layoutTop RL := k2_coherentLive_ltTq t P inst Reference.m2048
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
      Hybrid.AFP14T.sf_card P t inst hN]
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
    rw [hLc]; unfold IR.HRSHybrid.ShaveCert.coherentLiveAtTree
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hq))
  have hres : _root_.Disjoint L0 (regQubitSet RL.x.reserve) := by
    have hd := Hybrid.ScratchFreeConfig.coherentLive_reserve (Hybrid.AFP14T.sf_hx P t inst Reference.m2048)
    rw [← Hybrid.AFP14T.sf_live_eq P t inst] at hd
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
  have hQ := qft_proofTq t P hP k .qftExponent f (hσ .qftExponent) rfl hf hfits RL.x hq L0 hxL hres Finset.subset_union_right
    hcarL hxB
  simp only [hx2, ↓reduceIte, hcarW] at hQ
  obtain ⟨hQw, hQa, hQp⟩ := hQ
  obtain ⟨hQa', hQp'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) hQw hQa
  have fQ : kW P.negation (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)) L0 L0
      (L0.card + (2 + carW f p.W)) :=
    ⟨by simpa [QubitCount.after] using hQa', by simpa [QubitCount.peak, hQp'] using hQp.le⟩
  have hQpk : QubitCount.peak (scratchFor P.negation)
      (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)) true L0 =
      L0.card + (2 + carW f p.W) := by
    simpa [QubitCount.peak, hQp'] using hQp
  -- the walk
  have hxq : ∀ q ∈ RL.x.active.qubits, q ∈ L0 := fun q hq => hxL ((QubitCount.mem_regQubitSet).2 hq)
  have hyq : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := by
    intro q hq
    apply Finset.mem_union_left
    rw [hLc]; unfold IR.HRSHybrid.ShaveCert.coherentLiveAtTree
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
        (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)) =
      LowGate.seq (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
        (LowGate.seq (lowSteps (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)))) := rfl
  unfold LowGate.peakQubitsFor
  rw [e]
  apply le_antisymm
  · refine hall.2.trans ?_
    rw [hcard]; omega
  · have l3 := (sf_C2_N4e P.negation (lowSteps (fun e q => core
          (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)) L0).2
    have l2 := (sf_C2_N4e P.negation (initY1Low RL.data.active) (LowGate.seq (lowSteps (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq))) L0).2
    have l1 := (sf_C2_N4e P.negation (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
          (LowGate.seq (lowSteps (fun e q => core
          (inst.a ^ (2 ^ e) % inst.N) q) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)))) L0).2
    have hA1 : QubitCount.after (hRegLow RL.x.active) true L0 = L0 := fH.1
    have hA2 : QubitCount.after (initY1Low RL.data.active) true L0 = L0 := fI.1
    rw [hA1] at l1
    rw [hA2] at l2
    rw [fM.1, hQpk] at l3
    rw [hcard] at l3
    omega


theorem cut_measured_peakTq (h : SF17h.cutCoreM_StmtTq t) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) :
    KickCert.CutHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) a flag := by
  intro hP l f p hLF hW4 hW64 inst hN
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact meas_peak_gen P hP l f p hLF hW4 inst hN
    (fun c ctrl => afCutCoreAtLK P t (ofTreeShaved P t) (leafScopes l) p a flag inst Reference.m2048 c ctrl)
    (fun c hc => h P hP (leafScopes l) p f hσ hf hW4 hW64 a flag inst hN c hc)

theorem cut_coherent_peakTq (h : SF17h.cutCoreC_StmtTq t) (P : ShorLoweringPolicy)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t) a flag := by
  intro hP l f p hLF hW4 hW64 inst hN _hodd hq
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact coh_peak_genTq t P hP l f p hLF hW4 inst hN hq
    (fun c q => afCutCoreAtLK P t (ofTreeShaved P t) (leafScopes l) p a flag inst Reference.m2048 c q)
    (fun c hc q hq' => h P hP (leafScopes l) p f hσ hf hW4 hW64 a flag inst hN c hc q hq')

theorem flag_measured_peakTq (h : SF17h.flagCoreM_StmtTq t) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) := by
  intro hP l f p hLF hW4 hW64 inst hN
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact meas_peak_gen P hP l f p hLF hW4 inst hN
    (fun c ctrl => afFlagCoreAtLK P t (ofTreeShaved P t) (leafScopes l) p inst Reference.m2048 c ctrl)
    (fun c hc => h P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN c hc)

theorem flag_coherent_peakTq (h : SF17h.flagCoreC_StmtTq t) (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t) := by
  intro hP l f p hLF hW4 hW64 inst hN _hodd hq
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  exact coh_peak_genTq t P hP l f p hLF hW4 inst hN hq
    (fun c q => afFlagCoreAtLK P t (ofTreeShaved P t) (leafScopes l) p inst Reference.m2048 c q)
    (fun c hc q hq' => h P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN c hc q hq')

end Shor.AF.SF17h
