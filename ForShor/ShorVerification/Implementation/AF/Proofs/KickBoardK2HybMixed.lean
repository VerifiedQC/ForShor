import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybPartial
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Loose

/-!
# The measured hybrid kick board with a mixed scope map, at 2048 (lane K2)

`KickBoardK2HybPartial` needs every kicked scope in one form, because lane K's `mid_proof`, `root_proof` and
`ct_proof` take the exact `LayoutFits`. On a mixed AF-B2u / AF-B2r run the layout is the AF-B2r one (`cat = W`,
`car = W − 2`), so an AF-B2u scope has `cat ≠ W − 3` and the exact fit fails. This module restates the three nodes,
`sf4_mid_walk` and `sf_usingOps_LWEq` with K2_20c's loose fit `k2LooseFits` (lower bounds on the widths, through
`opsSupp_of_OKoL`). Their proofs are lane K's, with only the fit swapped. A kicked gadget still peaks exactly
`carries` above its live set (`sf_opsLow_gadget_fwd` needs only the support), so the reach is unchanged.

* `hybrid_measured_mixed`: for any σ with no AF-B3 scope and some kicked scope,
  `4399 + |cat| + (step1 kicked ? car + 1 : 0) ≤ peak ≤ 4399 + |cat| + k2hE σ car`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_LW_mono sf_LWEq.toLW)
open PHM

/-- The gadget fold of `usingOps` on its support, with the loose fit. -/
theorem usingOps_LWL (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (f : Form)
    (hf : f ≠ .b3) (hfit : k2LooseFits f k.p k.lay) (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (L : Finset ℕ) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L ∧ tc ∈ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) (hB : B2uWidthsOK f x.width z.width) :
    sf_LW P.negation (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p tc) ctrl phi x z)) L
      k.lay.car.width := by
  apply opsLow_LW _ _ _ _ hcar
  refine opsSupp_of_OKoL f k.p k.lay L _ (sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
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

/-- **mid**, with the loose fit. -/
theorem mid_proofL :
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → k2LooseFits f k.p k.lay →
    ∀ (x z : Reg) (θ : Angle) (L : Finset ℕ), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      regQubitSet k.lay.cat ⊆ L → _root_.Disjoint L (regQubitSet k.lay.car) → B2uWidthsOK f x.width z.width →
        sf_LW P.negation (middleK P t Lw k s x z θ) L k.lay.car.width := by
  intro P hP t Lw k s f hσ hmode hf hfit x z θ L hx hz hcat hcar hB
  have e : middleK P t Lw k s x z θ =
      opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z) := by
    unfold middleK; rw [hσ]; simp only [real_gadget k f hf hmode]
  rw [e]
  exact usingOps_LWL P hP t k f hf hfit _ none θ x z L hx hz (fun c h => by cases h) hcat hcar hB

/-- **root**, with the loose fit. -/
theorem root_proofL :
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → k2LooseFits f k.p k.lay →
    k.lay.tFresh = true →
    ∀ (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (L : Finset ℕ), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      (∀ c, ctrl = some c → c ∈ L) → k.lay.t ∉ L → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ {k.lay.t}) (regQubitSet k.lay.car) → B2uWidthsOK f x.width z.width →
        sf_LW P.negation (rootK P t Lw k s ctrl phi x z) L (k.lay.car.width + if ctrl.isSome then 1 else 0) := by
  intro P hP t Lw k s f hσ hmode hf hfit hfresh ctrl phi x z L hx hz hc ht hcat hcar hB
  have hcarL : _root_.Disjoint L (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hcar
  cases ctrl with
  | none =>
    have e : rootK P t Lw k s none phi x z =
        opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      unfold rootK; rw [hσ]; simp only [real_gadget k f hf hmode, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [e]
    have := usingOps_LWL P hP t k f hf hfit k.lay.tIdle none phi x z L hx hz (fun c h => by cases h) hcat hcarL hB
    simpa using this
  | some c =>
    have e : rootK P t Lw k s (some c) phi x z = inWindow (Reg.interval k.lay.t 1)
        (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.t) (some c) phi x z)) := by
      unfold rootK; rw [hσ]
      simp only [real_gadget k f hf hmode, Option.isSome_some, ite_true, KRun.tWindow, hfresh, hmode,
        Bool.true_and]
      simp only [show (KMode.gadget == KMode.gadget) = true from rfl, ite_true]
    rw [e]
    have hT := regQubitSet_interval_one k.lay.t
    have hL' : L ⊆ L ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
    have hg := usingOps_LWL P hP t k f hf hfit k.lay.t (some c) phi x z (L ∪ regQubitSet (Reg.interval k.lay.t 1))
      (hx.trans hL') (hz.trans hL')
      (fun c' h => by cases h; exact ⟨hL' (hc c rfl), by rw [hT]; simp⟩) (hcat.trans hL')
      (by rw [hT]; exact hcar) hB
    have hd : _root_.Disjoint L (regQubitSet (Reg.interval k.lay.t 1)) := by
      rw [hT]; exact Finset.disjoint_singleton_right.mpr ht
    have h := sf_C2_N4b (Reg.interval k.lay.t 1) _ L _ hd hg
    have hr : regSize (Reg.interval k.lay.t 1) = 1 := regSize_interval _ _
    rw [hr] at h
    exact sf_LW_mono h (by simp; omega)

/-- **ct**, with the loose fit. -/
theorem ct_proofL :
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → k2LooseFits f k.p k.lay →
    ∀ (a : ℤ) (r : Reg) (L : Finset ℕ), regQubitSet r ⊆ L → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint L (regQubitSet k.lay.car) → r.width < bigMstar →
        sf_LW P.negation (scaledCT (middleK P t Lw k s) a r) L k.lay.car.width := by
  intro P hP t Lw k s f hσ hmode hf hfit a r0 L hr0 hcat hcar hw0
  have key : ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regQubitSet r ⊆ L → regSize r < bigMstar →
      sf_LW P.negation (scaledCT (middleK P t Lw k s) a r) L k.lay.car.width := by
    intro n
    induction n with
    | zero =>
      intro r hr _ _
      rw [scaledCT_of_zero _ _ (by omega)]
      exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
    | succ n ih =>
      intro r hr hL hB
      by_cases h0 : regSize r = 0
      · rw [scaledCT_of_zero _ _ h0]
        exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
      by_cases h1 : regSize r = 1
      · rw [scaledCT_of_one _ _ h1]
        refine sf_LW_mono (sf_C2_N4c _ _ rfl L ?_).toLW (Nat.zero_le _)
        simp only [LowGate.usedQubits, Finset.singleton_subset_iff]
        apply hL
        rw [QubitCount.mem_regQubitSet]
        exact List.get_mem _ _
      have h2 : 2 ≤ regSize r := by omega
      rw [scaledCT_of_two _ _ h2]
      have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) ((regQubitSet_rightReg r).trans hL)
        (by rw [regSize_rightReg]; omega)
      have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) ((regQubitSet_leftReg r).trans hL)
        (by rw [regSize_leftReg]; omega)
      have fM := mid_proofL P hP t Lw k s f hσ hmode hf hfit (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) L
        ((regQubitSet_leftReg r).trans hL) ((regQubitSet_rightReg r).trans hL) hcat hcar
        (fun _ => ⟨by show regSize (leftReg r) < bigMstar; rw [regSize_leftReg]; omega,
          by show regSize (rightReg r) < bigMstar; rw [regSize_rightReg]; omega⟩)
      have fX : sf_LW P.negation (LowGate.RadixReverse r (regSize r / 2)) L 0 :=
        (sf_C2_N4c _ _ rfl L (by simpa [LowGate.usedQubits, regQubitSet] using hL)).toLW
      have := sf_C2_N4a fR (sf_C2_N4a fM (sf_C2_N4a fL fX))
      exact sf_LW_mono this (by simp)
  exact key _ r0 le_rfl hr0 hw0


/-- Lane K's `sf4_mid_walk`, with the loose fit. -/
theorem sf4_mid_walkL (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (Lw : PhaseProductLowerer) (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget)
    (hf : f ≠ .b3) (hfit : k2LooseFits f k.p k.lay) (x z : Reg) (θ : Angle) (L : Finset ℕ)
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
    have hm := mid_proofL P hP t Lw k s f hσ hmode hf hfit x z θ L hx hz hcat hcar hB
    rw [e] at hm ⊢
    have hs : SF17.sf_OpsSupp k.p k.lay L (usingOps P t (f.config k.p k.lay.tIdle) none θ x z) := by
      refine opsSupp_of_OKoL f k.p k.lay L _ (SF17.sf_S (f.config k.p k.lay.tIdle) none x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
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


section SF56L
open Shor.AF.Quotient.PQ5 (sf_C2_N4b_eq)

/-- Lane K's `sf_usingOps_LWEq`, with the loose fit. -/
theorem sf_usingOps_LWEqL (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (f : Form)
    (hf : f ≠ .b3) (hfit : k2LooseFits f k.p k.lay) (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (L : Finset ℕ) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L ∧ tc ∈ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) (hB : B2uWidthsOK f x.width z.width)
    (hx2 : 2 ≤ x.width) (hz2 : 2 ≤ z.width) (hw : 0 < k.lay.car.width) :
    sf_LWEq P.negation (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p tc) ctrl phi x z)) L
      k.lay.car.width := by
  have hlw := usingOps_LWL P hP t k f hf hfit tc ctrl phi x z L hx hz hc hcat hcar hB
  have hs : SF17.sf_OpsSupp k.p k.lay L (usingOps P t (f.config k.p tc) ctrl phi x z) := by
    refine opsSupp_of_OKoL f k.p k.lay L _ (SF17.sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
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


end SF56L

/-- Lane K's `sf_N2` for a scope map with no AF-B3 scope (`s0` kicked): every kicked scope fits loosely. -/
theorem k2hm_N2 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64) (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N)
    (c : ℕ) (_hc : Nat.Coprime c inst.N) :
    let k := hybridRun P σ p inst Reference.m2048
    let L0 := sfL0 P σ p inst
    let ctx := sfCtx P inst c
    hybridBase ctx ⊆ L0 ∧ regQubitSet k.lay.cat ⊆ L0 ∧ k.lay.tFresh = true ∧ k.lay.t ∉ L0 ∧
      _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) ∧ ctx.ctrl ∈ L0 ∧ 0 < k.lay.car.width ∧
      k.mode = .gadget ∧ (∀ s g, σ s = some g → k2LooseFits g k.p k.lay) ∧
      (∀ r : Reg, regQubitSet r ⊆ hybridBase ctx → r.width < bigMstar) := by
  intro k L0 ctx
  have hσ' : ScopesOK σ p := ⟨hW4, hW⟩
  obtain ⟨hF, hT, hge, htop, -, -, -⟩ := SF16.sf_hyb_run_facts P σ p hσ' inst Reference.m2048 .gadget
  have hlt := sf_base_lt P inst c
  have hbaseEq : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hL0 : L0 = hybridBase ctx ∪ regQubitSet k.lay.cat := by
    show measuredBaseK P inst Reference.m2048 ∪ _ = _
    rw [hbaseEq]
  have hlay : k.lay = runLayout σ p (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) none := rfl
  have hfitL : ∀ s g, σ s = some g → k2LooseFits g k.p k.lay := fun s g h =>
    k2_looseFits_runLayout σ p (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
      (ofPolicyShaved P) inst Reference.m2048)) none s g h (h3 s g h) hW4
  obtain ⟨-, hdisj, hwid⟩ := hfitL s0 f0 hs0
  obtain ⟨cw, dw, hform⟩ : ∃ cw dw, k.lay = KLayout.above (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) cw dw none := ⟨_, _, rfl⟩
  have hcar : 0 < k.lay.car.width := by
    have hp : k.p = p := rfl
    rw [hp] at hwid
    cases f0 with
    | b3 => exact absurd rfl (h3 s0 _ hs0)
    | b2u =>
      have h' : p.W - 3 ≤ k.lay.cat.width ∧ p.W - 3 ≤ k.lay.car.width := hwid
      omega
    | b2r j =>
      have h' : p.W ≤ k.lay.cat.width ∧ p.W - 2 ≤ k.lay.car.width := hwid
      omega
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
  refine ⟨?_, ?_, hF, ?_, ?_, ?_, hcar, rfl, hfitL, ?_⟩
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

/-- The fourteen slot walks at `L0`, mixed scope map: kicked slots by the loose nodes, unkicked slots at `0`. -/
theorem k2hm_N4 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form)
    (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    ∃ t : CoreTerms,
      sf_WalksAt (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c))
        (sfCtx P inst c) P.negation (sfL0 P σ p inst) t ∧
      (t.load ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft1 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft2 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.subtract ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpWide ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpCarry ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site3 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpAccum ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site4Low ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLowM ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLow ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site4High ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.unload ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft5 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width) := by
  obtain ⟨hsub, hcat, htF, htL, hdisj, hctrl, hcar, hmode, hfitL, hwid⟩ :=
    k2hm_N2 P σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  obtain ⟨hd1, hwork⟩ := sf4_dims P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)
  obtain ⟨c1, c2, c3⟩ := k2hp_ctrl P inst c
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Hybrid.AFP9.layout_D (sfCtx P inst c)
  set k := hybridRun P σ p inst Reference.m2048 with hk
  set ctx := sfCtx P inst c with hctx
  set L0 := sfL0 P σ p inst with hL0d
  have hPW : PhaseProductLowerer.PlanWalk (ofPolicyShaved P) AF.zeroWalk := (AF.ofPolicyShavedOf_walk P _ _).1
  have hCW : PhaseProductLowerer.CPlanWalk (ofPolicyShaved P) AF.zeroWalk := (AF.ofPolicyShavedOf_walk P _ _).2
  have hN0 : (ofPolicyShaved P).need = AF.zeroNeed := rfl
  have hP0 : (ofPolicyShaved P).policy.Admissible := hP
  have hcarD : _root_.Disjoint L0 (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
  have ct : ∀ s a r, regQubitSet r ⊆ hybridBase ctx →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width else 0), WalkFact (scratchFor P.negation) L0
        (scaledCT (middleK P .bands (ofPolicyShaved P) k s) a r) e := by
    intro s a r hr
    cases hs : σ s with
    | none =>
      have e : middleK P .bands (ofPolicyShaved P) k s = Hybrid.AFProvider.afMiddle (ofPolicyShaved P) := by
        unfold middleK; rw [show k.σ s = none from hs]
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [e]
      exact Hybrid.AFP9.scaledCT_afMiddle_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 a _ r le_rfl (hr.trans hsub)
    | some g =>
      simp only [Option.isSome_some, ite_true]
      exact sf_N3b _ _ _ _ (ct_proofL P hP .bands (ofPolicyShaved P) k s g hs hmode (h3 s g hs) (hfitL s g hs) a r L0
        (hr.trans hsub) hcat hcarD (hwid r hr))
  have rt : ∀ s (ctl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      (∀ c', ctl = some c' → c' ∈ L0 ∧ c' ∉ x.qubits ∧ c' ∉ z.qubits) → Shor.Disjoint x z →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width + (if ctl.isSome then 1 else 0) else 0),
        WalkFact (scratchFor P.negation) L0 (rootK P .bands (ofPolicyShaved P) k s ctl phi x z) e := by
    intro s ctl phi x z hx hz hcl hxz
    cases hs : σ s with
    | none =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      have hw := Hybrid.AFP9.afSites_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)
      cases ctl with
      | none =>
        have e : rootK P .bands (ofPolicyShaved P) k s none phi x z =
            AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.1 phi
      | some c' =>
        obtain ⟨h1, h2, h3⟩ := hcl c' rfl
        have e : rootK P .bands (ofPolicyShaved P) k s (some c') phi x z =
            AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c' phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.2 c' phi h2 h3 h1
    | some g =>
      simp only [Option.isSome_some, ite_true]
      exact sf_N3b _ _ _ _ (root_proofL P hP .bands (ofPolicyShaved P) k s g hs hmode (h3 s g hs) (hfitL s g hs) htF
        ctl phi x z L0
        (hx.trans hsub) (hz.trans hsub) (fun c' h => (hcl c' h).1) htL hcat hdisj (fun _ => ⟨hwid x hx, hwid z hz⟩))
  have md : ∀ (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx → Shor.Disjoint x z →
      2 ≤ z.width → ∃ e ≤ (if (σ .hybridSite).isSome then k.lay.car.width else 0), ∀ θ : Angle,
        WalkFact (scratchFor P.negation) L0 (middleK P .bands (ofPolicyShaved P) k .hybridSite x z θ) e := by
    intro x z hx hz hxz hzw
    cases hs : σ .hybridSite with
    | none =>
      refine ⟨0, Nat.zero_le _, fun θ => ?_⟩
      have e : middleK P .bands (ofPolicyShaved P) k .hybridSite = Hybrid.AFProvider.afMiddle (ofPolicyShaved P) := by
        unfold middleK; rw [show k.σ .hybridSite = none from hs]
      rw [e]
      exact (Hybrid.AFP9.afSites_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)).1 θ
    | some g =>
      simp only [Option.isSome_some, ite_true]
      refine ⟨if x.width = 0 then 0 else k.lay.car.width, by split <;> omega, fun θ => ?_⟩
      exact sf4_mid_walkL P hP .bands (ofPolicyShaved P) k .hybridSite g hs hmode (h3 _ g hs) (hfitL _ g hs) x z θ L0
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

/-- Lane K's `sf_N5` with the load kicked, mixed scope map: the kicked load reaches `carries + 1`. -/
theorem k2hm_N5 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (f : Form) (hs1 : σ .step1 = some f) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (scratchFor P.negation)
      (sfL0 P σ p inst)
      (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c)).load
      ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) := by
  have hf : f ≠ .b3 := h3 _ _ hs1
  obtain ⟨hsub, hcatL, hfresh, htL, hdisj, hctrlL, hcar0, hmode, hfitL, hwid⟩ :=
    k2hm_N2 P σ p .step1 f hs1 h3 hW4 hW inst h2048 c hc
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
  have hg := sf_usingOps_LWEqL P hP .bands k f hf (hfitL _ _ hs1) k.lay.t (some (sfCtx P inst c).ctrl)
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
theorem k2hm_core (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope) (f0 : Form)
    (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    let ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
    let L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat
    kW P.negation (afCoreAtK P σ p inst Reference.m2048 c ctrl) L0 L0 (L0.card + k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width) ∧
      ((σ .step1).isSome → L0.card + ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) ≤
        peak (scratchFor P.negation) (afCoreAtK P σ p inst Reference.m2048 c ctrl) true L0) := by
  obtain ⟨hs, hcore, hbase⟩ := sf_N1 P σ p inst c hc
  obtain ⟨t, hW', hB⟩ := k2hm_N4 P hP σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  obtain ⟨hsub, -, -, -, -, -, -, -, -, -⟩ := k2hm_N2 P σ p s0 f0 hs0 h3 hW4 hW inst h2048 c hc
  have hwork : 0 < (sfCtx P inst c).work.width := sf_work_pos P inst Reference.m2048 c _
  have hw := sf_N3c _ _ P.negation t _ hsub hW' ⟨hs.1, hs.2.1, hs.2.2⟩ hwork
  obtain ⟨hup, hlo⟩ := sf_N3d t (coreLayout (sfCtx P inst c)).highWork _ hB
  intro ctrl L0
  have hL0 : L0 = sfL0 P σ p inst := rfl
  rw [hL0, hcore]
  have w := hw true
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · rw [w.2.1]; omega
  · intro h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h1
    have h5 := k2hm_N5 P hP σ p g hg h3 hW4 hW inst h2048 c hc
    have hload : t.load = (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 := by
      have a := (hW'.load true).2.1
      have b := (h5 true).2.1
      omega
    rw [w.2.1]; omega

/-- **The measured hybrid kick board at 2048, mixed scope map**: any σ with no AF-B3 scope and at least one kicked
scope (every admissible policy, `4 ≤ W ≤ 64`, every 2048-bit instance). The base is the printed base plus the run's
catalyst. Lower: the kicked load's window. Upper: `k2hE σ car`. -/
theorem hybrid_measured_mixed (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (s0 : KScope)
    (f0 : Form) (hs0 : σ s0 = some f0) (h3 : ∀ s g, σ s = some g → g ≠ .b3) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let k := hybridRun P σ p inst Reference.m2048
    let Q := MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P σ p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet k.lay.cat)
    4399 + regSize k.lay.cat + (if (σ .step1).isSome then k.lay.car.width + 1 else 0) ≤ Q ∧
      Q ≤ 4399 + regSize k.lay.cat + k2hE σ k.lay.car.width := by
  intro k Q
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 with hctrl
  set ctx := refContextL (ofPolicyShaved P) inst Reference.m2048 1 ctrl with hctx
  set L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hbase : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hcatTop : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q := fun q hq =>
    SF16.lk_hybrid_hB P σ p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr ((QubitCount.mem_regQubitSet).1 hq))))
  have hdisj : _root_.Disjoint (measuredBaseK P inst Reference.m2048) (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 : q < layoutTop RL := k2_measuredBaseK_lt P inst Reference.m2048 q hq
    have h2 : layoutTop RL ≤ q := hcatTop q hq2
    omega
  have hcard : L0.card = 4399 + regSize k.lay.cat := by
    rw [hL0, Finset.card_union_of_disjoint hdisj, QubitCount.card_regQubitSet]
    have := Hybrid.AFP15.base_card P inst hN
    exact congrArg (· + regSize k.lay.cat) this
  have hctrlL : ctrl ∈ L0 := Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inl rfl))
  have hyL : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := fun q hq =>
    Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inr (Or.inr (Or.inl hq))))
  set U : ℕ → LowGate := fun j => afCoreAtK P σ p inst Reference.m2048
    (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl .gadget with hU
  have hR : ∀ j, kW P.negation (U j) L0 L0 (L0.card + k2hE σ k.lay.car.width) ∧
      ((σ .step1).isSome → L0.card + (k.lay.car.width + 1) ≤ peak (scratchFor P.negation) (U j) true L0) :=
    fun j => k2hm_core P hP σ p s0 f0 hs0 h3 hW4 hW64 inst hN _
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
  set e : ℕ → ℕ := fun j => peak (scratchFor P.negation) (U j) true L0 - L0.card with he
  have hM : ∀ j < Reference.referenceXWidth inst, Readout.MFact P (.unitary (U j)) L0 L0 (L0.card + e j) := by
    intro j _
    refine ⟨(hR j).1.1, ?_⟩
    have := sf_N3a (scratchFor P.negation) (U j) true L0
    show peak (scratchFor P.negation) (U j) true L0 = L0.card + (peak (scratchFor P.negation) (U j) true L0 - L0.card)
    omega
  have hF := Readout.MFact.seq (Hybrid.initY1Low_fact (P := P) hyL)
    (Hybrid.lowRounds_fact (P := P) U e hctrlL (Reference.referenceXWidth inst) hM)
  have hpk : Q = L0.card + max 0 ((Finset.range (Reference.referenceXWidth inst)).sup e) := hF.2
  have hx0 : Reference.referenceXWidth inst ≠ 0 := by
    have := PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst Reference.m2048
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

end Shor.AF.SF17p
