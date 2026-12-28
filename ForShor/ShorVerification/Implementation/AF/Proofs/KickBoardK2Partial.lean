import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardRound
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Loose
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2S

/-!
# The semiclassical J5 kick board at 2048 for every scope map (partial and mixed scopes; lane K2)

Lane K's round (`KickBoardRound`) takes one form on every scope (`J5Ctx`). Here the scope map `σ` is arbitrary: mixed
AF-B2u / AF-B2r forms, partial kicks, any thresholds. The only condition is that no J5 scope is AF-B3: an
`adaptiveB3` primitive kicks the full run in AF-B3 (`KScopes.ofDecl_b3_full`), and these statements do not cover it.
The loose fit `k2LooseFits` (`KickBoardK2Loose`) always holds. The
layout is the run's own (`runLayout σ`), so off-board scopes (`product`, `hybridSite`, `qftComparator`, and
`qftExponent` on this readout) count through the catalyst and carries they allocate.

Per round, with `car` the carries' width:
* Step 3 is `step3Peak` (3 at the one-qubit negation). It is always reached.
* Each QFT is `2` plain or `2 + car` kicked; `k2qT σ car` is `2 + car` iff a work, data or scratch QFT is kicked.
* Each macro site is `0` plain or `≤ car` kicked (`site_Stmt`); `k2sT σ car` is `car` iff a step scope is kicked.

Results:
* `k2_round_partial` (upper bound): one multiplication returns its live set and peaks at most
  `max step3Peak (max qT sT)` above it.
* `k2_round_lb3`: it reaches `step3Peak`.
* `k2_round_lbQ`: it reaches `2 + car` when a work, data or scratch QFT is kicked.
* `j5_semiclassical_partial` (the board, 2048 bits, every policy at the one-qubit negation, `4 ≤ W ≤ 64`):
  `8796 + |cat| + (qK ? max 3 (2 + car) : 3) ≤ peak ≤ 8796 + |cat| + max 3 (max qT sT)`.
  This is an equality unless a step site is kicked, no QFT is, and `car > 3`. In that case only the upper bound is
  proved; no kicked-site reach node exists.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4c sf_C2_N4d sf_C2_N4e sf_C2_N7c sf_LW_mono sf_LWEq.toLW
  sf8_seq3 sf8_adj sf8_IQFT sf8_Hreg_LW sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq
  sf8_macro_qft sf8_plainQFT sf8_strip_LW sf_C2_N11b sf_C2_N12lb)

/-! ## The scope map's terms -/

/-- The J5 run's scopes (the classifier's): every scope but the hybrid's and the PP board's. -/
def k2J5Scope (s : KScope) : Prop := s ≠ .product ∧ s ≠ .hybridSite ∧ s ≠ .qftComparator

/-- A work, data or scratch QFT is kicked. -/
def k2qK (σ : KScopes) : Bool := (σ .qftWork).isSome || (σ .qftData).isSome || (σ .qftScratch).isSome

/-- A step site is kicked. -/
def k2sK (σ : KScopes) : Bool := (σ .step1).isSome || (σ .step2).isSome || (σ .step4).isSome || (σ .step5).isSome

def k2qT (σ : KScopes) (car : ℕ) : ℕ := if k2qK σ then 2 + car else 2
def k2sT (σ : KScopes) (car : ℕ) : ℕ := if k2sK σ then car else 0

theorem k2_qK_of {σ : KScopes} {s : KScope} {f : Form} (hs : s = .qftWork ∨ s = .qftData ∨ s = .qftScratch)
    (hf : σ s = some f) : k2qK σ = true := by
  rcases hs with rfl | rfl | rfl <;> simp [k2qK, hf]

theorem k2_sK_of {σ : KScopes} {s : KScope} {f : Form}
    (hs : s = .step1 ∨ s = .step2 ∨ s = .step4 ∨ s = .step5) (hf : σ s = some f) : k2sK σ = true := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [k2sK, hf]

theorem k2_scope_qft {s : KScope} (hs : s = .qftWork ∨ s = .qftData ∨ s = .qftScratch) : k2J5Scope s := by
  rcases hs with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

theorem k2_scope_site {s : KScope} (hs : s = .step1 ∨ s = .step2 ∨ s = .step4 ∨ s = .step5) : k2J5Scope s := by
  rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

/-- The classifier sends a round's QFT register to the work, data or scratch scope. -/
theorem k2_cls_qft_round (RL : Reference.ReferenceShorLayout) (r : ExtReg)
    (hr : r.active = RL.work.active ∨ r.active = (RL.data.grow 1).active ∨ r.active = RL.scratch.active)
    (s : KScope) (h : (j5Classifier RL).qft r = some s) : s = .qftWork ∨ s = .qftData ∨ s = .qftScratch := by
  unfold j5Classifier at h
  simp only at h
  split_ifs at h <;> cases h <;> simp_all

/-- The classifier's site scopes are the four steps'. -/
theorem k2_cls_site (RL : Reference.ReferenceShorLayout) (ctrl : Option ℕ) (x z : Reg) (s : KScope)
    (h : (j5Classifier RL).site ctrl x z = some s) : s = .step1 ∨ s = .step2 ∨ s = .step4 ∨ s = .step5 := by
  unfold j5Classifier at h
  cases ctrl <;> simp only at h <;> split_ifs at h <;> cases h <;> simp

/-! ## The context of a multiplication -/

/-- `J5Ctx` with the scope map arbitrary: every kicked J5 scope's form is not AF-B3 and fits the run's layout; the
data (grown), work and scratch registers are distinct. -/
structure J5CtxP (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (c : ℕ) (L : Finset ℕ) : Prop where
  adm : P.Admissible
  formOK : ∀ s f, σ s = some f → k2J5Scope s → f ≠ .b3 ∧ k2LooseFits f p (j5Run σ p RL).lay
  mul : MulSpace RL.data RL.work RL.scratch RL.flag c L
  hosted : (j5Run σ p RL).lay.tFresh = false
  t_mem : (j5Run σ p RL).lay.t ∈ L
  cat_sub : regQubitSet (j5Run σ p RL).lay.cat ⊆ L
  car_apart : _root_.Disjoint (L ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
    regQubitSet RL.scratch.reserve) (regQubitSet (j5Run σ p RL).lay.car)
  dataW : (RL.data.grow 1).width < bigMstar
  dataW2 : 2 ≤ (RL.data.grow 1).width
  workW : 2 ≤ RL.work.width ∧ RL.work.width < bigMstar
  scrW : 2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar
  regs : (RL.data.grow 1).active ≠ RL.work.active ∧ RL.scratch.active ≠ RL.work.active ∧
    RL.scratch.active ≠ (RL.data.grow 1).active

section Round

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout}
  {c : ℕ} {L : Finset ℕ}

theorem J5CtxP.carL (C : J5CtxP P σ p RL c L) : _root_.Disjoint L (regQubitSet (j5Run σ p RL).lay.car) :=
  Finset.disjoint_of_subset_left
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) C.car_apart

theorem J5CtxP.carD (C : J5CtxP P σ p RL c L) :
    _root_.Disjoint (L ∪ regQubitSet (RL.data.grow 1).reserve) (regQubitSet (j5Run σ p RL).lay.car) :=
  Finset.disjoint_of_subset_left (Finset.subset_union_left.trans Finset.subset_union_left) C.car_apart

theorem J5CtxP.carW (C : J5CtxP P σ p RL c L) :
    _root_.Disjoint (L ∪ regQubitSet RL.work.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
  refine Finset.disjoint_of_subset_left ?_ C.car_apart
  intro q hq
  rcases Finset.mem_union.1 hq with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem J5CtxP.carS (C : J5CtxP P σ p RL c L) :
    _root_.Disjoint (L ∪ regQubitSet RL.scratch.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
  refine Finset.disjoint_of_subset_left ?_ C.car_apart
  intro q hq
  rcases Finset.mem_union.1 hq with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · exact Finset.mem_union_right _ h

theorem J5CtxP.dataActW (C : J5CtxP P σ p RL c L) : RL.data.active.width < bigMstar := by
  have h := C.dataW
  have : RL.data.active.width ≤ (RL.data.grow 1).active.width := by
    simp [Reg.width, ExtReg.grow, Reg.append]
  exact lt_of_le_of_lt this h

/-- A round QFT: plain `2`, kicked `2 + car`; at most `k2qT`. -/
theorem rdP_qft (C : J5CtxP P σ p RL c L) (r : ExtReg)
    (hrs : r.active = RL.work.active ∨ r.active = (RL.data.grow 1).active ∨ r.active = RL.scratch.active)
    (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (j5Run σ p RL).lay.car))
    (hw : r.width < bigMstar) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) h) L
      (k2qT σ (j5Run σ p RL).lay.car.width) := by
  have h2 : 2 ≤ k2qT σ (j5Run σ p RL).lay.car.width := by unfold k2qT; split <;> omega
  cases hc : (j5Classifier RL).qft r with
  | none =>
    simp only [lowerGateK, hc]
    exact sf_LW_mono (sf8_plainQFT P C.adm r h L hr hres) h2
  | some s =>
    simp only [lowerGateK, hc]
    cases hf : σ s with
    | none =>
      have e : lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s r h = (ofPolicyShaved P).lowerQFT r h := by
        simp only [lowerQFTK, j5Run, hf]
      rw [e]
      exact sf_LW_mono (sf8_plainQFT P C.adm r h L hr hres) h2
    | some f =>
      have hsc := k2_cls_qft_round RL r hrs s hc
      obtain ⟨hb3, hfit⟩ := C.formOK s f hf (k2_scope_qft hsc)
      obtain ⟨w, a, pk⟩ := qft_proofL P C.adm (j5Run σ p RL) s f hf rfl hb3 hfit r h L hr hres C.cat_sub hcar hw
      refine ⟨w, a, ?_⟩
      rw [pk]
      unfold k2qT
      rw [k2_qK_of hsc hf]
      split <;> simp

/-- A round macro site: the plain strip `0`, kicked `≤ car`; at most `k2sT`. -/
theorem rdP_site (C : J5CtxP P σ p RL c L) (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate)
    (hG : macroArgs? G = some (ctrl, φ, x, z)) (h : (ofPolicyShaved P).GateWorkspaceOK G)
    (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L) (hc : ∀ c', ctrl = some c' → c' ∈ L)
    (hB : x.width < bigMstar ∧ z.width < bigMstar) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) G h) L
      (k2sT σ (j5Run σ p RL).lay.car.width) := by
  cases G with
  | seq U V =>
    cases hcs : (j5Classifier RL).site ctrl x z with
    | none =>
      simp only [lowerGateK, hG, hcs]
      exact sf_LW_mono (sf8_strip_LW P P.negation ctrl φ x z L hx hz hc) (Nat.zero_le _)
    | some s =>
      simp only [lowerGateK, hG, hcs]
      cases hf : σ s with
      | none =>
        have e : siteS P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 s ctrl φ x z =
            lowerOps (ofPolicyShaved P) (stripOps 1 ctrl φ x z false false) := by
          simp only [siteS, j5Run, hf]
        rw [e]
        exact sf_LW_mono (sf8_strip_LW P P.negation ctrl φ x z L hx hz hc) (Nat.zero_le _)
      | some f =>
        have hsc := k2_cls_site RL ctrl x z s hcs
        obtain ⟨hb3, hfit⟩ := C.formOK s f hf (k2_scope_site hsc)
        have := site_proofL P C.adm .bands (ofPolicyShaved P) (j5Run σ p RL) s f hf rfl hb3 hfit C.hosted ctrl φ x z L
          hx hz (fun c' h' => ⟨hc c' h', C.t_mem⟩) C.cat_sub C.carL (fun _ => hB)
        unfold k2sT
        rw [k2_sK_of hsc hf]
        exact this
  | _ => simp [macroArgs?] at hG

theorem rdP_seq (A B : Gate) (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.seq A B))
    (hn : macroArgs? (Gate.seq A B) = none) :
    lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.seq A B) h =
      LowGate.seq (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) A h.1)
        (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) B h.2) := by
  simp only [lowerGateK, hn]

/-- A kicked round QFT, exactly: `2 + car` above `L`, forwards and backwards. -/
theorem rdP_qft_exact (C : J5CtxP P σ p RL c L) (r : ExtReg) (s : KScope) (f : Form)
    (hs : s = .qftWork ∨ s = .qftData ∨ s = .qftScratch) (hf : σ s = some f)
    (h : (ofPolicyShaved P).QFTReserveOK r) (hw2 : 2 ≤ r.width)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (j5Run σ p RL).lay.car))
    (hw : r.width < bigMstar) :
    after (lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s r h) true L = L ∧
    after (lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s r h) false L = L ∧
    peak (scratchFor P.negation) (lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s r h) true L =
      L.card + (2 + (j5Run σ p RL).lay.car.width) ∧
    peak (scratchFor P.negation) (lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s r h) false L =
      L.card + (2 + (j5Run σ p RL).lay.car.width) := by
  obtain ⟨hb3, hfit⟩ := C.formOK s f hf (k2_scope_qft hs)
  obtain ⟨w, a, pk⟩ := qft_proofL P C.adm (j5Run σ p RL) s f hf rfl hb3 hfit r h L hr hres C.cat_sub hcar hw
  rw [ite_eq_left hw2] at pk
  obtain ⟨a', p'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) w a
  exact ⟨a, a', pk, p'.trans pk⟩

/-- The round's data and scratch transforms are classified to their own scopes (the registers are distinct). -/
theorem rdP_cls_data (C : J5CtxP P σ p RL c L) (r : ExtReg) (hr : r.active = (RL.data.grow 1).active) :
    (j5Classifier RL).qft r = some .qftData := by
  have h1 := C.regs.1
  simp [j5Classifier, hr, h1]

theorem rdP_cls_scratch (C : J5CtxP P σ p RL c L) (r : ExtReg) (hr : r.active = RL.scratch.active) :
    (j5Classifier RL).qft r = some .qftScratch := by
  have h2 := C.regs.2.1
  have h3 := C.regs.2.2
  simp [j5Classifier, hr, h2, h3]

theorem rdP_cls_work (r : ExtReg) (hr : r.active = RL.work.active) :
    (j5Classifier RL).qft r = some .qftWork := by
  simp [j5Classifier, hr]

/-- Steps 1, 2 and 5: at most `max qT sT`. -/
theorem rdP_steps125 (C : J5CtxP P σ p RL c L)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L
        (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) ∧
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2) L
        (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) ∧
    sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L
        (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) := by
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
    have f2 := rdP_site C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h1.2.1
      hM.data_active_live hM.work_live hcL ⟨C.dataActW, hwW⟩
    have f3 := rdP_qft C hmod.step1Workspace.zExt (Or.inl rfl) h1.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := rdP_qft C hmod.step2Workspace.zExt (Or.inr (Or.inl rfl)) h2.1 hM.data_live hM.data_res C.carD hdW
    have f2 := rdP_site C none _ RL.work.active (RL.data.grow 1).active _ (sf8_macro_u _ _ _ _) h2.2.1
      hM.work_live hM.data_live (fun c' hc' => by cases hc') ⟨hwW, hdW⟩
    have f3 := rdP_qft C hmod.step2Workspace.zExt (Or.inr (Or.inl rfl)) h2.2.2 hM.data_live hM.data_res C.carD hdW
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
    have f2 := rdP_site C (some c) _ (RL.data.grow 1).active RL.work.active _ (sf8_macro_c _ _ _ _ _) h5.2.1
      hM.data_live hM.work_live hcL ⟨hdW, hwW⟩
    have f3 := rdP_qft C hmod.step5Workspace.zExt (Or.inl rfl) h5.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- The plain scratch QFT from the Step-3 set (its first reserve qubit live): ends at `L`, `+2`. -/
theorem rdP_plainPre (hAdm : P.Admissible) (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (hw2 : 2 ≤ r.width)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    kW P.negation ((ofPolicyShaved P).lowerQFT r h) (L ∪ allocBits r 1) L (L.card + 2) := by
  have hW := AF.ofPolicyShavedOf_walk P (AF.signedPlan_ready P) (AF.cSignedPlan_ready P)
  obtain ⟨hg, ha, hp⟩ := QubitCount.SFactL.qft_prelive (Lw := ofPolicyShaved P) (need := fun _ _ => 0)
    (pc := fun wx _ wz _ => (fun _ _ => 0) wx wz) hw2 hr hres
  obtain ⟨la, lp⟩ := QubitCount.lower_walkL (ofPolicyShaved P) (fun _ _ => 0) hW.1 hW.2 hAdm (Gate.QFT r) h true
    (L ∪ allocBits r 1) hg
  refine ⟨la.trans ha, ?_⟩
  have e : peak (scratchFor P.negation) ((ofPolicyShaved P).lowerQFT r h) true (L ∪ allocBits r 1) =
      L.card + QubitCount.Rec.qftPeakOf (fun _ _ => 0) r.width := lp.trans hp
  rw [e, QubitCount.PQ5.qftPeakOf_const, ite_eq_left hw2]

/-- Step 4 from the Step-3 live set: ends at `L`, at most `max (max qT sT) (1 + negationScratch)`. -/
theorem rdP_step4 (C : J5CtxP P σ p RL c L)
    (N : ℕ) (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)) :
    kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) h)
      (L ∪ allocBits RL.scratch 1) L
      (L.card + max (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width))
        (1 + negationScratch P.negation RL.scratch.width)) := by
  have hM := C.mul
  have hz := mulWs_zExt hs4
  have hzA : regQubitSet hs4.mulWorkspace.zExt.active ⊆ L := by rw [hz]; exact hM.scratch_live
  have hzR : _root_.Disjoint L (regQubitSet hs4.mulWorkspace.zExt.reserve) := by rw [hz]; exact hM.scratch_res
  have hzC : _root_.Disjoint (L ∪ regQubitSet hs4.mulWorkspace.zExt.reserve) (regQubitSet (j5Run σ p RL).lay.car) := by
    rw [hz]; exact C.carS
  have hzW : hs4.mulWorkspace.zExt.width < bigMstar := by rw [hz]; exact C.scrW.2
  have hz2 : 2 ≤ hs4.mulWorkspace.zExt.width := by rw [hz]; exact C.scrW.1
  have hzS : hs4.mulWorkspace.zExt.active = RL.work.active ∨ hs4.mulWorkspace.zExt.active = (RL.data.grow 1).active ∨
      hs4.mulWorkspace.zExt.active = RL.scratch.active := Or.inr (Or.inr (by rw [hz]))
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
  rw [rdP_seq _ _ h' n1, rdP_seq _ _ h'.2 n2, rdP_seq _ _ h'.2.2 n3, rdP_seq _ _ h'.2.2.2 n4]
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
      (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace) hm) L
      (k2sT σ (j5Run σ p RL).lay.car.width) :=
    fun hm => rdP_site C none _ RL.work.active RL.scratch.active _ (sf8_macro_u _ _ _ _) hm hM.work_live
      hM.scratch_live (fun c' hc' => by cases hc') ⟨C.workW.2, C.scrW.2⟩
  have fQ : ∀ hm, sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hs4.mulWorkspace.zExt) hm) L (k2qT σ (j5Run σ p RL).lay.car.width) :=
    fun hm => rdP_qft C _ hzS hm hzA hzR hzC hzW
  have fMulL : ∀ hm, sf_LW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      Gm hm) L (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) := by
    intro hm
    rw [hMul hm]
    exact sf_LW_mono (sf_C2_N4a (fQ _) (sf_C2_N4a (fS _) (sf_C2_N4d (fQ _)))) (by omega)
  have fQpre : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hs4.mulWorkspace.zExt) h'.1.1) (L ∪ allocBits RL.scratch 1) L
      (L.card + k2qT σ (j5Run σ p RL).lay.car.width) := by
    rw [hb]
    cases hc : (j5Classifier RL).qft hs4.mulWorkspace.zExt with
    | none =>
      simp only [lowerGateK, hc]
      exact kW_mono (rdP_plainPre C.adm _ h'.1.1 hz2 hzA hzR) (by unfold k2qT; split <;> omega)
    | some s =>
      simp only [lowerGateK, hc]
      cases hf : σ s with
      | none =>
        have e : lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) s hs4.mulWorkspace.zExt h'.1.1 =
            (ofPolicyShaved P).lowerQFT hs4.mulWorkspace.zExt h'.1.1 := by
          simp only [lowerQFTK, j5Run, hf]
        rw [e]
        exact kW_mono (rdP_plainPre C.adm _ h'.1.1 hz2 hzA hzR) (by unfold k2qT; split <;> omega)
      | some f =>
        have hsc := k2_cls_qft_round RL _ hzS s hc
        obtain ⟨hb3, hfit⟩ := C.formOK s f hf (k2_scope_qft hsc)
        have := qftPre_proofL P C.adm (j5Run σ p RL) s f hf rfl hb3 hfit _ h'.1.1 L hz2 hzA hzR C.cat_sub hzC hzW
        unfold k2qT
        rw [k2_qK_of hsc hf]
        exact this
  have fMul : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) Gm h'.1)
      (L ∪ allocBits RL.scratch 1) L
      (L.card + max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) := by
    rw [hMul h'.1]
    have := kW_seq fQpre (kW_of_LW (sf_C2_N4a (fS h'.1.2.1) (sf_C2_N4d (fQ h'.1.2.2))))
    exact kW_mono this (by simp only [max_le_iff]; omega)
  have hdif := AF.LaneK.diff_proof P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) (RL.data.grow 1) RL.work RL.scratch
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
      (Gate.adj Gm) h'.2.2.2.2) L L
      (L.card + max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width)) := by
    rw [sf8_adj]
    exact kW_of_LW (sf_C2_N4d (fMulL _))
  have := kW_seq fMul (kW_seq fD (kW_seq fX (kW_seq fDa fMa)))
  exact kW_mono this (by simp only [max_le_iff]; omega)

end Round

/-! ## One multiplication -/

section RoundMain

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout}
  {c : ℕ} {L : Finset ℕ}

/-- **One multiplication, upper bound**, for any scope map in `J5CtxP`. -/
theorem k2_round_partial (C : J5CtxP P σ p RL c L) (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4)) :
    kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) L L
      (L.card + max (step3Peak P.negation RL.scratch.width)
        (max (k2qT σ (j5Run σ p RL).lay.car.width) (k2sT σ (j5Run σ p RL).lay.car.width))) := by
  have e := sf_C2_N7c P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) a N c RL.data RL.work
    RL.scratch RL.flag hw hs4 h
  rw [e]
  obtain ⟨f1, f2, f5⟩ := rdP_steps125 C hw a N (_root_.Shor.step5Constant a N) h.1 h.2.1
    h.2.2.2.2
  obtain ⟨a3, p3⟩ := AF.LaneK.step3_proof P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) N RL.data RL.work
    RL.scratch RL.flag c L hs4 C.mul h.2.2.1
  have f4 := rdP_step4 C N hs4 h.2.2.2.1
  have hneg : 1 + negationScratch P.negation RL.scratch.width ≤ step3Peak P.negation RL.scratch.width := by
    unfold step3Peak; omega
  have f3 : kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step3 N (RL.data.grow 1) RL.scratch RL.flag) h.2.2.1) L (L ∪ allocBits RL.scratch 1)
      (L.card + step3Peak P.negation RL.scratch.width) := ⟨a3, p3.le⟩
  have := kW_seq (kW_of_LW f1) (kW_seq (kW_of_LW f2) (kW_seq f3 (kW_seq f4 (kW_of_LW f5))))
  exact kW_mono this (by simp only [max_le_iff]; omega)

/-- **One multiplication reaches Step 3.** -/
theorem k2_round_lb3 (C : J5CtxP P σ p RL c L) (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4)) :
    L.card + step3Peak P.negation RL.scratch.width ≤ peak (scratchFor P.negation)
      (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) true L := by
  have e := sf_C2_N7c P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) a N c RL.data RL.work
    RL.scratch RL.flag hw hs4 h
  rw [e]
  obtain ⟨f1, f2, -⟩ := rdP_steps125 C hw a N (_root_.Shor.step5Constant a N) h.1 h.2.1
    h.2.2.2.2
  obtain ⟨-, p3⟩ := AF.LaneK.step3_proof P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) N RL.data RL.work
    RL.scratch RL.flag c L hs4 C.mul h.2.2.1
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
  rw [p3]

/-- **One multiplication reaches `2 + car`** when a work, data or scratch QFT is kicked. -/
theorem k2_round_lbQ (C : J5CtxP P σ p RL c L) (hK : k2qK σ = true) (a N : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4)) :
    L.card + (2 + (j5Run σ p RL).lay.car.width) ≤ peak (scratchFor P.negation)
      (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) true L := by
  have hM := C.mul
  have e := sf_C2_N7c P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) a N c RL.data RL.work
    RL.scratch RL.flag hw hs4 h
  rw [e]
  obtain ⟨f1, f2, -⟩ := rdP_steps125 C hw a N (_root_.Shor.step5Constant a N) h.1 h.2.1
    h.2.2.2.2
  have hwW : RL.work.active.width < bigMstar := C.workW.2
  have hdW : (RL.data.grow 1).active.width < bigMstar := C.dataW
  simp only [k2qK, Bool.or_eq_true, Option.isSome_iff_exists] at hK
  rcases hK with (⟨fw, hfw⟩ | ⟨fd, hfd⟩) | ⟨fs, hfs⟩
  · -- the work QFT, Step 1's inverse transform
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
    rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hw) h.1 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.H_reg RL.work.active)
        (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
          hw.step1Workspace)
        (_root_.Shor.IQFT hw.step1Workspace.zExt) h.1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have g1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) P.negation
      RL.work.active L hM.work_live h.1.1
    have g2 := (rdP_site C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h.1.2.1
      hM.data_active_live hM.work_live (fun c' hc' => by cases hc'; exact hM.ctrl_mem) ⟨C.dataActW, hwW⟩).2.1
    have hQ : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hw.step1Workspace.zExt) h.1.2.2 =
        lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) .qftWork hw.step1Workspace.zExt h.1.2.2 := by
      simp only [lowerGateK, rdP_cls_work (RL := RL) hw.step1Workspace.zExt rfl]
    obtain ⟨-, -, -, pb⟩ := rdP_qft_exact C hw.step1Workspace.zExt .qftWork fw (Or.inl rfl) hfw h.1.2.2 C.workW.1
      hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT, hQ]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [g1.2.1]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [g2]
    simp only [QubitCount.peak, Bool.not_true, pb]
    exact le_refl _
  · -- the data QFT, Step 2's forward transform
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [f1.2.1]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
    rw [show lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hw) h.2.1 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hw.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hw.step2Workspace)
        (_root_.Shor.IQFT hw.step2Workspace.zExt) h.2.1 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
    have hQ : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hw.step2Workspace.zExt) h.2.1.1 =
        lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) .qftData hw.step2Workspace.zExt h.2.1.1 := by
      simp only [lowerGateK, rdP_cls_data C hw.step2Workspace.zExt rfl]
    have hd2 : 2 ≤ hw.step2Workspace.zExt.width := C.dataW2
    obtain ⟨-, -, pf, -⟩ := rdP_qft_exact C hw.step2Workspace.zExt .qftData fd (Or.inr (Or.inl rfl)) hfd h.2.1.1
      hd2 hM.data_live hM.data_res C.carD hdW
    rw [hQ, pf]
  · -- the scratch QFT, Step 4's multiplication `mul`, its inverse transform
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [f1.2.1]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [f2.2.1]
    obtain ⟨a3, -⟩ := AF.LaneK.step3_proof P C.adm .bands (j5Run σ p RL) 1 (j5Classifier RL) N RL.data RL.work
      RL.scratch RL.flag c L hs4 C.mul h.2.2.1
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [a3]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ _).1
    -- Step 4 = mul ;; diff ;; CNOT ;; †diff ;; †mul
    have hz := mulWs_zExt hs4
    have hzA : regQubitSet hs4.mulWorkspace.zExt.active ⊆ L := by rw [hz]; exact hM.scratch_live
    have hzR : _root_.Disjoint L (regQubitSet hs4.mulWorkspace.zExt.reserve) := by rw [hz]; exact hM.scratch_res
    have hzC : _root_.Disjoint (L ∪ regQubitSet hs4.mulWorkspace.zExt.reserve)
        (regQubitSet (j5Run σ p RL).lay.car) := by rw [hz]; exact C.carS
    have hzW : hs4.mulWorkspace.zExt.width < bigMstar := by rw [hz]; exact C.scrW.2
    have hz2 : 2 ≤ hs4.mulWorkspace.zExt.width := by rw [hz]; exact C.scrW.1
    have hzS : hs4.mulWorkspace.zExt.active = RL.work.active ∨
        hs4.mulWorkspace.zExt.active = (RL.data.grow 1).active ∨
        hs4.mulWorkspace.zExt.active = RL.scratch.active := Or.inr (Or.inr (by rw [hz]))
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
        (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) :=
      e4 ▸ h.2.2.2.1
    have eG : lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) h.2.2.2.1 =
        lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) h' :=
      rfl
    have n1 : macroArgs? (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag)
        (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) = none := rfl
    rw [eG, rdP_seq _ _ h' n1]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ _).1
    rw [sf8_seq3 P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) _ _ _ h'.1 (sf8_macro_qft _ _)
      (sf8_macro_useq _ _ _ _ _)]
    -- the first transform from the Step-3 set ends at `L`
    have hQ : ∀ hq', lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hs4.mulWorkspace.zExt) hq' =
        lowerQFTK P .bands (ofPolicyShaved P) (j5Run σ p RL) .qftScratch hs4.mulWorkspace.zExt hq' := by
      intro hq'
      simp only [lowerGateK, rdP_cls_scratch C hs4.mulWorkspace.zExt (by rw [hz])]
    obtain ⟨hbs3, hfit⟩ := C.formOK .qftScratch fs hfs (k2_scope_qft (Or.inr (Or.inr rfl)))
    have hpre := qftPre_proofL P C.adm (j5Run σ p RL) .qftScratch fs hfs rfl hbs3 hfit _ h'.1.1 L hz2 hzA hzR
      C.cat_sub hzC hzW
    rw [hQ h'.1.1]
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ _).2
    rw [hb, hpre.1]
    have gS := (rdP_site C none φ RL.work.active RL.scratch.active _ (sf8_macro_u _ _ _ _) h'.1.2.1
      hM.work_live hM.scratch_live (fun c' hc' => by cases hc') ⟨C.workW.2, C.scrW.2⟩).2.1
    refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
    rw [gS, sf8_adj, hQ h'.1.2.2]
    obtain ⟨-, -, -, pb⟩ := rdP_qft_exact C hs4.mulWorkspace.zExt .qftScratch fs (Or.inr (Or.inr rfl)) hfs h'.1.2.2
      hz2 hzA hzR hzC hzW
    simp only [QubitCount.peak, Bool.not_true, pb]
    exact le_refl _

end RoundMain

/-! ## The semiclassical J5 board at 2048, any scope map -/

/-- The reference layout's registers at 2048: data (grown) 2049, work 2347, scratch 4398 wide, so distinct. -/
theorem k2_regs2048 (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048
    2 ≤ (RL.data.grow 1).width ∧
    ((RL.data.grow 1).active ≠ RL.work.active ∧ RL.scratch.active ≠ RL.work.active ∧
      RL.scratch.active ≠ (RL.data.grow 1).active) := by
  intro RL
  obtain ⟨hdW, hwW, hsW, -⟩ := QubitCount.reference_widths_2048 hN
  have hmod := PhaseProductLowerer.Reference.reference_modMulCircuitWorkspaceOK (ofPolicyShaved P) inst
    Reference.m2048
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
  refine ⟨by show 2 ≤ regSize (RL.data.grow 1).active; omega, ?_, ?_, ?_⟩
  · intro h; have := congrArg regSize h; omega
  · intro h; have := congrArg regSize h; omega
  · intro h; have := congrArg regSize h; omega

/-- **The semiclassical J5 kick board at 2048, any scope map** whose kicked J5 scopes fit the run's layout (every
policy at the one-qubit negation, `4 ≤ W ≤ 64`, every 2048-bit instance). The base is the printed base plus the
run's catalyst (`runLayout σ`: off-board scopes included). Lower: Step 3, and `2 + car` when a work, data or scratch
QFT is kicked. Upper: `max 3 (max qT sT)`. -/
theorem j5_semiclassical_partial (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (σ : KScopes) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hσ3 : ∀ s, k2J5Scope s → σ s ≠ some .b3) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let k := j5Run σ p RL
    let Q := (j5SemiclassicalK P σ p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat)
    8796 + regSize k.lay.cat + (if k2qK σ then max 3 (2 + k.lay.car.width) else 3) ≤ Q ∧
      Q ≤ 8796 + regSize k.lay.cat + max 3 (max (k2qT σ k.lay.car.width) (k2sT σ k.lay.car.width)) := by
  intro Lw RL k Q
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hcard, hx0, hd0⟩ := setupSC_proof P hAdm σ p hW4 hW64 inst hN
  obtain ⟨hdw2, hregs⟩ := k2_regs2048 P inst hN
  set c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 with hc
  set L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat with hL0
  have hfit : ∀ s f, σ s = some f → k2J5Scope s → f ≠ .b3 ∧ k2LooseFits f p k.lay := fun s f hf hs =>
    ⟨fun e => hσ3 s hs (e ▸ hf), k2_looseFits_runLayout σ p _ _ s f hf (fun e => hσ3 s hs (e ▸ hf)) hW4⟩
  have C : J5CtxP P σ p RL c L0 :=
    ⟨hAdm, hfit, hmul, rfl, ht, Finset.subset_union_right, hcar, hd, hdw2, hw, hs, hregs⟩
  have h3 : step3Peak P.negation RL.scratch.width = 3 := by rw [hNeg]; rfl
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ := sf_C2_N11b P σ p inst Reference.m2048 .gadget hd0
  have hcL : c ∈ L0 := C.mul.ctrl_mem
  set E := max 3 (max (k2qT σ k.lay.car.width) (k2sT σ k.lay.car.width)) with hE
  set B := (if k2qK σ then max 3 (2 + k.lay.car.width) else 3) with hB
  have hR : ∀ j, kW P.negation (U j) L0 L0 (L0.card + E) ∧
      L0.card + B ≤ peak (scratchFor P.negation) (U j) true L0 := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    rw [hUj]
    have up := k2_round_partial C _ _ _ _ hj
    have l3 := k2_round_lb3 C _ _ _ _ hj
    rw [h3] at up l3
    refine ⟨up, ?_⟩
    rw [hB]
    split
    · rename_i hK
      have lq := k2_round_lbQ C hK _ _ _ _ hj
      have e : L0.card + max 3 (2 + k.lay.car.width) = max (L0.card + 3) (L0.card + (2 + k.lay.car.width)) := by
        omega
      rw [e]
      exact max_le l3 lq
    · exact l3
  have hqI : kW P.negation I L0 L0 L0.card := by
    rw [hI]
    have hqL : q ∈ L0 := C.mul.data_active_live (by simp only [regQubitSet, List.mem_toFinset]; exact hq)
    exact ⟨by simp [after, LowGate.usedQubits, hqL], by simp [peak, LowGate.usedQubits, hqL]⟩
  have hup := kW_rounds P.negation I Z _ U c L0 E (regSize RL.x.active) hcL hZ rfl hqI (fun j => (hR j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ U c L0 (regSize RL.x.active) hcL hZ rfl hqI.1
    (fun j => (hR j).1.1) 0 hx0
  show 8796 + regSize k.lay.cat + B ≤ MLowGate.peakQubitsFor P.negation (j5SemiclassicalK P σ p inst Reference.m2048)
      L0 ∧ MLowGate.peakQubitsFor P.negation (j5SemiclassicalK P σ p inst Reference.m2048) L0 ≤
      8796 + regSize k.lay.cat + E
  unfold MLowGate.peakQubitsFor
  rw [hM, ← hcard]
  exact ⟨le_trans (hR 0).2 hdn, hup.2⟩

end Shor.AF.SF17p
