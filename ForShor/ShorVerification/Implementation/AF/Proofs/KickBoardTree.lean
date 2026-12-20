import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrectTree
import ForShor.ShorVerification.Submission.ShaveKickTreeCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardRound
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2S
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2J5
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Hyb
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeHyb

/-!
# The tree kick board peaks at 2048 (lane Q, by hand)

K19's tree statements (`Submission/ShaveKickTreeCert.lean`), verbatim:

* `AF.j5_tree_semiclassical_kick_peak P t : J5TreeSemiclassicalKickPeak2048Stmt P t` (closed);
* `AF.j5_tree_coherent_kick_peak P t : J5TreeCoherentKickPeak2048Stmt P t` (closed);
* `AF.tree_hybrid_measured_kick_peak P t : TreeHybridMeasuredKickPeak2048Stmt P t` (closed);
* `AF.tree_hybrid_coherent_kick_peak P t : TreeHybridCoherentKickPeak2048Stmt P t` (closed). Their tree core nodes
  `SF17p.hybCoreM_StmtTq t` / `hybCoreC_StmtTq t` are P-AF17pHM's / P-AF17pHC's proofs twinned (`hybCoreM_proofTq`,
  `hybCoreC_proofTq`; every run declaration carries the suffix `Tq`, so the runs' own names stay free for their
  promotion). The conditional forms `tree_hybrid_{measured,coherent}_kick_peak_of` remain.

Lane K's and K2's board-peak proofs (`KickBoardSkel` to `KickBoardK2Hyb`) fix the lowerer `ofPolicyShaved P` and the
kick tree `.bands`. Each declaration that depends on them is restated here for `ofTreeShaved P t` and the tree `t`,
with the suffix `Tq` and the original text otherwise unchanged. The nodes the tree shares with the policy board are
reused, not restated: `site`, `mid`, `root` and `ct` (any tree and lowerer); `qft` / `qftPre` (lane K's `qft_gen` at
the tree lowerer, whose plan is a middle: `hmidT`); the setups, `step3` and `diff` (the policy proofs, by `:=`). At
`t = .bands` the tree's core nodes are the policy board's by definition (`hybCoreM_of_tree`).
-/

-- ===== KickBoardSkel.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_rounds sf_roundsAux sf_C2_N11b sf_C2_N12lb)

/-! ## Walk predicates -/

/-! ## The context of a J5 multiplication -/

/-! ## Node statements -/

include t in
/-- **qft.** A kicked QFT (tree board, `ofTreeShaved P t`) of a register whose active part is live and whose reserve is not, the
catalyst live, the carries apart from both: well formed, returns `L`, peaks exactly `2 + carries` above it from two
qubits. -/
abbrev qft_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (k : KRun) (s : KScope) (f : Form), k.σ s = some f →
    k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (r : ExtReg) (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ),
      regQubitSet r.active ⊆ L → _root_.Disjoint L (regQubitSet r.reserve) → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car) → r.width < bigMstar →
        WellFormed (lowerQFTK P t (ofTreeShaved P t) k s r h) true L ∧
        after (lowerQFTK P t (ofTreeShaved P t) k s r h) true L = L ∧
        peak (scratchFor P.negation) (lowerQFTK P t (ofTreeShaved P t) k s r h) true L =
          L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0)

include t in
/-- **qftPre.** The same QFT with its first reserve qubit already live (Step 4's scratch QFT after Step 3): ends at
`L` (the qubit released), peaks `2 + carries` above `L`. -/
abbrev qftPre_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (k : KRun) (s : KScope) (f : Form), k.σ s = some f →
    k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (r : ExtReg) (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ), 2 ≤ r.width →
      regQubitSet r.active ⊆ L → _root_.Disjoint L (regQubitSet r.reserve) → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car) → r.width < bigMstar →
        kW P.negation (lowerQFTK P t (ofTreeShaved P t) k s r h) (L ∪ allocBits r 1) L
          (L.card + (2 + k.lay.car.width))

/-- **step3.** The printed Step 3 through `lowerGateK` (no site, QFT or bare product in it): from a multiplication's
live set, ends with the scratch's first reserve qubit live, peaks `step3Peak` above `L`. -/
abbrev step3_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (N : ℕ) (D W S : ExtReg) (flag c : ℕ) (L : Finset ℕ) (_hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag),
    MulSpace D W S flag c L →
    ∀ h : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step3 N (D.grow 1) S flag),
      after (lowerGateK P t (ofTreeShaved P t) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h) true L =
          L ∪ allocBits S 1 ∧
        peak (scratchFor P.negation)
          (lowerGateK P t (ofTreeShaved P t) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h) true L =
          L.card + step3Peak P.negation S.width

/-- **diff.** The comparator's printed difference block through `lowerGateK`, forwards and backwards: returns `L`,
peaks `1 + negationScratch` above it. -/
abbrev diff_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (D W S : ExtReg) (hcap : D.CanGrow 1) (L : Finset ℕ), regQubitSet D.active ⊆ L → regQubitSet S.active ⊆ L →
    _root_.Disjoint L (regQubitSet D.reserve) →
    ∀ (d : Bool) (h : (ofTreeShaved P t).GateWorkspaceOK (cmpLtNWDifference D W S hcap)),
      after (lowerGateK P t (ofTreeShaved P t) k rho cls (cmpLtNWDifference D W S hcap) h) d L = L ∧
        peak (scratchFor P.negation) (lowerGateK P t (ofTreeShaved P t) k rho cls (cmpLtNWDifference D W S hcap) h)
          d L = L.card + (1 + negationScratch P.negation S.width)

include t in
/-- **round.** One multiplication on the J5 run of `RL` from a live set satisfying `J5Ctx`: returns `L`, peaks
`max (step3Peak) (2 + carries)` above it, and reaches that. -/
abbrev round_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (f : Form) (c : ℕ)
    (L : Finset ℕ), J5Ctx P σ p RL f c L →
    ∀ (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
      (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
      (h : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4)),
      kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) L L
        (L.card + max (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width)) ∧
      L.card + max (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width) ≤
        peak (scratchFor P.negation) (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) true L

include t in
/-- **setupSC.** The semiclassical 2048-bit layout, any scopes: the multiplication's registers at the printed base
set plus the run's catalyst, the hosted transient and the catalyst live, the carries apart from the live set and the
three reserves, the register widths, the size of the live set, nonempty exponent and data registers. -/
abbrev setupSC_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048
      let c := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048
      let k := j5Run σ p RL
      let L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat
      MulSpace RL.data RL.work RL.scratch RL.flag c L0 ∧ k.lay.t ∈ L0 ∧
        _root_.Disjoint (L0 ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
          regQubitSet RL.scratch.reserve) (regQubitSet k.lay.car) ∧
        (RL.data.grow 1).width < bigMstar ∧ (2 ≤ RL.work.width ∧ RL.work.width < bigMstar) ∧
        (2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar) ∧
        L0.card = 8796 + regSize k.lay.cat ∧ 0 < regSize RL.x.active ∧ 0 < regSize RL.data.active

include t in
/-- **setupCoh.** The coherent 2048-bit layout (`ReferenceAF.allocateLayout`), any scopes: the same at `baseSet` plus
the catalyst for every exponent qubit as control, the exponent register live with its reserve apart from the live set
and the carries, its width, the size of the live set. -/
abbrev setupCoh_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let RL := ReferenceAF.allocateLayout (ofTreeShaved P t) inst Reference.m2048
      let k := j5Run σ p RL
      let L0 := ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪ regQubitSet k.lay.cat
      (∀ c ∈ RL.x.active.qubits, MulSpace RL.data RL.work RL.scratch RL.flag c L0) ∧ k.lay.t ∈ L0 ∧
        _root_.Disjoint (L0 ∪ regQubitSet RL.x.reserve ∪ regQubitSet (RL.data.grow 1).reserve ∪
          regQubitSet RL.work.reserve ∪ regQubitSet RL.scratch.reserve) (regQubitSet k.lay.car) ∧
        (RL.data.grow 1).width < bigMstar ∧ (2 ≤ RL.work.width ∧ RL.work.width < bigMstar) ∧
        (2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar) ∧
        regQubitSet RL.x.active ⊆ L0 ∧ _root_.Disjoint L0 (regQubitSet RL.x.reserve) ∧
        (2 ≤ RL.x.width ∧ RL.x.width < bigMstar) ∧ RL.x.width = Reference.referenceXWidth inst ∧
        L0.card = Reference.referenceXWidth inst + 8795 + regSize k.lay.cat

/-! ## Leaf scopes and the run layout -/

/-! ## The semiclassical assembly -/

/-- **The semiclassical J5 kick board peak** from the round and setup nodes. -/
theorem j5_semiclassical_peak_ofTq (hR : round_StmtTq t) (hS : setupSC_StmtTq t) (P : ShorLoweringPolicy) :
    J5TreeSemiclassicalKickPeak2048Stmt P t := by
  intro hAdm hNeg l f p hLF hW4 hW64 inst hN
  dsimp only
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨-, -, hcatW, hcarW⟩ := j5Run_lay (leafScopes l) p
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048) f hσ hf hW4 .gadget
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hcard, hx0, hd0⟩ := hS P hAdm (leafScopes l) p hW4 hW64 inst hN
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048 with hRL
  set c := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048 with hc
  set L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪
    regQubitSet (j5Run (leafScopes l) p RL).lay.cat with hL0
  have hctx : J5Ctx P (leafScopes l) p RL f c L0 :=
    J5Ctx.mk' hAdm hσ hf hW4 hmul ht Finset.subset_union_right hcar hd hw hs
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    Shor.AF.Quotient.PQ5.sf_C2_N11bT P t (leafScopes l) p inst Reference.m2048 .gadget hd0
  have hcL : c ∈ L0 := hctx.mul.ctrl_mem
  have hE : ∀ j, kW P.negation (U j) L0 L0 (L0.card + max 3 (2 + carW f p.W)) ∧
      L0.card + max 3 (2 + carW f p.W) ≤ peak (scratchFor P.negation) (U j) true L0 := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    rw [hUj]
    have := hR P (leafScopes l) p RL f c L0 hctx _ _ _ _ hj
    rw [hNeg, step3Peak_oneQubit, hcarW] at this
    rw [hNeg]
    exact this
  have hqI : kW P.negation I L0 L0 L0.card := by
    rw [hI]
    have hqL : q ∈ L0 := hctx.mul.data_active_live (by simp only [regQubitSet, List.mem_toFinset]; exact hq)
    exact ⟨by simp [after, LowGate.usedQubits, hqL], by simp [peak, LowGate.usedQubits, hqL]⟩
  have hup := kW_rounds P.negation I Z _ U c L0 (max 3 (2 + carW f p.W)) (regSize RL.x.active) hcL hZ rfl hqI
    (fun j => (hE j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ U c L0 (regSize RL.x.active) hcL hZ rfl hqI.1
    (fun j => (hE j).1.1) 0 hx0
  unfold MLowGate.peakQubitsFor
  rw [hM, ← hcatW, ← hcard]
  exact le_antisymm hup.2 (le_trans (hE 0).2 hdn)

end Shor.AF.SF17p



-- ===== KickBoardHand.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_LW_mono sf_LWEq.toLW)

end Shor.AF.SF17p


-- ===== KickBoardRound.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4c sf_C2_N4d sf_C2_N4e sf_C2_N7c sf_LW_mono sf_LWEq.toLW
  sf8_seq3 sf8_adj sf8_IQFT sf8_Hreg_LW sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq
  sf8_macro_qft sf8_plainQFT sf8_strip_LW)

section Round

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout} {f : Form}
  {c : ℕ} {L : Finset ℕ}

/-- A QFT on the J5 run: kicked (`qft_StmtTq t`) or plain (`+2`), at most `2 + carries`. -/
theorem rd_qftTq (hq : qft_StmtTq t) (C : J5Ctx P σ p RL f c L) (r : ExtReg)
    (h : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r))
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (j5Run σ p RL).lay.car))
    (hw : r.width < bigMstar) :
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) h) L
      (2 + (j5Run σ p RL).lay.car.width) := by
  cases hc : (j5Classifier RL).qft r with
  | none =>
    simp only [lowerGateK, hc]
    exact sf_LW_mono (Shor.AF.Quotient.PQ5.sf8_plainQFTT P t C.adm r h L hr hres) (by omega)
  | some s =>
    simp only [lowerGateK, hc]
    obtain ⟨w, a, pk⟩ := hq P C.adm (j5Run σ p RL) s f (C.form s) rfl C.nb3 C.fits r h L hr hres C.cat_sub hcar hw
    refine ⟨w, a, ?_⟩
    rw [pk]; split <;> omega

/-- A macro site on the J5 run: kicked (`site_Stmt`) or the plain strip (`+0`), at most `carries`. -/
theorem rd_siteTq (hs : site_Stmt) (C : J5Ctx P σ p RL f c L) (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate)
    (hG : macroArgs? G = some (ctrl, φ, x, z)) (h : (ofTreeShaved P t).GateWorkspaceOK G)
    (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L) (hc : ∀ c', ctrl = some c' → c' ∈ L)
    (hB : x.width < bigMstar ∧ z.width < bigMstar) :
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) G h) L
      (j5Run σ p RL).lay.car.width := by
  cases G with
  | seq U V =>
    cases hcs : (j5Classifier RL).site ctrl x z with
    | none =>
      simp only [lowerGateK, hG, hcs]
      exact sf_LW_mono (Shor.AF.Quotient.PQ5.sf8_strip_LWT P t P.negation ctrl φ x z L hx hz hc) (Nat.zero_le _)
    | some s =>
      simp only [lowerGateK, hG, hcs]
      exact hs P C.adm t (ofTreeShaved P t) (j5Run σ p RL) s f (C.form s) rfl C.nb3 C.fits C.hosted ctrl φ x z L
        hx hz (fun c' h' => ⟨hc c' h', C.t_mem⟩) C.cat_sub C.carL (fun _ => hB)
  | _ => simp [macroArgs?] at hG

theorem rd_seqTq (A B : Gate) (h : (ofTreeShaved P t).GateWorkspaceOK (Gate.seq A B))
    (hn : macroArgs? (Gate.seq A B) = none) :
    lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) (Gate.seq A B) h =
      LowGate.seq (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) A h.1)
        (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) B h.2) := by
  simp only [lowerGateK, hn]

/-- Steps 1, 2 and 5. -/
theorem rd_steps125Tq (hs : site_Stmt) (hq : qft_StmtTq t) (C : J5Ctx P σ p RL f c L)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L (2 + (j5Run σ p RL).lay.car.width) ∧
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2) L (2 + (j5Run σ p RL).lay.car.width) ∧
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L (2 + (j5Run σ p RL).lay.car.width) := by
  have hM := C.mul
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hM.ctrl_mem
  have hwW : RL.work.active.width < bigMstar := C.workW.2
  have hdW : (RL.data.grow 1).active.width < bigMstar := C.dataW
  refine ⟨?_, ?_, ?_⟩
  · rw [show lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.H_reg RL.work.active)
        (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
          hmod.step1Workspace)
        (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
      hM.work_live h1.1
    have f2 := rd_siteTq t hs C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h1.2.1
      hM.data_active_live hM.work_live hcL ⟨C.dataActW, hwW⟩
    have f3 := rd_qftTq t hq C hmod.step1Workspace.zExt h1.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := rd_qftTq t hq C hmod.step2Workspace.zExt h2.1 hM.data_live hM.data_res C.carD hdW
    have f2 := rd_siteTq t hs C none _ RL.work.active (RL.data.grow 1).active _ (sf8_macro_u _ _ _ _) h2.2.1
      hM.work_live hM.data_live (fun c' hc' => by cases hc') ⟨hwW, hdW⟩
    have f3 := rd_qftTq t hq C hmod.step2Workspace.zExt h2.2.2 hM.data_live hM.data_res C.carD hdW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5 = _ from
      sf8_adj P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5]
    apply sf_C2_N4d
    rw [show lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        _ _ _ h5 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
      hM.work_live h5.1
    have f2 := rd_siteTq t hs C (some c) _ (RL.data.grow 1).active RL.work.active _ (sf8_macro_c _ _ _ _ _) h5.2.1
      hM.data_live hM.work_live hcL ⟨hdW, hwW⟩
    have f3 := rd_qftTq t hq C hmod.step5Workspace.zExt h5.2.2 hM.work_live hM.work_res C.carW hwW
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- Step 1 reaches `2 + carries` (its inverse work QFT is kicked: every scope is). -/
theorem rd_step1_lbTq (hs : site_Stmt) (hq : qft_StmtTq t) (C : J5Ctx P σ p RL f c L)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + (2 + (j5Run σ p RL).lay.car.width) ≤ peak (scratchFor P.negation)
      (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hM := C.mul
  rw [show lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) P.negation RL.work.active L
    hM.work_live h1.1
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hqc : (j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [j5Classifier, e1]
  have hQ : lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hmod.step1Workspace.zExt) h1.2.2 =
      lowerQFTK P t (ofTreeShaved P t) (j5Run σ p RL) .qftWork hmod.step1Workspace.zExt h1.2.2 := by
    simp only [lowerGateK, hqc]
  obtain ⟨w6, a6, p6⟩ := hq P C.adm (j5Run σ p RL) .qftWork f (C.form _) rfl C.nb3 C.fits
    hmod.step1Workspace.zExt h1.2.2 L hM.work_live hM.work_res C.cat_sub C.carW C.workW.2
  have hw2 : 2 ≤ hmod.step1Workspace.zExt.width := C.workW.1
  rw [ite_eq_left hw2] at p6
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) w6 a6
  have f2a := (rd_siteTq t hs C (some c) _ RL.data.active RL.work.active _ (sf8_macro_c _ _ _ _ _) h1.2.1
    hM.data_active_live hM.work_live (fun c' hc' => by cases hc'; exact hM.ctrl_mem) ⟨C.dataActW, C.workW.2⟩).2.1
  rw [sf8_IQFT, hQ]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2a]
  simp only [QubitCount.peak, Bool.not_true, hbk, p6]
  exact le_refl _

/-- Step 4 from the Step-3 live set (the scratch's first reserve qubit live): ends at `L`. -/
theorem rd_step4Tq (hs : site_Stmt) (hq : qft_StmtTq t) (hqp : qftPre_StmtTq t) (hd : diff_StmtTq) (C : J5Ctx P σ p RL f c L)
    (N : ℕ) (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (h : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)) :
    kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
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
  have h' : (ofTreeShaved P t).GateWorkspaceOK
      (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) := e4 ▸ h
  have eG : lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) h =
      lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) h' := rfl
  rw [eG]
  have n1 : macroArgs? (Gate.seq Gm (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag)
      (Gate.seq (Gate.adj Gd) (Gate.adj Gm))))) = none := rfl
  have n2 : macroArgs? (Gate.seq Gd (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm)))) = none := by
    simp [hGd, cmpLtNWDifference, macroArgs?]
  have n3 : macroArgs? (Gate.seq (Gate.CNOT sq RL.flag) (Gate.seq (Gate.adj Gd) (Gate.adj Gm))) = none := rfl
  have n4 : macroArgs? (Gate.seq (Gate.adj Gd) (Gate.adj Gm)) = none := rfl
  rw [rd_seqTq t _ _ h' n1, rd_seqTq t _ _ h'.2 n2, rd_seqTq t _ _ h'.2.2 n3, rd_seqTq t _ _ h'.2.2.2 n4]
  -- the multiplication `mul`, from `L` and from the Step-3 set
  have hMul : ∀ hm : (ofTreeShaved P t).GateWorkspaceOK Gm,
      lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) Gm hm =
        LowGate.seq (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
            (Gate.QFT hs4.mulWorkspace.zExt) hm.1)
          (LowGate.seq (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
              (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace) hm.2.1)
            (LowGate.adj (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
              (Gate.QFT hs4.mulWorkspace.zExt) hm.2.2))) := fun hm =>
    sf8_seq3 P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) _ _ _ hm (sf8_macro_qft _ _)
      (sf8_macro_useq _ _ _ _ _)
  have fS : ∀ hm, sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.PhaseProdUsing φ RL.work.active RL.scratch.active hs4.mulWorkspace) hm) L (j5Run σ p RL).lay.car.width :=
    fun hm => rd_siteTq t hs C none _ RL.work.active RL.scratch.active _ (sf8_macro_u _ _ _ _) hm hM.work_live
      hM.scratch_live (fun c' hc' => by cases hc') ⟨C.workW.2, C.scrW.2⟩
  have fQ : ∀ hm, sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT hs4.mulWorkspace.zExt) hm) L (2 + (j5Run σ p RL).lay.car.width) :=
    fun hm => rd_qftTq t hq C _ hm hzA hzR hzC hzW
  have fMulL : ∀ hm, sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      Gm hm) L (2 + (j5Run σ p RL).lay.car.width) := by
    intro hm
    rw [hMul hm]
    exact sf_LW_mono (sf_C2_N4a (fQ _) (sf_C2_N4a (fS _) (sf_C2_N4d (fQ _)))) (by omega)
  -- the first QFT from the Step-3 set
  have fQpre : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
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
  have fMul : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) Gm h'.1)
      (L ∪ allocBits RL.scratch 1) L (L.card + (2 + (j5Run σ p RL).lay.car.width)) := by
    rw [hMul h'.1]
    have := kW_seq fQpre (kW_of_LW (sf_C2_N4a (fS h'.1.2.1) (sf_C2_N4d (fQ h'.1.2.2))))
    exact kW_mono this (by simp only [max_le_iff]; omega)
  -- the difference block, its inverse, the CNOT, the inverse multiplication
  have hdif := hd P C.adm t (j5Run σ p RL) 1 (j5Classifier RL) (RL.data.grow 1) RL.work RL.scratch
    hs4.data_can_grow L hM.data_live hM.scratch_live hM.data_res
  have fD : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) Gd h'.2.1) L L
      (L.card + (1 + negationScratch P.negation RL.scratch.width)) :=
    ⟨(hdif true h'.2.1).1, (hdif true h'.2.1).2.le⟩
  have fDa : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.adj Gd) h'.2.2.2.1) L L (L.card + (1 + negationScratch P.negation RL.scratch.width)) := by
    rw [sf8_adj]
    exact ⟨by simpa [QubitCount.after] using (hdif false h'.2.2.2.1).1,
      by simpa [QubitCount.peak] using (hdif false h'.2.2.2.1).2.le⟩
  have fX : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.CNOT sq RL.flag) h'.2.2.1) L L L.card := by
    have e : lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CNOT sq RL.flag) h'.2.2.1 = LowGate.CNOT sq RL.flag := rfl
    rw [e]
    have hu : (LowGate.CNOT sq RL.flag).usedQubits ⊆ L := by
      simp only [LowGate.usedQubits, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hM.scratch_live (rd_sign_mem hs4 _), hM.flag_mem⟩
    have := kW_of_LW (rd_prim (m := P.negation) (L := L) _ rfl hu 0)
    simpa using this
  have fMa : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.adj Gm) h'.2.2.2.2) L L (L.card + (2 + (j5Run σ p RL).lay.car.width)) := by
    rw [sf8_adj]
    exact kW_of_LW (sf_C2_N4d (fMulL _))
  have := kW_seq fMul (kW_seq fD (kW_seq fX (kW_seq fDa fMa)))
  exact kW_mono this (by simp only [max_le_iff]; omega)

end Round

/-- **round**, from the walk nodes. -/
theorem round_ofTq (hs : site_Stmt) (hq : qft_StmtTq t) (hqp : qftPre_StmtTq t) (h3 : step3_StmtTq) (hd : diff_StmtTq) :
    round_StmtTq t := by
  intro P σ p RL f c L C a N hw hs4 h
  have e := sf_C2_N7c P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) a N c RL.data RL.work
    RL.scratch RL.flag hw hs4 h
  rw [e]
  obtain ⟨f1, f2, f5⟩ := rd_steps125Tq t hs hq C hw a N (_root_.Shor.step5Constant a N) h.1 h.2.1 h.2.2.2.2
  obtain ⟨a3, p3⟩ := h3 P C.adm t (j5Run σ p RL) 1 (j5Classifier RL) N RL.data RL.work RL.scratch RL.flag c L
    hs4 C.mul h.2.2.1
  have f4 := rd_step4Tq t hs hq hqp hd C N hs4 h.2.2.2.1
  have hneg : 1 + negationScratch P.negation RL.scratch.width ≤ step3Peak P.negation RL.scratch.width := by
    unfold step3Peak; omega
  have f3 : kW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (_root_.Shor.step3 N (RL.data.grow 1) RL.scratch RL.flag) h.2.2.1) L (L ∪ allocBits RL.scratch 1)
      (L.card + step3Peak P.negation RL.scratch.width) := ⟨a3, p3.le⟩
  refine ⟨?_, ?_⟩
  · have := kW_seq (kW_of_LW f1) (kW_seq (kW_of_LW f2) (kW_seq f3 (kW_seq f4 (kW_of_LW f5))))
    exact kW_mono this (by simp only [max_le_iff]; omega)
  · rcases le_total (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width) with hl | hl
    · rw [max_eq_right hl]
      exact le_trans (rd_step1_lbTq t hs hq C hw a N h.1) (sf_C2_N4e P.negation _ _ L).1
    · rw [max_eq_left hl]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
      rw [f1.2.1]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
      rw [f2.2.1]
      refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).1
      rw [p3]

end Shor.AF.SF17p


-- ===== KickBoardQFT.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4b_eq sf_C2_N4c sf5_lowKOps_t)

section QFT

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun) (s : KScope)

end QFT

/-- **qft, any tree and lowerer** whose product plans lower to the middle and whose policy is admissible with `P`'s
negation (the policy board: `planIsMiddle_policy`). -/
theorem qft_genTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : LayoutFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    WellFormed (lowerQFTK P t Lw k s r h) true L ∧ after (lowerQFTK P t Lw k s r h) true L = L ∧
      peak (scratchFor P.negation) (lowerQFTK P t Lw k s r h) true L =
        L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw]
  obtain ⟨a, pk, w⟩ := QubitCount.PQ5.qftPeak_claimK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walk P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL r h L hr hres hcat hcar.symm
  rw [← hneg]
  exact ⟨w, a, pk⟩

/-- **qftPre, any tree and lowerer** (as `qft_genTq`). -/
theorem qftPre_genTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : LayoutFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ) (hw2 : 2 ≤ r.width)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    kW P.negation (lowerQFTK P t Lw k s r h) (L ∪ allocBits r 1) L (L.card + (2 + k.lay.car.width)) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw, PhaseProductLowerer.reserveQftPlan]
  have hpools := qftPools_subsetL Lw r
  have hneed : 1 ≤ (Lw.qftWorkspaceNeed r.width).1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hw2
    rw [hm]; simp [PhaseProductLowerer.qftWorkspaceNeed, qftWorkspaceNeedOf]
  have hfirst : firstOf (Lw.qftXWork r) = allocBits r 1 := by
    simp only [firstOf, PhaseProductLowerer.qftXWork, qftXWorkOf, allocBits, ExtReg.newBits, Reg.take,
      List.take_take, Nat.min_eq_left hneed]
  have hbR : allocBits r 1 ⊆ regQubitSet r.reserve := allocBits_subset_reserve r 1
  have hbL : _root_.Disjoint (allocBits r 1) L := Finset.disjoint_of_subset_left hbR hres.symm
  have hzb : _root_.Disjoint (allocBits r 1) (regQubitSet (Lw.qftZWork r)) := by
    rw [← hfirst, Finset.disjoint_left]
    intro q h1 h2
    simp only [firstOf, PhaseProductLowerer.qftXWork, qftXWorkOf, PhaseProductLowerer.qftZWork, qftZWorkOf,
      mem_regQubitSet, Reg.take, Reg.drop] at h1 h2
    have h1' : q ∈ (List.take (Lw.qftWorkspaceNeed r.width).1 r.reserve.qubits) := List.mem_of_mem_take h1
    exact List.disjoint_take_drop r.reserve.nodup le_rfl h1' (List.mem_of_mem_take h2)
  have hz : _root_.Disjoint (L ∪ allocBits r 1) (regQubitSet (Lw.qftZWork r)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hpools.2 hres, hzb⟩
  have hx : (L ∪ allocBits r 1) ∩ regQubitSet (Lw.qftXWork r) ⊆ firstOf (Lw.qftXWork r) := by
    rw [hfirst]
    intro q hq
    rw [Finset.mem_inter, Finset.mem_union] at hq
    rcases hq.1 with h' | h'
    · exact absurd (hpools.1 hq.2) (Finset.disjoint_left.mp hres h')
    · exact h'
  have hCx : _root_.Disjoint (regQubitSet k.lay.cat) (regQubitSet (Lw.qftXWork r)) :=
    Finset.disjoint_of_subset_left hcat (Finset.disjoint_of_subset_right hpools.1 hres)
  have hKs : _root_.Disjoint (regQubitSet k.lay.car)
      (L ∪ allocBits r 1 ∪ regQubitSet (Lw.qftXWork r) ∪ regQubitSet (Lw.qftZWork r)) := by
    refine Finset.disjoint_of_subset_right ?_ hcar.symm
    intro q hq
    simp only [Finset.mem_union] at hq ⊢
    rcases hq with ((h' | h') | h') | h'
    · exact Or.inl h'
    · exact Or.inr (hbR h')
    · exact Or.inr (hpools.1 h')
    · exact Or.inr (hpools.2 h')
  obtain ⟨a, pk, -⟩ := QubitCount.PQ5.qftPlan_walkK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walk P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL _ _ r.active h.explicitWorkspace (L ∪ allocBits r 1)
    (hr.trans Finset.subset_union_left) hz hx (hcat.trans Finset.subset_union_left) hCx hKs
  have hw2' : 2 ≤ regSize r.active := hw2
  have hdiff : (L ∪ allocBits r 1) \ firstOf (Lw.qftXWork r) = L := by
    rw [hfirst]; exact Finset.union_sdiff_cancel_right hbL.symm
  rw [ite_eq_left hw2', hdiff] at a pk
  have pk' : peak (scratchFor P.negation) (lowerQFTPlanK (midCut P t Lw k s) (prodC P t Lw k s)
      (Lw.qftPlan r.active (Lw.qftXWork r) (Lw.qftZWork r)
        h.explicitWorkspace)) true (L ∪ allocBits r 1) =
      L.card + QubitCount.Rec.qftPeakOf (fun _ _ => k.lay.car.width) (regSize r.active) := by rw [← hneg]; exact pk
  refine ⟨a, ?_⟩
  rw [pk', QubitCount.PQ5.qftPeakOf_const, ite_eq_left hw2']

end Shor.AF.SF17p


-- ===== KickHybPeakSkel.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW)

include t in
/-- **hybCoreM.** One round of the measured hybrid in kick form (every scope in the form `f`, 2048-bit, any
multiplier coprime to `N`, the reference control), from the measured base plus the run's catalyst: returns it, peaks
`carries + 1` above it, and reaches that. -/
abbrev hybCoreM_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let ctrl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048
      let L0 := measuredBaseKTree P t inst Reference.m2048 ∪ regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat
      kW P.negation (afTreeCoreAtK P t σ p inst Reference.m2048 c ctrl) L0 L0
          (L0.card + ((treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1)) ∧
        L0.card + ((treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afTreeCoreAtK P t σ p inst Reference.m2048 c ctrl) true L0

include t in
/-- **hybCoreC.** One coherent step (every exponent qubit as control, any multiplier coprime to `N`) from the coherent
live set plus the run's catalyst: returns it and peaks at most `carries + 1` above it. -/
abbrev hybCoreC_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ (c : ℕ), Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x.active.qubits,
      let L0 := IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
        regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat
      kW P.negation (afTreeCoreAtK P t σ p inst Reference.m2048 c q) L0 L0
        (L0.card + ((treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1))

end Shor.AF.SF17p


-- ===== KickHybPeakHand.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_LW_mono sf_LWEq.toLW)

end Shor.AF.SF17p


-- ===== KickBoardK2S.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

theorem k2_step3_KTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (N : ℕ) (D S : ExtReg) (flag : ℕ)
    (h : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step3 N (D.grow 1) S flag)) :
    lowerGateK P t (ofTreeShaved P t) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h =
      (ofTreeShaved P t).lowerGate (_root_.Shor.step3 N (D.grow 1) S flag) h := rfl

theorem k2_diff_KTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (D W S : ExtReg) (hcap : D.CanGrow 1)
    (h : (ofTreeShaved P t).GateWorkspaceOK (cmpLtNWDifference D W S hcap)) :
    lowerGateK P t (ofTreeShaved P t) k rho cls (cmpLtNWDifference D W S hcap) h =
      (ofTreeShaved P t).lowerGate (cmpLtNWDifference D W S hcap) h := rfl

end Shor.AF.SF17p

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace LaneK

open KickForm KickLower KickCert KickBoards QubitCount PhaseProductLowerer SF17p

end LaneK
end AF
end Shor


-- ===== KickBoardK2J5.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16

/-- The kick lowering of `H_reg W` on live qubits: `+0`. -/
theorem k2_Hreg_kWTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (m : NegationMethod) (W : Reg) (L : Finset ℕ) (hW : ∀ q ∈ W.qubits, q ∈ L)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (H_reg W)) :
    kW m (lowerGateK P t (ofTreeShaved P t) k 1 cls (H_reg W) hws) L L L.card := by
  have key : ∀ (l : List ℕ) (acc : Gate)
      (hws : (ofTreeShaved P t).GateWorkspaceOK (l.foldl (fun acc q => Gate.H q ;; acc) acc)),
      (∀ q ∈ l, q ∈ L) → (∀ hws', kW m (lowerGateK P t (ofTreeShaved P t) k 1 cls acc hws') L L L.card) →
      kW m (lowerGateK P t (ofTreeShaved P t) k 1 cls (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws) L L
        L.card := by
    intro l
    induction l with
    | nil => intro acc hws _ h; exact h hws
    | cons q l ih =>
      intro acc hws hl h
      refine ih (Gate.H q ;; acc) hws (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) (fun hws' => ?_)
      have hm := sf_macro_none (Gate.H q) acc (by intro r n h; cases h)
      rw [sf16r2_lowerGateK_seqTq P t k 1 cls _ _ hws' hm]
      have h1 : kW m (lowerGateK P t (ofTreeShaved P t) k 1 cls (Gate.H q) hws'.1) L L L.card := by
        have hH := (Hybrid.WalkFact.H m (hl q List.mem_cons_self)) true
        exact ⟨hH.1, hH.2.1.le⟩
      have := kW_seq h1 (h hws'.2)
      rwa [max_self] at this
  exact key (regQubits W) Gate.id hws hW (fun _ => k2_kW_id m L L.card le_rfl)

/-- The kick lowering of `initY1 W` on live qubits: `+0`. -/
theorem k2_initY1_kWTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (m : NegationMethod) (W : Reg) (L : Finset ℕ) (hW : ∀ q ∈ W.qubits, q ∈ L)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (initY1 W)) :
    kW m (lowerGateK P t (ofTreeShaved P t) k 1 cls (initY1 W) hws) L L L.card := by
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
theorem k2_modExp_kWTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (m : NegationMethod) (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (L : Finset ℕ) (B : ℕ)
    (hB : L.card ≤ B) (X : List ℕ)
    (hcore : ∀ c ∈ X, ∀ (a' : ℕ)
      (h : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore a' N c RL.data RL.work RL.scratch RL.flag hw hs4)),
      kW m (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore a' N c RL.data RL.work RL.scratch RL.flag hw hs4) h) L L B) :
    ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ X) →
    ∀ hws : (ofTreeShaved P t).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l),
      kW m (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws) L L B := by
  intro l
  induction l with
  | nil => intro e _ hws; exact k2_kW_id m L B hB
  | cons q l ih =>
    intro e hq hws
    have hne : ∀ r n, CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ≠
        Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
    have hm := sf_macro_none _ (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hne
    show kW m (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL)
      (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
        modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws) L L B
    rw [sf16r2_lowerGateK_seqTq P t (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws hm]
    have h1 := hcore q (hq q List.mem_cons_self) _ hws.1
    have h2 := ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2
    have := kW_seq h1 h2
    rwa [max_self] at this

end Shor.AF.SF17p

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace LaneK

open KickForm KickLower KickCert KickBoards QubitCount PhaseProductLowerer SF17p SF16
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

/-- `thm:j5co`. -/
theorem j5_coherent_peakTq (h_round : SF17p.round_StmtTq t) (h_qft : SF17p.qft_StmtTq t) (h_setupCoh : SF17p.setupCoh_StmtTq t)
    (P : ShorLoweringPolicy) :
    KickCert.J5TreeCoherentKickPeak2048Stmt P t := by
  intro hAdm hNeg l f p hLF hW4 hW64 inst hN h hws
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  set RL := ReferenceAF.allocateLayout (ofTreeShaved P t) inst Reference.m2048 with hRL
  obtain ⟨hfit, -, hcatW, hcarW⟩ := j5Run_lay (leafScopes l) p RL f hσ hf hW4 .gadget
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hxL, hxres, hxw, hxW, hcard⟩ :=
    h_setupCoh P hAdm (leafScopes l) p hW4 hW64 inst hN
  set k := j5Run (leafScopes l) p RL with hk
  set L0 := ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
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
  have hlay := ReferenceAF.layoutOK (ofTreeShaved P t) inst Reference.m2048
  have hround : ∀ c ∈ RL.x.active.qubits, ∀ (a' : ℕ)
      (h' : (ofTreeShaved P t).GateWorkspaceOK
        (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)),
      kW P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
          (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) h') L0 L0 (L0.card + E) ∧
        L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
          (CmodMulInPlaceCore a' inst.N c RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) h') true L0 := by
    intro c hc a' h'
    have := h_round P (leafScopes l) p RL f c L0 (hctx c hc) a' inst.N h.modMul h.step4Workspace h'
    have h3 : step3Peak P.negation RL.scratch.width = 3 := by rw [hNeg]; rfl
    rw [h3, hcarW] at this
    exact this
  -- the gate, part by part
  have hws' : (ofTreeShaved P t).GateWorkspaceOK ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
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
  have eG : j5TreeCoherentK P t (leafScopes l) p h hws =
      (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (H_reg RL.x.active) hws'.1 ;;
        (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (initY1 RL.data.active) hws'.2.1 ;;
          (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
            (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
            lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2))) := by
    show lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;;
      ((modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) ;; (IQFT RL.x)))) hws' = _
    rw [sf16r2_lowerGateK_seqTq _ _ _ _ _ _ _ hws' hm1, sf16r2_lowerGateK_seqTq _ _ _ _ _ _ _ hws'.2 hm2,
      sf16r2_lowerGateK_seqTq _ _ _ _ _ _ _ hws'.2.2 hm3]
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
  have fH := k2_Hreg_kWTq P t k (j5Classifier RL) P.negation RL.x.active L0 hxq hws'.1
  have fI := k2_initY1_kWTq P t k (j5Classifier RL) P.negation RL.data.active L0 hyq hws'.2.1
  have fM : kW P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1) L0 L0
      (L0.card + E) :=
    k2_modExp_kWTq t P (leafScopes l) p RL P.negation inst.a inst.N h.modMul h.step4Workspace L0 (L0.card + E) (by omega)
      RL.x.active.qubits (fun c hc a' h' => (hround c hc a' h').1) RL.x.active.qubits 0 (fun _ h => h) hws'.2.2.1
  obtain ⟨s, hsx⟩ := k2_cls_qft_x RL
  have hQws : (ofTreeShaved P t).QFTReserveOK RL.x := hws'.2.2.2
  have eQ : lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2 =
      LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k s RL.x hQws) := by
    simp only [IQFT, lowerGateK, hsx]
  have hQ := h_qft P hAdm k s f (hσ s) rfl hf hfit RL.x hQws L0 hxL hxres hcatL hcarQ hxw.2
  have hx2 : 2 ≤ RL.x.width := hxw.1
  simp only [hx2, ↓reduceIte, hcarW] at hQ
  obtain ⟨hQw, hQa, hQp⟩ := hQ
  obtain ⟨hQa', hQp'⟩ := QubitCount.backward_of_forward (anc := scratchFor P.negation) hQw hQa
  have fQ : kW P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)
      L0 L0 (L0.card + (2 + carW f p.W)) := by
    rw [eQ]
    exact ⟨by simpa [QubitCount.after] using hQa', by simpa [QubitCount.peak, hQp'] using hQp.le⟩
  have hall := kW_seq fH (kW_seq fI (kW_seq fM fQ))
  -- the lower bound: the first multiplication
  obtain ⟨c0, rest, hx0⟩ : ∃ c0 rest, RL.x.active.qubits = c0 :: rest := by
    cases hl : RL.x.active.qubits with
    | nil => rw [hl] at hxlen; simp at hxlen
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hlbM : L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P t (ofTreeShaved P t) k 1
      (j5Classifier RL) (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace)
      hws'.2.2.1) true L0 := by
    have hws0 : (ofTreeShaved P t).GateWorkspaceOK
        (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0 (c0 :: rest)) := by
      have := hws'.2.2.1
      unfold modExpApproxValid at this
      rw [hx0] at this
      exact this
    have e0 : lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
        (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 =
        lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
          (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace 0 (c0 :: rest)) hws0 := by
      unfold modExpApproxValid
      congr 1
      rw [hx0]
    rw [e0]
    have hne : ∀ r n, CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag
        h.modMul h.step4Workspace ≠ Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
    have hm := sf_macro_none _
      (modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1) rest) hne
    show L0.card + E ≤ peak (scratchFor P.negation) (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (CmodMulInPlaceCore ((inst.a ^ 2 ^ 0) % inst.N) inst.N c0 RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace ;;
        modExpApproxStepsValid inst.a inst.N RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace (0 + 1) rest) hws0) true L0
    rw [sf16r2_lowerGateK_seqTq _ _ _ _ _ _ _ hws0 hm]
    exact le_trans (hround c0 (by rw [hx0]; exact List.mem_cons_self) _ hws0.1).2 (sf_C2_N4e _ _ _ _).1
  have hcard' : L0.card = Reference.referenceXWidth inst + 8795 + catW f p.W := by rw [hcard, hcatW]
  show LowGate.peakQubitsFor P.negation (j5TreeCoherentK P t (leafScopes l) p h hws) L0 = _
  unfold LowGate.peakQubitsFor
  rw [eG]
  apply le_antisymm
  · refine hall.2.trans ?_
    rw [hcard']; omega
  · have l3 := (sf_C2_N4e P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1)
      (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0).1
    have l2 := (sf_C2_N4e P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (initY1 RL.data.active) hws'.2.1) (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
      lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) L0).2
    have l1 := (sf_C2_N4e P.negation (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (H_reg RL.x.active) hws'.1) (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (initY1 RL.data.active) hws'.2.1 ;; (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL)
      (modExpApproxValid inst.a inst.N RL.x.active RL.data RL.work RL.scratch RL.flag h.modMul h.step4Workspace) hws'.2.2.1 ;;
      lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2)) L0).2
    rw [fH.1] at l1
    rw [fI.1] at l2
    rw [hcard'] at hlbM
    omega

end LaneK
end AF
end Shor


-- ===== KickBoardK2Hyb.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid

/-- The hybrid run's catalyst and carries have the leaf form's widths. -/
theorem k2_hybRun_layTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW : 4 ≤ p.W) (mode : KMode) :
    regSize (treeHybridRun P t σ p inst m mode).lay.cat = catW f p.W ∧
      (treeHybridRun P t σ p inst m mode).lay.car.width = carW f p.W := by
  obtain ⟨-, -, h1, h2⟩ := j5Run_lay σ p
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) f hσ hf hW mode
  exact ⟨h1, h2⟩

/-- Every qubit of the printed measured base lies below the reference layout's top. -/
theorem k2_measuredBaseK_ltTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ measuredBaseKTree P t inst m,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
  intro q hq
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  set ctx := refContextL (ofTreeShaved P t) inst m 1
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m) with hctx
  have hq' : q ∈ hybridBase ctx := hq
  apply SF16.sf_layoutTop_gt RL q
  rcases mem_hybridBase.1 hq' with h | h | h | h | h | h
  · left
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m
    show q ∈ RL.x.active.qubits ++ RL.x.reserve.qubits
    rw [h]
    exact List.mem_append_left _ (hx ▸ List.mem_cons_self ..)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inl (List.mem_append_right _ (h ▸ dataTop_mem ctx)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_right _ (h ▸ step4Helper_mem ctx))))


/-- Every qubit of the printed coherent live set lies below the reference layout's top. -/
theorem k2_coherentLive_ltTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst m,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
  intro q hq
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m with hRL
  set ctx := refContextL (ofTreeShaved P t) inst m 1 (RL.x.active.qubits.headD 0) with hctx
  apply SF16.sf_layoutTop_gt RL q
  unfold IR.HRSHybrid.ShaveCert.coherentLiveAtTree at hq
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, QubitCount.mem_regQubitSet] at hq
  rcases hq with ((h | h) | h) | h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (List.mem_append_right _ (h ▸ dataTop_mem ctx)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_right _ (h ▸ step4Helper_mem ctx))))

end Shor.AF.SF17p

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace LaneK

open KickForm KickLower KickCert KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid SF17p
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

/-- `thm:hm`. -/
theorem hybrid_measured_peakTq (h_hybCoreM : SF17p.hybCoreM_StmtTq t) (P : ShorLoweringPolicy) :
    KickCert.TreeHybridMeasuredKickPeak2048Stmt P t := by
  intro hP l f p hLF hW4 hW64 inst hN
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨hcatW, hcarW⟩ := k2_hybRun_layTq t P (leafScopes l) p inst Reference.m2048 f hσ hf hW4 .gadget
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048 with hRL
  set k := treeHybridRun P t (leafScopes l) p inst Reference.m2048 with hk
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048 with hctrl
  set ctx := refContextL (ofTreeShaved P t) inst Reference.m2048 1 ctrl with hctx
  set L0 := measuredBaseKTree P t inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hbase : measuredBaseKTree P t inst Reference.m2048 = hybridBase ctx := rfl
  have hcatTop : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q := fun q hq =>
    SF16.lk_hybrid_hB P (leafScopes l) p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr ((QubitCount.mem_regQubitSet).1 hq))))
  have hdisj : _root_.Disjoint (measuredBaseKTree P t inst Reference.m2048) (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 : q < layoutTop RL := k2_measuredBaseK_ltTq t P inst Reference.m2048 q hq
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
      Readout.MFact P (.unitary (afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048
        (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl .gadget)) L0 L0
        (L0.card + (carW f p.W + 1)) := by
    intro j _
    obtain ⟨⟨ha, hp⟩, hlb⟩ := h_hybCoreM P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN _
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
    rw [hcarW] at hp hlb
    exact ⟨ha, le_antisymm hp hlb⟩
  have hM := Hybrid.measuredCircuit_fact (P := P) RL.data.active _ hyL hctrlL _ hU
  have hx0 : Reference.referenceXWidth inst ≠ 0 := by
    have := PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P t) inst Reference.m2048
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width] at this
    exact Nat.pos_iff_ne_zero.1 this
  have hpk := hM.2
  have e : (if Reference.referenceXWidth inst = 0 then 0 else carW f p.W + 1) = carW f p.W + 1 := by simp [hx0]
  rw [e, hcard] at hpk
  show MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P t (leafScopes l) p inst Reference.m2048) L0 = _
  rw [show afTreeMeasuredHybridK P t (leafScopes l) p inst Reference.m2048 = measuredCircuit RL.data.active
      (fun j => afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048
        (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl .gadget) ctrl
      (Reference.referenceXWidth inst) from rfl, hpk]
  omega

/-- `thm:hc`. -/
theorem hybrid_coherent_peakTq (h_hybCoreC : SF17p.hybCoreC_StmtTq t) (h_qft : SF17p.qft_StmtTq t) (P : ShorLoweringPolicy) :
    KickCert.TreeHybridCoherentKickPeak2048Stmt P t := by
  intro hP l f p hLF hW4 hW64 inst hN hodd hq
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨hcatW, hcarW⟩ := k2_hybRun_layTq t P (leafScopes l) p inst Reference.m2048 f hσ hf hW4 .gadget
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048 with hRL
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
  have fH := k2_kW_of_walk (Hybrid.retainedHadamards_fact P.negation hxq)
  have fI : kW P.negation (initY1Low RL.data.active) L0 L0 (L0.card + 0) := by
    unfold initY1Low
    split
    · exact k2_kW_of_walk Hybrid.WalkFact.id
    · rename_i q rest hy
      exact k2_kW_of_walk (Hybrid.WalkFact.X P.negation (hyq q (by rw [hy]; exact List.mem_cons_self)))
  have fM := k2_lowSteps_kW (m := P.negation)
    (fun e q => afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q .gadget) L0
    (L0.card + (carW f p.W + 1)) (by omega) RL.x.active.qubits 0 (fun e c hc => by
      have := h_hybCoreC P hP (leafScopes l) p f hσ hf hW4 hW64 inst hN (inst.a ^ (2 ^ e) % inst.N)
        (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime (2 ^ e)) c hc
      rw [hcarW] at this
      exact this)
  have hall := kW_seq fH (kW_seq fI (kW_seq fM fQ))
  have e : afTreeCoherentHybridK P t (leafScopes l) p inst Reference.m2048 hq =
      LowGate.seq (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
        (LowGate.seq (lowSteps (fun e q => afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048
          (inst.a ^ (2 ^ e) % inst.N) q .gadget) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)))) := rfl
  show LowGate.peakQubitsFor P.negation (afTreeCoherentHybridK P t (leafScopes l) p inst Reference.m2048 hq) L0 = _
  unfold LowGate.peakQubitsFor
  rw [e]
  apply le_antisymm
  · refine hall.2.trans ?_
    rw [hcard]; omega
  · have l3 := (sf_C2_N4e P.negation (lowSteps (fun e q => afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048
          (inst.a ^ (2 ^ e) % inst.N) q .gadget) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)) L0).2
    have l2 := (sf_C2_N4e P.negation (initY1Low RL.data.active) (LowGate.seq (lowSteps (fun e q => afTreeCoreAtK P t
          (leafScopes l) p inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q .gadget) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq))) L0).2
    have l1 := (sf_C2_N4e P.negation (hRegLow RL.x.active) (LowGate.seq (initY1Low RL.data.active)
          (LowGate.seq (lowSteps (fun e q => afTreeCoreAtK P t (leafScopes l) p inst Reference.m2048
          (inst.a ^ (2 ^ e) % inst.N) q .gadget) 0 RL.x.active.qubits)
          (LowGate.adj (lowerQFTK P t (ofTreeShaved P t) k .qftExponent RL.x hq)))) L0).2
    have hA1 : QubitCount.after (hRegLow RL.x.active) true L0 = L0 := fH.1
    have hA2 : QubitCount.after (initY1Low RL.data.active) true L0 = L0 := fI.1
    rw [hA1] at l1
    rw [hA2] at l2
    rw [fM.1, hQpk] at l3
    rw [hcard] at l3
    omega

end LaneK
end AF
end Shor

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

section tree

variable (t : ShorLoweringTree)

/-- The tree lowerer's plan is a middle (lane Q's `hmidT`). -/
theorem planIsMiddle_tree (P : ShorLoweringPolicy) : PlanIsMiddle (ofTreeShaved P t) :=
  fun hS hC => Shor.AF.Quotient.PQ5.hmidT P t hS hC

/-- The tree's kicked QFT walk: lane K's `qft_gen` at the tree lowerer. -/
theorem qft_proofTq : qft_StmtTq t :=
  fun P hAdm k s f hσ hmode hf hfit r h L hr hres hcat hcar hw =>
    qft_gen P t (ofTreeShaved P t) (planIsMiddle_tree t P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hr hres hcat
      hcar hw

/-- The tree's kicked QFT walk with the first reserve qubit live: lane K's `qftPre_gen` at the tree lowerer. -/
theorem qftPre_proofTq : qftPre_StmtTq t :=
  fun P hAdm k s f hσ hmode hf hfit r h L hw2 hr hres hcat hcar hw =>
    qftPre_gen P t (ofTreeShaved P t) (planIsMiddle_tree t P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hw2 hr hres
      hcat hcar hw

/-- The tree's semiclassical setup is lane K's: the tree and policy lowerers allocate the same layout. -/
theorem setupSC_proofTq : setupSC_StmtTq t := setupSC_proof

/-- The tree's coherent setup is lane K's. -/
theorem setupCoh_proofTq : setupCoh_StmtTq t := setupCoh_proof

/-- Step 3 through the tree lowerer is K2's node (the printed Step 3 does not see the lowerer's plan). -/
theorem step3_proofTq : step3_StmtTq := LaneK.step3_proof

/-- The difference block through the tree lowerer is K2's node. -/
theorem diff_proofTq : diff_StmtTq := LaneK.diff_proof

/-- One multiplication on the tree's J5 run. -/
theorem round_proofTq : round_StmtTq t :=
  round_ofTq t site_proof (qft_proofTq t) (qftPre_proofTq t) step3_proofTq diff_proofTq

/-- At the kick tree `.bands`, the tree's hybrid core nodes are the policy board's (by definition), so one proof for
every tree also closes `hybCoreM_Stmt`. -/
theorem hybCoreM_of_tree (h : hybCoreM_StmtTq .bands) : hybCoreM_Stmt := h

/-- The same for the coherent core. -/
theorem hybCoreC_of_tree (h : hybCoreC_StmtTq .bands) : hybCoreC_Stmt := h

end tree

end Shor.AF.SF17p

namespace Shor.AF

open KickCert

/-- **The tree's semiclassical J5 kick board peak at 2048** (closed). -/
theorem j5_tree_semiclassical_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5TreeSemiclassicalKickPeak2048Stmt P t :=
  SF17p.j5_semiclassical_peak_ofTq t (SF17p.round_proofTq t) (SF17p.setupSC_proofTq t) P

/-- **The tree's coherent J5 kick board peak at 2048** (closed). -/
theorem j5_tree_coherent_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5TreeCoherentKickPeak2048Stmt P t :=
  LaneK.j5_coherent_peakTq t (SF17p.round_proofTq t) (SF17p.qft_proofTq t) (SF17p.setupCoh_proofTq t) P

/-- **The tree's measured hybrid kick board peak at 2048**, from the tree's measured core node. -/
theorem tree_hybrid_measured_kick_peak_of (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (h : SF17p.hybCoreM_StmtTq t) : TreeHybridMeasuredKickPeak2048Stmt P t :=
  LaneK.hybrid_measured_peakTq t h P

/-- **The tree's coherent hybrid kick board peak at 2048**, from the tree's coherent core node. -/
theorem tree_hybrid_coherent_kick_peak_of (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (h : SF17p.hybCoreC_StmtTq t) : TreeHybridCoherentKickPeak2048Stmt P t :=
  LaneK.hybrid_coherent_peakTq t h (SF17p.qft_proofTq t) P

end Shor.AF


-- ===== Final.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_C2_N4d sf_LW_mono sf_LWEq.toLW)

section Constructs
variable {m : NegationMethod} {L : Finset ℕ} {e : ℕ}

theorem sf_ofWFTq {g : LowGate} (h : Hybrid.WalkFact (scratchFor m) L g 0) : sf_LW m g L e :=
  ⟨(h true).2.2, (h true).1, by rw [(h true).2.1]; omega⟩

theorem sf_seqTq {a b : LowGate} (ha : sf_LW m a L e) (hb : sf_LW m b L e) : sf_LW m (a ;; b) L e := by
  have := sf_C2_N4a ha hb
  rwa [max_self] at this

theorem sf_seq3Tq {a b c : LowGate} (ha : sf_LW m a L e) (hb : sf_LW m b L e) (hc : sf_LW m c L e) :
    sf_LW m (a ;; b ;; c) L e := sf_seqTq ha (sf_seqTq hb hc)

theorem sf_load₂Tq {F : QFTSlot} {r : LowGate} {z : Reg} (hz : ∀ q ∈ z.qubits, q ∈ L)
    (hF : sf_LW m (F z) L e) (hr : sf_LW m r L e) : sf_LW m (load₂ F r z) L e := by
  unfold load₂
  exact sf_seq3Tq (sf_ofWFTq (retainedHadamards_fact m hz)) hr (sf_C2_N4d hF)

theorem sf_subtract₂Tq {F : QFTSlot} {r : LowGate} {z : Reg}
    (hF : sf_LW m (F z) L e) (hr : sf_LW m r L e) : sf_LW m (subtract₂ F r z) L e := by
  unfold subtract₂
  exact sf_seq3Tq hF hr (sf_C2_N4d hF)

theorem sf_fourierTranslateTq {F U : LowGate} (hF : sf_LW m F L e) (hU : sf_LW m U L e) :
    sf_LW m (fourierTranslate F U) L e := by
  unfold fourierTranslate; exact sf_seq3Tq hF hU (sf_C2_N4d hF)

theorem sf_computeCopyUncomputeTq {C Y : LowGate} (hC : sf_LW m C L e) (hY : sf_LW m Y L e) :
    sf_LW m (computeCopyUncompute C Y) L e := by
  unfold computeCopyUncompute; exact sf_seq3Tq hC hY (sf_C2_N4d hC)

theorem sf_splitActionsTq {F a b c : LowGate} (hF : sf_LW m F L e) (ha : sf_LW m a L e)
    (hb : sf_LW m b L e) (hc : sf_LW m c L e) : sf_LW m (splitActions F a b c) L e := by
  unfold splitActions
  exact sf_seqTq hF (sf_seqTq ha (sf_seqTq hb (sf_seqTq hc (sf_C2_N4d hF))))

theorem sf_fourierMulGTq {Fa F1 : LowGate} (ha : sf_LW m Fa L e) (h1 : sf_LW m F1 L e) :
    sf_LW m (fourierMulG Fa F1) L e := by
  unfold fourierMulG; exact sf_seqTq ha (sf_C2_N4d h1)

/-- A middle walks at the operand pair `(x, z)` for every angle. -/
def sf_SiteWTq (m : NegationMethod) (L : Finset ℕ) (e : ℕ) (M : Middle) (x z : Reg) : Prop :=
  ∀ θ, sf_LW m (M x z θ) L e

theorem sf_splitTransferWithHighGTq {M : Middle} {a : ℤ} {x high z : Reg} {Fz Fa F1 : LowGate}
    (hs1 : sf_SiteWTq m L e M high z) (hs : sf_SiteWTq m L e M x z)
    (hFz : sf_LW m Fz L e) (hFa : sf_LW m Fa L e) (hF1 : sf_LW m F1 L e) :
    sf_LW m (splitTransferWithHighG M a x high z Fz Fa F1) L e := by
  unfold splitTransferWithHighG
  split_ifs
  · unfold splitTransferG
    exact sf_splitActionsTq hFz (hs _) (sf_fourierMulGTq hFa hF1) (hs _)
  · unfold splitTransferRegionG
    exact sf_splitActionsTq hFz (sf_seqTq (hs1 _) (hs _)) (sf_fourierMulGTq hFa hF1) (hs _)

theorem sf_streamedComparatorGTq {M : Middle} {l : Hybrid.Layout} {N : ℕ} {Fz Fa F1 : LowGate}
    (hs1 : sf_SiteWTq m L e M l.highWork l.accum) (hs : sf_SiteWTq m L e M l.lowWork l.accum)
    (hFz : sf_LW m Fz L e) (hFa : sf_LW m Fa L e) (hF1 : sf_LW m F1 L e)
    (ht : l.top ∈ L) (hh : l.helper ∈ L) (hf : l.flag ∈ L) :
    sf_LW m (streamedComparatorG M l N Fz Fa F1) L e := by
  unfold streamedComparatorG streamBodyG
  have hm : sf_LW m (maskedCopy l) L e := sf_ofWFTq (maskedCopy_fact m l ht hh hf)
  exact sf_seqTq hm (sf_computeCopyUncomputeTq (sf_splitTransferWithHighGTq hs1 hs hFz hFa hF1) hm)

theorem sf_scaledTranslationGTq {M : Middle} {a : ℤ} {source accum : Reg} {F : LowGate}
    (hs : sf_SiteWTq m L e M source accum) (hF : sf_LW m F L e) :
    sf_LW m (scaledTranslationG M a source accum F) L e := by
  unfold scaledTranslationG; exact sf_fourierTranslateTq hF (hs _)

theorem sf_step3GTq {M : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Hybrid.Step3.Layout data helper flag) {N : ℕ} {Fw Fd : LowGate}
    (hs : sf_SiteWTq m L e M (qubitReg flag) data)
    (hFw : sf_LW m Fw L e) (hFd : sf_LW m Fd L e)
    (hh : helper ∈ L) (hf : flag ∈ L) (hw : regQubitSet (Step3.wide layout) ⊆ L) :
    sf_LW m (Step3.step3G M layout N Fw Fd) L e := by
  unfold Step3.step3G Step3.comparisonG constantTranslationG
  have hC : sf_LW m (LowGate.CNOT helper flag) L e := sf_ofWFTq (WalkFact.CNOT m hh hf)
  exact sf_seqTq (sf_seqTq (sf_seqTq hC (sf_computeCopyUncomputeTq
      (sf_fourierTranslateTq hFw (sf_ofWFTq (phaseGradient_fact m _ hw))) hC))
    (sf_ofWFTq (WalkFact.X m hf))) (sf_scaledTranslationGTq hs hFd)

theorem sf_coreForTq {S : SiteProvider} {ctx : ArithmeticAQFT.ArithmeticContext}
    {s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag}
    (hW : ∀ q ∈ ctx.work.active.qubits, q ∈ L)
    (hh3 : step3Helper ctx ∈ L) (hfl : ctx.flag ∈ L) (hwide : regQubitSet (Step3.wide s) ⊆ L)
    (htop : dataTop ctx ∈ L) (hh4 : step4Helper ctx ∈ L)
    (h1 : sf_LW m (S.qft1 ctx.work.active) L e) (hload : sf_LW m S.load L e)
    (h2 : sf_LW m (S.qft2 (ctx.data.grow 1).active) L e) (hsub : sf_LW m S.subtract L e)
    (hw : sf_LW m (S.cmpWide (Step3.wide s)) L e) (hc : sf_LW m (S.cmpCarry (ctx.data.grow 1).active) L e)
    (hs3 : sf_SiteWTq m L e S.site3 (qubitReg ctx.flag) (ctx.data.grow 1).active)
    (ha : sf_LW m (S.cmpAccum (coreLayout ctx).accum) L e)
    (hsc : sf_LW m (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) L e)
    (hlow : sf_LW m (S.cmpLow (coreLayout ctx).lowWork) L e)
    (hs4h : sf_SiteWTq m L e S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum)
    (hs4l : sf_SiteWTq m L e S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum)
    (h5 : sf_LW m (S.qft5 ctx.work.active) L e) (hunload : sf_LW m S.unload L e) :
    sf_LW m (S.coreFor ctx s) L e := by
  unfold SiteProvider.coreFor SiteProvider.stage3 SiteProvider.stage4
  refine sf_seqTq (sf_load₂Tq hW h1 hload) (sf_seqTq (sf_subtract₂Tq h2 hsub) (sf_seqTq ?_ (sf_seqTq ?_
    (sf_C2_N4d (sf_load₂Tq hW h5 hunload)))))
  · exact sf_step3GTq s hs3 hw hc hh3 hfl hwide
  · exact sf_streamedComparatorGTq hs4h hs4l ha hsc hlow htop hh4 hfl

end Constructs

-- The `2 ^ 2048` literal trips the default `exponentiation.threshold` of 256 (as `QubitCount.Numerals`).
set_option exponentiation.threshold 4100 in
theorem sf_kickSizeTq (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    KickSizeOK inst Reference.m2048 := by
  refine ⟨lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) (by norm_num)), ?_⟩
  unfold Reference.m2048
  exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem sf_take1Tq {l : List ℕ} {q : ℕ} (h : q ∈ l.take 1) : q = l[0]! := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; simp [h]

theorem sf_grow_memTq (e : ExtReg) {q : ℕ} (h : q ∈ (e.grow 1).active.qubits) :
    q ∈ e.active.qubits ∨ q = e.reserve.qubits[0]! := by
  simp only [ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (sf_take1Tq h)

theorem hybCoreC_proofTq (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    SF17p.hybCoreC_StmtTq t := by
  intro P hP σ p f hσ hf hW4 hW64 inst h2048 c hc q hq L0
  apply kW_of_LW
  have hσOK : ScopesOK σ p := ⟨hW4, hW64⟩
  have hK := sf_kickSizeTq inst h2048
  obtain ⟨hF, hT, hge, htI, -, -, -⟩ := SF16.sf_hyb_run_factsTq t P σ p hσOK inst Reference.m2048 .gadget
  set Lw := PhaseProductLowerer.ofTreeShaved P t with hLw
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048 with hRL
  set k := treeHybridRun P t σ p inst Reference.m2048 with hk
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
  have hCL : IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 =
      regQubitSet RL.x.active ∪ regQubitSet RL.data.active ∪ regQubitSet RL.work.active ∪
        {RL.flag, dataTop ctx', step4Helper ctx'} := rfl
  have hL0 : L0 = IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪ regQubitSet k.lay.cat := rfl
  have hdT : dataTop ctx = dataTop ctx' := rfl
  have h4T : step4Helper ctx = step4Helper ctx' := rfl
  have hlt : ∀ x ∈ IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048, x < layoutTop RL := by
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
  have hcl : ∀ x, x ∈ IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 → x ∈ L0 :=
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
    simp [k, treeHybridRun, runLayout, KLayout.above, Reg.interval] at h
    omega
  have ht2 : k.lay.tIdle ∉ k.lay.car.qubits := by
    intro h
    simp [k, treeHybridRun, runLayout, KLayout.above, Reg.interval] at h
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
    rcases sf_grow_memTq _ hx with h | h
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
      sf_LW P.negation (scaledCT (middleK P t Lw k s) a r) L0 (k.lay.car.width + 1) :=
    fun s a r hr hw => sf_LW_mono (h_ct P hP t Lw k s f (hσ s) rfl hf (hfit s) a r L0 (rq r hr) hcatL0
      hcar hw) (by omega)
  have MID : ∀ (s : KScope) (x z : Reg), (∀ y ∈ x.qubits, y ∈ L0) → (∀ y ∈ z.qubits, y ∈ L0) →
      regSize x < bigMstar → regSize z < bigMstar →
      sf_SiteWTq P.negation L0 (k.lay.car.width + 1) (middleK P t Lw k s) x z :=
    fun s x z hx hz wx wz θ => sf_LW_mono (h_mid P hP t Lw k s f (hσ s) rfl hf (hfit s) x z θ L0
      (rq x hx) (rq z hz) hcatL0 hcar (fun _ => ⟨wx, wz⟩)) (by omega)
  have ROOT : ∀ s (ctrl : Option ℕ) phi (x z : Reg), (∀ y ∈ x.qubits, y ∈ L0) → (∀ y ∈ z.qubits, y ∈ L0) →
      regSize x < bigMstar → regSize z < bigMstar → (∀ c, ctrl = some c → c ∈ L0) →
      sf_LW P.negation (rootK P t Lw k s ctrl phi x z) L0 (k.lay.car.width + 1) := by
    intro s ctrl phi x z hx hz wx wz hc'
    refine sf_LW_mono (h_root P hP t Lw k s f (hσ s) rfl hf (hfit s) hF ctrl phi x z L0 (rq x hx) (rq z hz)
      hc' ht hcatL0 hcar' (fun _ => ⟨wx, wz⟩)) ?_
    split <;> omega
  unfold afTreeCoreAtK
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
    exact sf_coreForTq (S := afProviderK P t Lw k ctx) (s := lay) mW m3 mF (rq _ mWide) mT m4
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

end Shor.AF.SF17p


-- ===== Final_HM.lean =====

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq)

include t in
/-- Shorthands for the reference data of the claim. -/
abbrev sfCtxTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) : ArithmeticAQFT.ArithmeticContext :=
  refContextL (ofTreeShaved P t) inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048)

include t in
abbrev sfL0Tq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) : Finset ℕ :=
  measuredBaseKTree P t inst Reference.m2048 ∪ regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat

/-- Walk facts of a provider at an arbitrary live set `L ⊇ hybridBase ctx` (the fields of `SiteProvider.Walks`). -/
structure sf_WalksAtTq (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext) (m : NegationMethod) (L : Finset ℕ)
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

theorem sf_work_posTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    0 < (refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl).work.width := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofTreeShaved P t) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  show 0 < Reg.width (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
    inst m).work.active
  have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t)
    inst m).work.active = Reg.width (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofTreeShaved P t) inst m).work.active := rfl
  omega

theorem sf_N1Tq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (c : ℕ)
    (hc : Nat.Coprime c inst.N) :
    ∃ hs : step3Helper (sfCtxTq t P inst c) ∉ ((sfCtxTq t P inst c).data.grow 1).active.qubits ∧
        (sfCtxTq t P inst c).flag ∉ ((sfCtxTq t P inst c).data.grow 1).active.qubits ∧
        step3Helper (sfCtxTq t P inst c) ≠ (sfCtxTq t P inst c).flag,
      afTreeCoreAtK P t σ p inst Reference.m2048 c
          (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048) =
        (afProviderK P t (ofTreeShaved P t) (treeHybridRun P t σ p inst Reference.m2048) (sfCtxTq t P inst c)).coreFor
          (sfCtxTq t P inst c) ⟨hs.1, hs.2.1, hs.2.2⟩ ∧
      measuredBaseKTree P t inst Reference.m2048 = hybridBase (sfCtxTq t P inst c) := by
  have hctrl : HybridLayout.ControlOutside inst.N Reference.m2048 (Hybrid.AFP13T.RR P t inst Reference.m2048)
      (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048) :=
    HybridLayout.firstControl_outside (ℓ := Reference.m2048) (R := Hybrid.AFP13T.RR P t inst Reference.m2048) (Hybrid.AFP13T.hN1' inst)
  have hs := coreStep3Layout (Hybrid.AFP13T.cfgAt P t inst Reference.m2048 c hc _ hctrl) HybridLayout.factoringProfile
  have hs' : step3Helper (sfCtxTq t P inst c) ∉ ((sfCtxTq t P inst c).data.grow 1).active.qubits ∧
        (sfCtxTq t P inst c).flag ∉ ((sfCtxTq t P inst c).data.grow 1).active.qubits ∧
        step3Helper (sfCtxTq t P inst c) ≠ (sfCtxTq t P inst c).flag :=
    ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩
  refine ⟨hs', ?_, rfl⟩
  unfold afTreeCoreAtK
  dsimp only
  simp only [dite_eq_left hs']

theorem sf_base_ltTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) :
    ∀ q ∈ hybridBase (sfCtxTq t P inst c),
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048) := by
  intro q hq
  rw [mem_hybridBase] at hq
  rcases hq with h | h | h | h | h | h
  · have e := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst Reference.m2048
    apply SF16.sf_layoutTop_gt _ q (Or.inl _)
    rw [h]
    show PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048 ∈ _
    rw [ExtReg.ownedQubits, e]; simp
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inl (List.mem_append_left _ h)))
  · rw [h]; exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inl (List.mem_append_right _ (dataTop_mem (sfCtxTq t P inst c)))))
  · exact SF16.sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h))))
  · rw [h]; exact SF16.sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inl (List.mem_append_right _ (step4Helper_mem (sfCtxTq t P inst c))))))

-- The `2 ^ 2048` literal trips the default `exponentiation.threshold` of 256 (as `QubitCount.Numerals`).
set_option exponentiation.threshold 4100 in
theorem sf_kickSizeOKTq (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) :
    KickSizeOK inst Reference.m2048 := by
  have h1 : 2 ^ 2048 ≤ 2 ^ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 150 < 2 ^ 2 ^ 20 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le h2048.2 h1, ?_⟩
  unfold Reference.m2048
  omega

theorem sf_relabel_idTq (σ : KScopes) (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) : SF16.sf_relabel σ f = f := by
  cases f with
  | b3 => exact absurd rfl hf
  | b2r k => rfl
  | b2u =>
    have : σ.anyB2r = false := by
      simp only [KScopes.anyB2r, List.any_eq_false]
      intro s _; simp [hσ s]
    simp [SF16.sf_relabel, this]

include t in
theorem sf_N2Tq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (f : Form) (hσ : ∀ s, σ s = some f)
    (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64) (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N)
    (c : ℕ) (_hc : Nat.Coprime c inst.N) :
    let k := treeHybridRun P t σ p inst Reference.m2048
    let L0 := sfL0Tq t P σ p inst
    let ctx := sfCtxTq t P inst c
    hybridBase ctx ⊆ L0 ∧ regQubitSet k.lay.cat ⊆ L0 ∧ k.lay.tFresh = true ∧ k.lay.t ∉ L0 ∧
      _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) ∧ ctx.ctrl ∈ L0 ∧ 0 < k.lay.car.width ∧
      k.mode = .gadget ∧ LayoutFits f k.p k.lay ∧
      (∀ r : Reg, regQubitSet r ⊆ hybridBase ctx → r.width < bigMstar) := by
  intro k L0 ctx
  have hσ' : ScopesOK σ p := ⟨hW4, hW⟩
  obtain ⟨hF, hT, hge, htop, -, -, -⟩ := SF16.sf_hyb_run_factsTq t P σ p hσ' inst Reference.m2048 .gadget
  have hfit0 := SF16.sf_N8_layoutFits σ p hσ' (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048)) none .qftWork f (hσ _)
  rw [sf_relabel_idTq σ f hσ hf] at hfit0
  have hlt := sf_base_ltTq t P inst c
  have hbaseEq : measuredBaseKTree P t inst Reference.m2048 = hybridBase ctx := rfl
  have hL0 : L0 = hybridBase ctx ∪ regQubitSet k.lay.cat := by
    show measuredBaseKTree P t inst Reference.m2048 ∪ _ = _
    rw [hbaseEq]
  have hlay : k.lay = runLayout σ p (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048)) none := rfl
  have hfit : LayoutFits f k.p k.lay := hfit0
  obtain ⟨-, hdisj, hwid⟩ := hfit
  obtain ⟨cw, dw, hform⟩ : ∃ cw dw, k.lay = KLayout.above (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048)) cw dw none := ⟨_, _, rfl⟩
  have hcar : 0 < k.lay.car.width := by
    have hp : k.p = p := rfl
    rw [hp] at hwid
    cases f <;> simp at hwid hf ⊢ <;> omega
  have hcat_ge : ∀ q ∈ k.lay.cat.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_left _ h)
  have hcar_ge : ∀ q ∈ k.lay.car.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_right _ h)
  have htcat : k.lay.t ∉ k.lay.cat.qubits := by
    intro h; rw [hform] at h
    simp [KLayout.above, Reg.interval] at h
    obtain ⟨a, ha, he⟩ := h
    omega
  have htB : layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofTreeShaved P t) inst Reference.m2048) ≤ k.lay.t := by rw [hT]; exact htop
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
    obtain ⟨hx, hd, hw, -⟩ := SF16.sf_ref_widths inst Reference.m2048 (sf_kickSizeOKTq inst h2048)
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

example (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) : 0 < (sfCtxTq t P inst c).work.width :=
  sf_work_posTq t P inst Reference.m2048 c _


theorem sf_N3aTq (anc : LowGate → ℕ) (g : LowGate) (d : Bool) (L : Finset ℕ) : L.card ≤ peak anc g d L := by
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

theorem sf_N3bTq (m : NegationMethod) (g : LowGate) (L : Finset ℕ) (e : ℕ) (h : sf_LW m g L e) :
    ∃ e' ≤ e, WalkFact (scratchFor m) L g e' := by
  obtain ⟨hw, ha, hp⟩ := h
  have h0 := sf_N3aTq (scratchFor m) g true L
  refine ⟨peak (scratchFor m) g true L - L.card, by omega, ?_⟩
  exact WalkFact.of_forward ha (by omega) hw

theorem sf_N3cTq (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext) (m : NegationMethod) (t : CoreTerms) (L : Finset ℕ)
    (hL : hybridBase ctx ⊆ L) (hW : sf_WalksAtTq S ctx m L t)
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

theorem sf_N3dTq (t : CoreTerms) (high : Reg) (B : ℕ)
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


theorem sf4_expandAux_memTq (F : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) (o : KOp)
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

theorem sf4_usingOps_kickTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (phi : Angle) (x z : Reg)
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
    refine ⟨o, sf4_expandAux_memTq _ o ?_ ?_ ops 0 ho, hk⟩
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

theorem sf4_usingOps_nilTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (hx : x.width = 0) : usingOps P t cfg ctrl phi x z = [] := by
  unfold usingOps
  simp [callChildK, hx, realise, expandAux]

theorem sf4_mid_walkTq (h_mid : mid_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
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
  · rw [e, sf4_usingOps_nilTq _ _ _ _ _ _ _ h0]; simp only [h0, ite_true]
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
    obtain ⟨o, ho, hk⟩ := sf4_usingOps_kickTq P t (f.config k.p k.lay.tIdle) θ x z (by omega) hzw
    exact WalkFact.of_forward fwd.1 (by rw [fwd.2.2 ⟨o, ho, hk⟩]) hm.1

theorem sf4_dimsTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    1 ≤ regSize (refContextL (ofTreeShaved P t) inst m c ctrl).data.active ∧
      0 < (refContextL (ofTreeShaved P t) inst m c ctrl).work.width := by
  have hd := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width
    (L := PhaseProductLowerer.ofTreeShaved P t) (inst := inst) (m := m)
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofTreeShaved P t) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd1 : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  refine ⟨?_, ?_⟩
  · show 1 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).data.active
    rw [hd]; unfold Reference.referenceDataWidth at hd1; exact hd1
  · show 0 < regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).work.active
    omega

/-- N4: all fourteen slot walks at `L0` (from `h_mid`, `h_root`, `h_ct`), every term at most `carries + 1`. -/
theorem sf_N4Tq (h_mid : mid_Stmt) (h_root : root_Stmt) (h_ct : ct_Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form)
    (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    ∃ ct : CoreTerms,
      sf_WalksAtTq (afProviderK P t (ofTreeShaved P t) (treeHybridRun P t σ p inst Reference.m2048) (sfCtxTq t P inst c))
        (sfCtxTq t P inst c) P.negation (sfL0Tq t P σ p inst) ct ∧
      (ct.load ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.qft1 ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.qft2 ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.subtract ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.cmpWide ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.cmpCarry ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.site3 ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.cmpAccum ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.site4Low ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.cmpLowM ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.cmpLow ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.site4High ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.unload ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 ∧
       ct.qft5 ≤ (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1) := by
  obtain ⟨hsub, hcat, htF, htL, hdisj, hctrl, hcar, hmode, hfit, hwid⟩ :=
    sf_N2Tq t P σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hd1, hwork⟩ := sf4_dimsTq t P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst Reference.m2048)
  set k := treeHybridRun P t σ p inst Reference.m2048 with hk
  set ctx := sfCtxTq t P inst c with hctx
  set L0 := sfL0Tq t P σ p inst with hL0d
  have hcarD : _root_.Disjoint L0 (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
  have ct : ∀ s a r, regQubitSet r ⊆ hybridBase ctx →
      ∃ e ≤ k.lay.car.width, WalkFact (scratchFor P.negation) L0
        (scaledCT (middleK P t (ofTreeShaved P t) k s) a r) e := by
    intro s a r hr
    exact sf_N3bTq _ _ _ _ (h_ct P hP t (ofTreeShaved P t) k s f (hσ s) hmode hf hfit a r L0
      (hr.trans hsub) hcat hcarD (hwid r hr))
  have rt : ∀ s (ctl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      (∀ c', ctl = some c' → c' ∈ L0) →
      ∃ e ≤ k.lay.car.width + (if ctl.isSome then 1 else 0), WalkFact (scratchFor P.negation) L0
        (rootK P t (ofTreeShaved P t) k s ctl phi x z) e := by
    intro s ctl phi x z hx hz hcl
    exact sf_N3bTq _ _ _ _ (h_root P hP t (ofTreeShaved P t) k s f (hσ s) hmode hf hfit htF ctl phi x z L0
      (hx.trans hsub) (hz.trans hsub) hcl htL hcat hdisj (fun _ => ⟨hwid x hx, hwid z hz⟩))
  have md : ∀ s (x z : Reg) (θ : Angle), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      2 ≤ z.width → WalkFact (scratchFor P.negation) L0 (middleK P t (ofTreeShaved P t) k s x z θ)
        (if x.width = 0 then 0 else k.lay.car.width) := by
    intro s x z θ hx hz hzw
    exact sf4_mid_walkTq h_mid P hP t (ofTreeShaved P t) k s f (hσ s) hmode hf hfit x z θ L0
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
  have w4l := fun θ => md .step4 (coreLayout ctx).lowWork (coreLayout ctx).accum θ sLo sA hzA
  have w4h := fun θ => md .step4 (coreLayout ctx).highWork (coreLayout ctx).accum θ sHi sA hzA
  refine ⟨CoreTerms.mk eld eq1 eq2 esb ecw ecc
      (if (qubitReg ctx.flag).width = 0 then 0 else k.lay.car.width) eca
      (if (coreLayout ctx).lowWork.width = 0 then 0 else k.lay.car.width) ecm ecl
      (if (coreLayout ctx).highWork.width = 0 then 0 else k.lay.car.width) eul eq5, ⟨wq1, wq2, wq5, wcw, wcc, wca, wcm, wcl, w3, w4l, fun _ => w4h, wld, wsb, wul⟩, ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false] at bld bul bsb
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> omega

section SF56
theorem sf_ublock_kickTq (cfg : Cfg) (b : ℕ) (regs acc : List Part) :
    ∃ o ∈ (ublock cfg b regs acc).1, SF17.sf_isKick o := by
  unfold ublock
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), trivial⟩

theorem sf_block_kickTq (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (Q : List ℕ) (s : Bool) (a : ℚ) (A : Acc)
    (hQ : Q ≠ []) : ∃ o ∈ (block cfg ctrl b [(Q, s, a)] A).1, SF17.sf_isKick o := by
  unfold block
  have hf : List.filter (fun x : Part => decide (x.1 ≠ [])) [(Q, s, a)] = [(Q, s, a)] := by
    simp [hQ]
  simp only [hf]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
  cases ctrl with
  | none => exact sf_ublock_kickTq _ _ _ _
  | some c =>
    by_cases hc : cfg.ctlAnd
    · simp only [hc, ite_true]
      obtain ⟨o, ho, hk⟩ := sf_ublock_kickTq cfg cfg.t [(Q, s, a)] A.acc
      exact ⟨o, by simp [ho], hk⟩
    · simp only [hc]
      obtain ⟨o, ho, hk⟩ := sf_ublock_kickTq cfg b [(Q, s, a / 2)] A.acc
      exact ⟨o, by simp [ho], hk⟩

theorem sf_expandAux_memTq (f : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) :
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
    · cases x <;> simp only [expandAux, List.cons_append, List.mem_append, List.mem_cons] <;> first | exact Or.inr (ih _ _ _ ho2 hk)

/-- N6: angle-free kick existence in `usingOps` (also for `phi = 0`, i.e. `c % N = 1`). -/
theorem sf_N6Tq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (hx : 2 ≤ x.width) (hz : 2 ≤ z.width) :
    ∃ o ∈ usingOps P t cfg ctrl phi x z, SF17.sf_isKick o := by
  have hQ : z.qubits.take (z.width - 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    have hl : z.qubits.length = z.width := rfl
    omega
  obtain ⟨o, ho, hk⟩ := sf_block_kickTq cfg ctrl (lastQ x) _ false (phi * 2 ^ x.width) {} hQ
  refine ⟨o, ?_, hk⟩
  unfold usingOps callChildK
  have h0 : ¬ (x.width = 0 ∨ z.width = 0) := by omega
  simp only [h0, ite_false, Bool.not_false, Bool.and_self, ite_true, List.cons_append, List.nil_append]
  unfold realise
  simp only [List.foldl_cons]
  simp only [List.nil_append, List.append_assoc]
  exact sf_expandAux_memTq _ _ _ _ _ ho hk

open Shor.AF.Quotient.PQ5 (sf_C2_N4b_eq)
open SF17
theorem sf_usingOps_LWEqTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (f : Form)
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
  exact ⟨hlw.1, hfw.1, hfw.2.2 (sf_N6Tq P t _ ctrl phi x z hx2 hz2)⟩

-- The `2 ^ 2048` literal trips the default `exponentiation.threshold` of 256 (as `QubitCount.Numerals`).
set_option exponentiation.threshold 4100 in
/-- N5: the controlled load root reaches `carries + 1` exactly (needs N6). -/
theorem sf_N5Tq (_h_root : root_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (f : Form) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (scratchFor P.negation)
      (sfL0Tq t P σ p inst)
      (afProviderK P t (ofTreeShaved P t) (treeHybridRun P t σ p inst Reference.m2048) (sfCtxTq t P inst c)).load
      ((treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1) := by
  obtain ⟨hsub, hcatL, hfresh, htL, hdisj, hctrlL, hcar0, hmode, hfit, hwid⟩ :=
    sf_N2Tq t P σ p f hσ hf hW4 hW inst h2048 c hc
  have hN : 2 ^ 2047 ≤ inst.N := h2048.1
  have hd2 : 2 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by
      have : (2:ℕ) ^ 2 ≤ 2 ^ 2047 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega)
  have hxw : 2 ≤ (sfCtxTq t P inst c).data.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width (L := ofTreeShaved P t) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst
      Reference.m2048).data.active
    rw [this]; exact hd2
  have hzw : 2 ≤ (sfCtxTq t P inst c).work.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (L := ofTreeShaved P t) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst
      Reference.m2048).work.active
    rw [this]; omega
  set k := treeHybridRun P t σ p inst Reference.m2048 with hk
  have hxL : regQubitSet (sfCtxTq t P inst c).data.active ⊆ sfL0Tq t P σ p inst :=
    data_sub_hybridBase.trans hsub
  have hzL : regQubitSet (sfCtxTq t P inst c).work.active ⊆ sfL0Tq t P σ p inst :=
    work_sub_hybridBase.trans hsub
  have hB : B2uWidthsOK f (sfCtxTq t P inst c).data.active.width (sfCtxTq t P inst c).work.active.width :=
    fun _ => ⟨hwid _ data_sub_hybridBase, hwid _ work_sub_hybridBase⟩
  have hT := regQubitSet_interval_one k.lay.t
  set L0 := sfL0Tq t P σ p inst with hL0
  have hdisjT : _root_.Disjoint L0 (regQubitSet (Reg.interval k.lay.t 1)) := by
    rw [hT]; exact Finset.disjoint_singleton_right.mpr htL
  have hL' : L0 ⊆ L0 ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
  have hcarU : _root_.Disjoint (L0 ∪ regQubitSet (Reg.interval k.lay.t 1)) (regQubitSet k.lay.car) := by
    rw [hT]; exact hdisj
  have hg := sf_usingOps_LWEqTq P hP t k f hf hfit k.lay.t (some (sfCtxTq t P inst c).ctrl)
    (step1Coefficient (sfCtxTq t P inst c).c (sfCtxTq t P inst c).N) (sfCtxTq t P inst c).data.active
    (sfCtxTq t P inst c).work.active (L0 ∪ regQubitSet (Reg.interval k.lay.t 1))
    (hxL.trans hL') (hzL.trans hL')
    (fun c' h => by cases h; exact ⟨hL' hctrlL, by rw [hT]; simp⟩) (hcatL.trans hL') hcarU hB hxw hzw hcar0
  have e : (afProviderK P t (ofTreeShaved P t) k (sfCtxTq t P inst c)).load = inWindow (Reg.interval k.lay.t 1)
      (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.t) (some (sfCtxTq t P inst c).ctrl)
        (step1Coefficient (sfCtxTq t P inst c).c (sfCtxTq t P inst c).N) (sfCtxTq t P inst c).data.active
        (sfCtxTq t P inst c).work.active)) := by
    have e0 : (afProviderK P t (ofTreeShaved P t) k (sfCtxTq t P inst c)).load = rootK P t (ofTreeShaved P t) k .step1 (some (sfCtxTq t P inst c).ctrl) (step1Coefficient (sfCtxTq t P inst c).c (sfCtxTq t P inst c).N) (sfCtxTq t P inst c).data.active (sfCtxTq t P inst c).work.active := rfl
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
theorem hybCoreM_proofTq (h_mid : SF17p.mid_Stmt) (h_root : SF17p.root_Stmt) (h_ct : SF17p.ct_Stmt) :
    SF17p.hybCoreM_StmtTq t := by
  intro P hP σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hs, hcore, hbase⟩ := sf_N1Tq t P σ p inst c hc
  obtain ⟨ct, hW', hB⟩ := sf_N4Tq t h_mid h_root h_ct P hP σ p f hσ hf hW4 hW inst h2048 c hc
  have h5 := sf_N5Tq t h_root P hP σ p f hσ hf hW4 hW inst h2048 c hc
  obtain ⟨hsub, -, -, -, -, -, -, -, -, -⟩ := sf_N2Tq t P σ p f hσ hf hW4 hW inst h2048 c hc
  have hwork : 0 < (sfCtxTq t P inst c).work.width := sf_work_posTq t P inst Reference.m2048 c _
  have hw := sf_N3cTq _ _ P.negation ct _ hsub hW' ⟨hs.1, hs.2.1, hs.2.2⟩ hwork
  have hload : ct.load = (treeHybridRun P t σ p inst Reference.m2048).lay.car.width + 1 := by
    have a := (hW'.load true).2.1
    have b := (h5 true).2.1
    omega
  obtain ⟨hup, hlo⟩ := sf_N3dTq ct (coreLayout (sfCtxTq t P inst c)).highWork _ hB
  intro ctrl L0
  have hL0 : L0 = sfL0Tq t P σ p inst := rfl
  rw [hL0, hcore]
  have w := hw true
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · rw [w.2.1]; omega
  · rw [w.2.1]; omega

end Shor.AF.SF17p


namespace Shor.AF

open KickCert

/-- **The tree's measured hybrid kick board peak at 2048** (closed): the measured core node for the tree, from
P-AF17pHM's proof twinned (`SF17p.hybCoreM_proofTq`), with lane K's `mid` / `root` / `ct`. -/
theorem tree_hybrid_measured_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    TreeHybridMeasuredKickPeak2048Stmt P t :=
  tree_hybrid_measured_kick_peak_of P t (SF17p.hybCoreM_proofTq t SF17p.mid_proof SF17p.root_proof SF17p.ct_proof)

/-- **The tree's coherent hybrid kick board peak at 2048** (closed): the coherent core node for the tree, from
P-AF17pHC's proof twinned (`SF17p.hybCoreC_proofTq`), with lane K's `mid` / `root` / `ct`. -/
theorem tree_hybrid_coherent_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    TreeHybridCoherentKickPeak2048Stmt P t :=
  tree_hybrid_coherent_kick_peak_of P t (SF17p.hybCoreC_proofTq t SF17p.mid_proof SF17p.root_proof SF17p.ct_proof)

end Shor.AF
