import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrectTree
import ForShor.ShorVerification.Submission.ShaveKickTreeCert

/-!
# The tree-J5 kick certificates (lane K2, by hand)

* `AF.j5_tree_coherent_kick P t : KickCert.J5TreeCoherentKickCorrectStmt P t`;
* `AF.j5_tree_semiclassical_kick P t : KickCert.J5TreeSemiclassicalKickCorrectStmt P t`.

Workbench statements (`Submission/ShaveKickTreeCert.lean`) verbatim, for every policy and tree, no hypotheses. These
are the tree twins of `AF.j5_coherent_kick` / `AF.j5_semiclassical_kick` (`KickCertFinal`). Lane Q's Q20
(`Quotient/Proofs/KickCorrectTree.lean`) already restates lane K's K5 transport for `ofTreeShaved P t` with the
suffix `Tq`; the declarations it does not need (the coherent driver `sf_modExp` / `sf_gate`, the coherent start and
printed-success nodes, the measured gate transport of `KickJ5M`, the semiclassical norm node and the two assemblies)
are restated here the same way: original name plus `Tq`, original text otherwise, with `ofTreeShaved P t` for the
policy lowerer, the kick tree `t` for `.bands`, and the tree twins `AFP12T`, `ReferenceAF.ready_treeShaved`,
`ReferenceAF.j5Tree_coherent_correct`, `KickBoards.j5TreeCoherentK` / `j5TreeCoherentRun`. A declaration that names
the tree but has no binder for it takes the section variable `t` as its first explicit argument.
-/


-- ===== KickJ5Parts.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Helper definitions (predicates only) -/

section Defs

variable (qs : QSemantics) [RegEncoding qs.Basis]

variable [GateSemanticsFacts qs] [LowerGateClass qs]

end Defs

/-! ## N1 ISO. Every `LowGate` is a global isometry.  [firm statement; the `adj` case may need the reverse law
(`evalL_apply_adj`, `LowLocality.lean`), which the workbench has] -/

section Nodes

variable {qs : QSemantics} [RegEncoding qs.Basis]

end Nodes

/-! ## N4 CIRC. Chord at most arc. [firm; numerically checked] -/

/-! ## N6 ATT. The catalyst is a tensor factor. -/

section N6

variable {qs : QSemantics} [RegEncoding qs.Basis]

end N6

/-! ## N7 FOOT. Footprints and never-written qubits. -/

theorem sf_N7_layout_AFTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) :
    (∀ q ∈ h.gate.qubitSupport, q < layoutTop (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m)) ∧
    (∀ q ∈ (j5TreeCoherentRun P t σ p inst m).lay.cat.qubits ++ (j5TreeCoherentRun P t σ p inst m).lay.car.qubits,
        layoutTop (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) ≤ q) ∧
    layoutTop (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) ≤ (j5TreeCoherentRun P t σ p inst m).lay.tIdle := by
  refine ⟨?_, (sf_runLayout_ge σ p _ _).1, (sf_runLayout_ge σ p _ _).2⟩
  intro q hq
  exact sf_layoutTop_gt (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) q
    (sf_oFA_support _ _ _ _ _ _ _ _ _ hq)

/-! ## N8 WIDTH. Size, scopes, relabel. -/

/-! ## N9 SKEL. Skeleton equalities. -/

/-! ## N10 SITE. Site-level error. -/

section N10

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N10

/-! ## N11 QFT. Kicked QFT-plan hybrid. [GUESS in the side conditions] -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N11

/-! ## N12 KTR. The generic hybrid, by induction on the gate. -/

section N12

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)

end N12

/-! ## N13 J5. The J5-specific invariants. [GUESS in exact form: the steps of the layout gate are quoted with the
binders of `ScratchHostStmt` / `sf_Tr_step*`] -/

section N13

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N13

/-! ## N14 MEAS. Measured version of N12. [GUESS in the hypotheses; firm in the conclusion] -/

section N14

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N14

/-! ## N15 LEDGER. The ledger identity. -/

/-! ## N16 FINAL. Assembly pieces (the catalyst invariance of success; the claims themselves are above). -/

section N16

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N16

end SF16

end AF

end Shor

-- ===== KickJ5Hand.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

end SF16

end AF

end Shor

-- ===== KickJ5Skel.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Definitions -/

section Defs

end Defs

section Nodes

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-! ## N1-N4: the catalyst layer -/

/-! ## N5: leaf site error, all forms (mixed runs and AF-B3 included) -/

/-! ## N6, N11, N12: static facts -/

/-! ## N7: hybrid combinators on bare states -/

/-! ## N8: macro leaf and unkicked atoms -/

/-! ## N9, N10: QFT twiddle leaf and kicked QFT -/

/-! ## N14: host restoration through step 3 ;; step 4 (on printed states) -/

/-! ## N13: the J5 structure with invariants (`rho = 1`, `t = t`, `cls = j5Classifier RL`) -/

/-! ## N15: coherent start, catalyst invariance, printed success -/

end Nodes

section NodesM

/-! ## N15c, N16, N17: the printed success bound and the measured side (`QSemantics.{0}`) -/

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end NodesM

end SF16

end AF

end Shor

-- ===== KickJ5Nodes.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

include t in
/-- **N13c-iii (whole gate).** `H_reg x ;; initY1 ;; modExp ;; IQFT x` on the AF layout, from the all-zero start
invariant.  The exponent QFT uses `T ⊇ x.reserve` (`sf_S0`). -/
abbrev sf16r2_KTrA_gate_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
    sf16r2_KTrATq qs P t (j5TreeCoherentRun P t σ p inst m) 1
      (j5Classifier (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m))
      (sf_S0 (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) (j5TreeCoherentRun P t σ p inst m).lay ∪
        sf_Shost (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m))
      h.gate hws
      (sf_budgetTq P t (j5TreeCoherentRun P t σ p inst m) 1
        (j5Classifier (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m)) h.gate hws)

include t in
/-- **N15a.** The all-zero ket has clean lowering workspace for the upstream gate (`LoweredShorReady.workspace_clean`). -/
abbrev sf16r2_coh_start_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
    (ofTreeShaved P t).GateWorkspaceCleanState qs h.gate hws (qs.ket (RegEncoding.zero (Basis := qs.Basis)))

include t in
/-- **N15b.** The printed circuit's success probability is the same from the catalyst start state as from the
bare ket (`Att` commutes with the printed circuit and with `measProj`; isometric on `Cl(cat)`). -/
abbrev sf16r2_coh_cat_inv_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes)
    (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
    probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active) (C := sf_printedTq t P h.gate hws)
        (ψ := runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active) (C := sf_printedTq t P h.gate hws)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

include t in
/-- **N15c.** The printed circuit from the bare zero ket meets the reference bound (P-AF12's `sf_thm_coherent`
with the printed circuit as `C`). -/
abbrev sf16r2_coh_printed_success_StmtTq : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (qs : QSemantics.{0})
    [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ)
    (_hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
    Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active) (C := sf_printedTq t P h.gate hws)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

include t in
/-- **N16b.** The kicked and printed semiclassical circuits, from the catalyst start state, are within the
ledger `epsilon` in branchwise `l2` (rounds `H c ;; core_j ;; ffPhase ;; H c ;; measureReset c`, N13c with
`ctrl = c`, N14 and the invariant `T_H` branchwise). -/
abbrev sf16r2_MKTrA_j5_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m),
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      ((j5TreeSemiclassicalK P t σ p inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) -
        (ReferenceAF.j5TreeSemiclassical P t inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (j5TreeSemiclassicalK P t σ p inst m .ledger))

include t in
/-- **N17a.** Both measured circuits preserve the total norm: `l2 = 1` from the catalyst start state. -/
abbrev sf16r2_semi_l2_one_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m),
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      ((j5TreeSemiclassicalK P t σ p inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) = 1 ∧
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      ((ReferenceAF.j5TreeSemiclassical P t inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) = 1

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF

end Shor

-- ===== KickJ5NodesHand.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

theorem sf16r2_coh_start_proofTq : sf16r2_coh_start_StmtTq t := by
  intro qs _ _ _ P hP inst m h hws
  obtain ⟨hr, hcirc⟩ := AFP12T.sf_loweredShorReady P t qs inst m
  have hclean :=
    PhaseProductLowerer.LoweredShorReady.workspace_clean (qs := qs) (L := ofTreeShaved P t) hP hr
  have key : ∀ (g : Gate) (_e : hr.circuit = g) (hw1 : (ofTreeShaved P t).GateWorkspaceOK g),
      (ofTreeShaved P t).GateWorkspaceCleanState qs g hw1 (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    intro g e
    subst e
    intro hw1
    exact hclean
  exact key _ hcirc hws

theorem sf16r2_coh_printed_success_proofTq : sf16r2_coh_printed_success_StmtTq t := by
  intro P hP qs _ _ _ _ m T hT inst h hws
  have e : sf_printedTq t P h.gate hws = ReferenceAF.circuitOf (ReferenceAF.ready_treeShaved P t 1 inst m) := by
    unfold sf_printedTq ReferenceAF.circuitOf
    exact PhaseProductLowerer.lowerGate_congr _ rfl _ _
  rw [e]
  exact ReferenceAF.j5Tree_coherent_correct P t hP qs m T hT inst

end SF16

end AF

end Shor

-- ===== KickJ5N1.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section SFHelpers

end SFHelpers

section N6

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N6

end SF16

end AF

end Shor

-- ===== KickJ5N2.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

include t in
/-- modExp with ADDED `_hsent`. -/
def sf_modExp_corrStmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N : ℕ) (x : Reg)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hscr : 2 ≤ regSize RL.scratch.active) (_hx : ∀ q ∈ x.qubits, q ∈ RL.x.ownedQubits)
    -- ADDED (sentinel bound):
    (_hsent : layoutTop RL < sentinel)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws)

section sf_helpers

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_helpers

section sf_helpers2

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_helpers2

section sf_hcq_sec

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_hcq_sec

section sf_inst_sec

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_inst_sec

section sf_qpq_sec

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_qpq_sec

section sf_step4_sec

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_step4_sec

section sf_step4b

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end sf_step4b

section hop

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end hop

section chain

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end chain

section hopcore

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_core_hopTq (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofTreeShaved P t).GateWorkspaceCleanState qs (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printedTq t P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w =
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w ∧
    sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w) := by
  obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
    sf_core_chainTq t P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay lay hcc htI hws w hCl hcl
  have hws' : (ofTreeShaved P t).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hne1 : ∀ r n, (step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step1 at h; cases h
  have hne2 : ∀ r n, (step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step2 at h; cases h
  have hne3 : ∀ r n, (step3 N (RL.data.grow 1) RL.scratch RL.flag) ≠ Gate.zeroExtend r n := by intro r n h; unfold step3 at h; cases h
  have hne4 : ∀ r n, (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ≠ Gate.zeroExtend r n := by intro r n h; unfold step4 cmpLtNW at h; cases h
  have pc : sf_printedTq t P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      sf_printedTq t P (step1 c N ctrl RL.data RL.work hw) hws'.1 ;; (sf_printedTq t P (step2 N RL.data RL.work hw) hws'.2.1 ;; (sf_printedTq t P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws'.2.2.1 ;;
        (sf_printedTq t P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws'.2.2.2.1 ;; sf_printedTq t P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2.2))) := by
    show sf_printedTq t P ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' = _
    rw [sf16r2_printed_seqTq t P _ _ hws' (sf_macro_none _ _ hne1),
      sf16r2_printed_seqTq t P _ _ hws'.2 (sf_macro_none _ _ hne2),
      sf16r2_printed_seqTq t P _ _ hws'.2.2 (sf_macro_none _ _ hne3),
      sf16r2_printed_seqTq t P _ _ hws'.2.2.2 (sf_macro_none _ _ hne4)]
  have hp : LowerGateClass.evalL (qs := qs) (sf_printedTq t P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w = w5 := by
    rw [pc]
    simp only [LowerGateClass.evalL_seq]
    rw [e1, e2, e3, e4, e5]
  refine ⟨?_, hp ▸ cl5⟩
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  obtain ⟨c', e⟩ := AFP12T.sf_Tr_core (qs := qs) P t hP hw hs4 hcy hcw hcg hws w
    (sf_cl_mono (fun _b hb q hq => hb q (hSA hq)) hCl) hcl
  rw [lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w hcl]
  unfold sf_printedTq
  rw [lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w c', e]

end hopcore

theorem sf_modExpTq (hcore : sf_core_corrStmtTq t) : sf_modExp_corrStmtTq t := by
  intro qs _ _ _ P hP σ p hσ RL a N x hw hs4 hW hlay hscr hx hsent hws
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have key : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ RL.x.ownedQubits) →
      ∀ hws : (ofTreeShaved P t).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l),
      sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws) := by
    intro l
    induction l with
    | nil =>
      intro e _ hws
      have a0 := sf16r2_KTrA_atom_proofTq (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) Gate.id hws
        (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
        (fun h => by simpa [Gate.qubitSupport] using sf_printed_foot_subTq t P Gate.id hws sentinel h)
      show sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) Gate.id hws (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) Gate.id hws)
      rw [a0.2]; exact a0.1
    | cons q l ih =>
      intro e hq hws
      have hqx : q ∈ RL.x.ownedQubits := hq q (List.mem_cons_self ..)
      have hcy : q ∉ RL.data.active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_data_disjoint hqx (List.mem_append_left _ h)
      have hcw : q ∉ RL.work.active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_work_disjoint hqx (List.mem_append_left _ h)
      have hcg : q ∉ (RL.data.grow 1).active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_data_disjoint hqx (sf_grow_owned _ h)
      have hcs : q ∉ RL.scratch.ownedQubits := fun h =>
        List.disjoint_left.mp hlay.exponent_scratch_disjoint hqx h
      have hl : ModMulCoreLayout RL.data RL.work RL.flag q := by
        refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hqx h,
          fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hqx h, fun h => hlay.flag_outside_exponent (h ▸ hqx)⟩
        have := hs4.flag_not_data
        rwa [Gate.ExtReg.ownedQubits_grow] at this
      have hcl := hcore (qs := qs) P hP σ p hσ RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hscr hW hlay hqx hsent
        hws.1
      have hne : ∀ r n, CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ≠
          Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
      have hm := sf_macro_none _ (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hne
      have hlt := sf_core_supp_lt RL ((a ^ 2 ^ e) % N) N q hw hs4 hqx
      have hih := ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2
      have hseq := sf16r2_KTrA_seqTq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws hm _ _ hcl hih
        (fun q' hq' h => by have := hlt q' h; have := hcc q' (List.mem_append_left _ hq'); omega)
        (fun w hCl hW' => by
          obtain ⟨he, hc5⟩ := sf_core_hopTq t P hP RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI
            hws.1 w hCl hW'.1
          refine ⟨hc5, ?_⟩
          rw [he]; exact hW'.2)
      have hb := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws hm).1
      show sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
          modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
          modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws)
      rw [hb]
      exact hseq
  exact key x.qubits 0 hx hws

section gatehelp

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open AFP12 in
theorem sf_hop_eqTq {P : ShorLoweringPolicy} (hP : P.Admissible) {S0 : Set ℕ} {G : Gate}
    {hws : (ofTreeShaved P t).GateWorkspaceOK G}
    (hTr : sf_Tr qs (ofTreeShaved P t) S0 G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws))
    {w : qs.State} (hCl : sf_Cl qs S0 w)
    (hc : (ofTreeShaved P t).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws) w = qs.eval G w := by
  obtain ⟨c', e⟩ := hTr w hCl hc
  refine ⟨?_, lowerGate_correctness qs (ofTreeShaved P t) hP G hws w hc⟩
  unfold sf_printedTq
  rw [lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w c', e]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_modExp_clTq (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle) :
    ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ RL.x.ownedQubits) →
      ∀ (hws : (ofTreeShaved P t).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l))
        (w : qs.State), sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w →
        (ofTreeShaved P t).GateWorkspaceCleanState qs
          (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws w →
        sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay)
          (qs.eval (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) w) := by
  intro l
  induction l with
  | nil =>
    intro e _ hws w hCl _
    show sf_Cl qs _ (qs.eval Gate.id w)
    rw [QSemantics.eval_id]; exact hCl
  | cons q l ih =>
    intro e hq hws w hCl hcl
    have hqx : q ∈ RL.x.ownedQubits := hq q (List.mem_cons_self ..)
    have hcy : q ∉ RL.data.active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_data_disjoint hqx (List.mem_append_left _ h)
    have hcw : q ∉ RL.work.active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_work_disjoint hqx (List.mem_append_left _ h)
    have hcg : q ∉ (RL.data.grow 1).active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_data_disjoint hqx (sf_grow_owned _ h)
    have hcs : q ∉ RL.scratch.ownedQubits := fun h =>
      List.disjoint_left.mp hlay.exponent_scratch_disjoint hqx h
    have hl : ModMulCoreLayout RL.data RL.work RL.flag q := by
      refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hqx h,
        fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hqx h, fun h => hlay.flag_outside_exponent (h ▸ hqx)⟩
      have := hs4.flag_not_data
      rwa [Gate.ExtReg.ownedQubits_grow] at this
    obtain ⟨he, hc5⟩ := sf_core_hopTq t P hP RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hlay lay hcc htI
      hws.1 w hCl hcl.1
    have hg : (ofTreeShaved P t).lowerGate (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4) hws.1 = (ofTreeShaved P t).lowerGate (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4) hws.1 := rfl
    have hcorr := lowerGate_correctness qs (ofTreeShaved P t) hP _ hws.1 w hcl.1
    have hc2 := hcl.2
    rw [hcorr] at hc2
    show sf_Cl qs _ (qs.eval (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
      modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) w)
    rw [QSemantics.eval_seq]
    refine ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2 _ ?_ hc2
    rw [← hcorr, ← he]; exact hc5

end gatehelp

section gatemain

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_iqft_xTq (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hsent : layoutTop RL < sentinel) (hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (IQFT RL.x)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (IQFT RL.x) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hws) := by
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hQws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT RL.x) := hws
  have hsf : sentinel ∉ (sf_printedTq t P (Gate.QFT RL.x) hQws).lowFootprint := fun h => by
    have := hsq _ (sf_printed_foot_subTq t P _ hQws sentinel h); omega
  have hQ : sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (Gate.QFT RL.x) hQws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT RL.x) hQws) := by
    cases hq : (j5Classifier RL).qft RL.x with
    | none =>
      have u := sf16r2_KTrA_qft_unkicked_proofTq (qs := qs) P t (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws
        (fun s h => by rw [hq] at h; cases h) hsf
      rw [u.2]; exact u.1
    | some s =>
      cases hf : σ s with
      | none =>
        have u := sf16r2_KTrA_qft_unkicked_proofTq (qs := qs) P t (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws
          (fun s' h => by rw [hq] at h; cases h; exact hf) hsf
        rw [u.2]; exact u.1
      | some f =>
        refine hqft (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL) rfl (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws s hq f hf
          (sf_N8_layoutFits σ p hσ _ _ s f hf) hW.1 ?_ ?_ (fun q hq h => hdX q hq (Or.inl h))
        · intro q hq
          have hl := sf_layoutTop_gt RL q (Or.inl hq)
          exact ⟨fun h => by have := hcc q (List.mem_append_left _ h); omega,
            fun h => by have := hcc q (List.mem_append_right _ h); omega, fun h => by omega⟩
        · exact ⟨fun q hq => Or.inl (Or.inr hq), fun q hq => Or.inl (Or.inl (Or.inl (Or.inr hq))),
            Or.inl (Or.inl (Or.inr rfl))⟩
  have pq : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (Gate.QFT RL.x) :=
    sf_pres_of_write trivial (Set.disjoint_left.2 fun q hqA hq => hdX q hq hqA)
  have tr : sf_Tr qs (ofTreeShaved P t) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (Gate.adj (Gate.QFT RL.x)) (AF.fullBoardAF 1 (Gate.adj (Gate.QFT RL.x)))
      hws (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := AFP12T.sf_Tr_fba_fix rfl hws
  exact sf16r2_KTrA_adjTq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (Gate.QFT RL.x) hQws _ hQ
    (fun q hq h => by have := hsq q h; have := hcc q (List.mem_append_left _ hq); omega)
    (fun w hCl hc => by
      obtain ⟨e, l, cl⟩ := sf_hopTq t hP subset_rfl tr (sf_pres_adj pq) hCl hc
      exact ⟨by rw [e]; exact cl, by rw [e]; exact hc⟩)

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_gate_genTq (hmodExp : sf_modExp_corrStmtTq t) (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hscr : 2 ≤ regSize RL.scratch.active) (hsent : layoutTop RL < sentinel)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws) := by
  have hws' : (ofTreeShaved P t).GateWorkspaceOK ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)))) := hws
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hsupp := sf_oFA_support a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4
  have hlt : ∀ q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (hsupp hq)
  have hsub : ∀ q, (q ∈ (H_reg RL.x.active).qubitSupport ∨ q ∈ (initY1 RL.data.active).qubitSupport ∨ q ∈ (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport ∨
      q ∈ (IQFT RL.x).qubitSupport) → q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := fun q h => by
    simp only [orderFindingApprox, Gate.qubitSupport, Set.mem_union]
    tauto
  have hfoot : ∀ g : Gate, (∀ q ∈ g.qubitSupport, q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ g.qubitSupport := fun g hg q hq h => by
    have h1 := hlt q (hg q h)
    have h2 := hcc q (List.mem_append_left _ hq)
    omega
  have hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL := fun q hq =>
    hlt q (hsub q (Or.inr (Or.inr (Or.inr hq))))
  have hne1 : ∀ r n, (H_reg RL.x.active) ≠ Gate.zeroExtend r n := sf_Hreg_ne_zE _
  have hne2 : ∀ r n, (initY1 RL.data.active) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold initY1 at h; split at h <;> cases h
  have hne3 : ∀ r n, (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold modExpApproxValid at h
    generalize RL.x.active.qubits = l at h
    cases l <;> simp [modExpApproxStepsValid] at h
  have hn1 : ∀ q ∈ RL.x.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inl (List.mem_append_left _ hq)); omega
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hh := sf_Hreg_zeroTq (qs := qs) P t (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x.active hws'.1 hn1
  have hi := sf_initY1_zeroTq (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL) (fun _ _ _ => rfl) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.data.active hws'.2.1 hn2
  have hM := hmodExp (qs := qs) P hP σ p hσ RL a N RL.x.active hw hs4 hW hlay hscr
    (fun q hq => List.mem_append_left _ hq) hsent hws'.2.2.1
  have hQ := sf_iqft_xTq t (qs := qs) hqft P hP σ p hσ RL hlay hW hsent hsq hws'.2.2.2
  -- preservation facts
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have P1 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (H_reg RL.x.active) := sf_pres_of_write (Readout.H_reg_noIdeal _)
    (Set.disjoint_left.2 fun q hqA hq => hdX q (sf_H_reg_writeSupport _ hq) hqA)
  have P2 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (initY1 RL.data.active) := sf_pres_of_write (by simp only [initY1]; split <;> trivial)
    (sf_disjA RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI _ (fun q hq => Or.inl (List.mem_append_left _ (sf_initY1_writeSupport _ hq))))
  have T1 : sf_Tr qs (ofTreeShaved P t) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (H_reg RL.x.active) (AF.fullBoardAF 1 (H_reg RL.x.active)) hws'.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws'.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have T2 : sf_Tr qs (ofTreeShaved P t) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active)) hws'.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws'.2.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hxo : ∀ q ∈ RL.x.active.qubits, q ∈ RL.x.ownedQubits := fun q hq => List.mem_append_left _ hq
  have T3 := AFP12T.sf_Tr_modExp (qs := qs) P t hP hw hs4 (a := a) (x := RL.x.active)
    (fun q hq hqy => List.disjoint_left.mp hlay.exponent_data_disjoint (hxo q hq) (List.mem_append_left _ hqy))
    (fun q hq hqw => List.disjoint_left.mp hlay.exponent_work_disjoint (hxo q hq) (List.mem_append_left _ hqw))
    (fun q hq hqg => List.disjoint_left.mp hlay.exponent_data_disjoint (hxo q hq) (sf_grow_owned _ hqg))
    hws'.2.2.1
  have hMQ := sf16r2_KTrA_seqTq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) (IQFT RL.x) hws'.2.2
    (sf_macro_none _ _ hne3) _ _ hM hQ
    (hfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inl hq)))))
    (fun w hCl hW' => by
      obtain ⟨e, l⟩ := sf_hop_eqTq t hP T3 (sf_cl_mono (fun _b hb q hq => hb q (hSA hq)) hCl) hW'.1
      have hc2 := hW'.2
      rw [l] at hc2
      rw [e]
      exact ⟨sf_modExp_clTq t P hP RL a N hw hs4 hlay (j5Run σ p RL).lay hcc htI RL.x.active.qubits 0 hxo hws'.2.2.1 w hCl hW'.1, hc2⟩)
  have hall := sf16r2_KTrA_seq3Tq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (H_reg RL.x.active) (initY1 RL.data.active) ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)) hws'
    (sf_macro_none _ _ hne1) (sf_macro_none _ _ hne2) _ _ _ hh.1 hi.1 hMQ
    (hfoot _ (fun q hq => hsub q (Or.inl hq)))
    (hfoot _ (fun q hq => hsub q (Or.inr (Or.inl hq))))
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP subset_rfl T1 P1 hCl hW'.1
      have hc2 := hW'.2.1
      rw [l1] at hc2
      rw [e1]; exact ⟨cl1, hc2⟩)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP subset_rfl T1 P1 hCl hW'.1
      have hc2 := hW'.2.1
      rw [l1] at hc2
      obtain ⟨e2, l2, cl2⟩ := sf_hopTq t hP subset_rfl T2 P2 cl1 hc2
      have hc3 := hW'.2.2
      rw [l1, l2] at hc3
      rw [e1, e2]; exact ⟨cl2, hc3⟩)
  have hbud : sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      0 + 0 + (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) hws'.2.2.1 + sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (H_reg RL.x.active) ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x))) hws' (sf_macro_none _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (initY1 RL.data.active) ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)) hws'.2 (sf_macro_none _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) (IQFT RL.x) hws'.2.2 (sf_macro_none _ _ hne3)).1
    show sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)))) hws' = _
    rw [e1, e2, e3, hh.2, hi.2]
    ring
  rw [hbud]
  exact hall

theorem sf_gateTq (hmodExp : sf_modExp_corrStmtTq t) (hqft : sf16r2_KTrA_qft_StmtTq) :
    sf16r2_KTrA_gate_StmtTq t := by
  intro qs _ _ _ P hP σ p hσ inst m hK h hws
  have hsent := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hK).2
  have hW := (sf_N8_widthsTq t P inst m hK).2
  have hscr : 2 ≤ regSize (ReferenceAF.scratch (ofTreeShaved P t) inst m).active := by
    rw [h.scratch_width]; unfold cmpLtNWWidth; omega
  exact sf_gate_genTq t hmodExp hqft P hP σ p hσ (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) inst.a inst.N
    h.modMul h.step4Workspace (ReferenceAF.orderFindingSpaceLayout (ofTreeShaved P t) inst m) hW hscr hsent hws

end gatemain

end Shor.AF.SF16

-- ===== KickJ5N3.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

theorem sf_n3_semi_l2_oneTq : sf16r2_semi_l2_one_StmtTq t := by
  intro qs _ _ _ _ P hP σ p hσ inst m hK
  have hn := sf_n3_runState_norm_oneTq t (qs := qs) P σ p hσ inst m hK
  have hm := sf_n3_j5SemiclassicalGate_numMeasTq t P inst m
  have hP' : (ofTreeShaved P t).policy.Admissible := hP
  constructor
  · have h := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (j5TreeSemiclassicalK P t σ p inst m)
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (j5TreeSemiclassicalK P t σ p inst m).measureCount =
        regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active := by
      rw [← hm]
      exact sf_n3_measureCount_lowerMKTq _ _ _ _ _ _ _
    rw [hc] at h
    exact h
  · have h := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (ReferenceAF.j5TreeSemiclassical P t inst m)
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (ReferenceAF.j5TreeSemiclassical P t inst m).measureCount =
        regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active := by
      rw [← hm]
      exact sf_n3_measureCount_lowerM_mapUnitaryTq t _ _ _
    rw [hc] at h
    exact h

/-- The printed circuit from the zero ket is catalyst-clean. -/
theorem sf_n3_printed_cat_cleanTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m) (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    AFP12.sf_Cl qs (sf16r2_catSet (j5TreeCoherentRun P t σ p inst m).lay)
      (LowerGateClass.evalL (qs := qs) (sf_printedTq t P h.gate hws) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hcs := sf16r2_coh_start_proofTq t (qs := qs) P hP inst m h hws
  have hTr := AFP12T.sf_Tr_gate_AF (qs := qs) P t hP h hws (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hcs
  have e1 := PhaseProductLowerer.lowerGate_correctness qs (ofTreeShaved P t) hP
    (AF.fullBoardAF 1 h.gate) (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws)
    (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hTr.1
  have e : LowerGateClass.evalL (qs := qs) (sf_printedTq t P h.gate hws) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
      = qs.eval h.gate (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold sf_printedTq
    rw [e1]; exact hTr.2
  rw [e]
  have hno := AFP12.sf_noIdeal_orderFindingApprox (a := inst.a) (N := inst.N) (x := ReferenceAF.x (ofTreeShaved P t) inst m)
    (y := ReferenceAF.data (ofTreeShaved P t) inst m) (work := ReferenceAF.work (ofTreeShaved P t) inst m)
    (scratch := ReferenceAF.scratch (ofTreeShaved P t) inst m) (flag := ReferenceAF.flag (ofTreeShaved P t) inst m)
    h.modMul h.step4Workspace
  have hsub := sf16r2_writeSupport_subset _ hno
  have hdisj : _root_.Disjoint (sf16r2_catSet (j5TreeCoherentRun P t σ p inst m).lay) h.gate.sf_writeSupport := by
    rw [Set.disjoint_left]
    intro q hq hw
    have h1 := (sf_N7_layout_AFTq t P σ p inst m h).1 q (hsub hw)
    have h2 := (sf_N7_layout_AFTq t P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  exact AFP12.sf_pres_cl (AFP12.sf_pres_of_write hno hdisj)
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q))

/-- C5. -/
theorem sf_n3_coh_cat_invTq : sf16r2_coh_cat_inv_StmtTq t := by
  intro qs _ _ _ _ P hP σ p hσ inst m T h hws
  have hfit : LayoutFits (sf_catForm σ) p (j5TreeCoherentRun P t σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5TreeCoherentRun P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hfoot : ∀ q ∈ (j5TreeCoherentRun P t σ p inst m).lay.cat.qubits, q ∉ h.gate.qubitSupport := by
    intro q hq hq'
    have h1 := (sf_N7_layout_AFTq t P σ p inst m h).1 q hq'
    have h2 := (sf_N7_layout_AFTq t P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  have hxcat : ∀ q ∈ (j5TreeCoherentRun P t σ p inst m).lay.cat.qubits,
      q ∉ (ReferenceAF.x (ofTreeShaved P t) inst m).active.qubits := by
    intro q hq hq'
    have h1 := sf_layoutTop_gt (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) q
      (Or.inl (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hq'))
    have h2 := (sf_N7_layout_AFTq t P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  have hcl := sf_n3_printed_cat_cleanTq t (qs := qs) P hP σ p inst m h hws
  unfold probability_of_success
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  unfold MeasureClass.probMeas
  rw [hrun, sf16r2_printed_commTq t P _ h.gate hws hfoot]
  have hcl2 : AFP12.sf_Cl qs (sf16r2_catSet (j5TreeCoherentRun P t σ p inst m).lay)
      (MeasureClass.measProj (ReferenceAF.x (ofTreeShaved P t) inst m).active o
        (LowerGateClass.evalL (qs := qs) (sf_printedTq t P h.gate hws)
          (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
    refine AFP12.sf_cl_map (MeasureClass.measProj (ReferenceAF.x (ofTreeShaved P t) inst m).active o)
      (fun x y => map_add _ x y) (fun a x => map_smul _ a x) (fun b hb => ?_) hcl
    rw [MeasureClass.measProj_ket]
    split_ifs
    · exact CleanClosure.ket b hb
    · exact CleanClosure.zero
  change ‖MeasureClass.measProj (ReferenceAF.x (ofTreeShaved P t) inst m).active o
      (sf16r2_Att qs (sf_catForm σ) p (j5TreeCoherentRun P t σ p inst m).lay _)‖ ^ 2 = _
  rw [sf_n3_measProj_Att _ _ _ _ _ hxcat, sf16r2_Att_norm _ _ _ hfit _ hcl2]

end SF16

end AF

end Shor

-- ===== KickJ5Final.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF

namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **The coherent J5 kick certificate**, given `KTrA_qft`. -/
theorem j5_coherent_kick_of_qftTq (hq : SF16.sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) : KickCert.J5TreeCoherentKickCorrectStmt P t := by
  have hM : SF16.sf16r2_KTrA_macro_StmtTq := SF16.sf16r2_KTrA_macro_of_leafTq @SF16.sf_leaf_site_errorTq
  have h15 : SF16.sf_step15_corrStmtTq t := SF16.sf_step15Tq t @hM @hq
  have h234 : SF16.sf_step234_corrStmtTq t := SF16.sf_step234Tq t @hM @hq
  have hcore : SF16.sf_core_corrStmtTq t := SF16.sf_coreTq t @h15 @h234
  have hmod : SF16.sf_modExp_corrStmtTq t := SF16.sf_modExpTq t @hcore
  have hgate : SF16.sf16r2_KTrA_gate_StmtTq t := SF16.sf_gateTq t @hmod @hq
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK h hws
  have hKT := hgate (qs := qs) P hP σ p hσ inst m hK h hws
  have hcs := SF16.sf16r2_coh_start_proofTq t (qs := qs) P hP inst m h hws
  have hci := SF16.sf_n3_coh_cat_invTq t (qs := qs) P hP σ p hσ inst m T h hws
  have hps := SF16.sf16r2_coh_printed_success_proofTq t P hP qs m T hT inst h hws
  have hfit : LayoutFits (sf_catForm σ) p (j5TreeCoherentRun P t σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl qs (sf16r2_catSet (j5TreeCoherentRun P t σ p inst m).lay)
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5TreeCoherentRun P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hψ1 : ‖runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))‖ = 1 := by
    rw [hrun]
    change ‖sf16r2_Att qs (sf_catForm σ) p (j5TreeCoherentRun P t σ p inst m).lay
      (qs.ket (RegEncoding.zero (Basis := qs.Basis)))‖ = 1
    rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
    exact ket_norm_one qs _
  have hε : ‖LowerGateClass.evalL (qs := qs) (j5TreeCoherentK P t σ p h hws)
        (sf16r2_AttK qs (j5TreeCoherentRun P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) -
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P h.gate hws)
        (sf16r2_AttK qs (j5TreeCoherentRun P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))))‖ ≤
      epsOf p (ledgerUnits (j5TreeCoherentK P t σ p h hws .ledger)) *
        ‖qs.ket (RegEncoding.zero (Basis := qs.Basis))‖ :=
    hKT _ (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hcs
  rw [ket_norm_one qs, mul_one, ← hrun] at hε
  have hn1 : ‖LowerGateClass.evalL (qs := qs) (j5TreeCoherentK P t σ p h hws)
      (runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hψ1
  have hn2 : ‖LowerGateClass.evalL (qs := qs) (sf_printedTq t P h.gate hws)
      (runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hψ1
  have h2 := sf_N2_coherent_prob (qs := qs) (LowerGateClass.evalL (qs := qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1)) (ReferenceAF.x (ofTreeShaved P t) inst m).active
    (ord inst.a inst.N inst.coprime) (ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
    (sf_printedTq t P h.gate hws) (j5TreeCoherentK P t σ p h hws)
    (runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))
    (runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) hn2 hn1
  linarith

theorem j5_semiclassical_kick_ofTq (h_mj5 : SF16.sf16r2_MKTrA_j5_StmtTq t) (P : ShorLoweringPolicy) : KickCert.J5TreeSemiclassicalKickCorrectStmt P t := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK RL
  have h16 := h_mj5 (qs := qs) P hP σ p hσ inst m hK
  have h17 := SF16.sf_n3_semi_l2_oneTq t (qs := qs) P hP σ p hσ inst m hK
  have h17b := SF16.sf_n3_semi_printed_successTq t (qs := qs) P hP σ p hσ m T hT inst hK
  have h3 := sf_N3_measured_prob (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
    (ord inst.a inst.N inst.coprime)
    (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active) rfl
    ((j5TreeSemiclassicalK P t σ p inst m).eval
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))
    ((ReferenceAF.j5TreeSemiclassical P t inst m).eval
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))
    h17.1 h17.2 _ h16
  exact le_trans (sub_le_sub_right h17b _) h3

end AF

end Shor

-- ===== KickJ5Q.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ### N1, N2, N3, N4: plan bookkeeping -/

section N4

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N4

/-! ### N8, N6: the twiddle leaf -/

/-! ### Stage 3: frame — a stream not naming `p` is blind to the bit at `p` -/

/-! ### Stage 4: the run without a clean transient -/

/-! ### Stage 5: the diagonal action without `bit tc b = false` and without `tc ∉ cat ∪ car` -/

/-! ### Stage 6: N8 -/

/-! ### N5: the plan invariant -/

/-! ### N7 and the main theorem -/

end Shor.AF.SF16

-- ===== KickJ5M.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section m16

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

omit [MeasureClass qs] in
/-- **N3 (core round facts, from `hcore`).** For the multiplier `U j` of the semiclassical circuit
(`semiclassicalMultipliers`), control `c` in the exponent register: (a) `KTrA` with budget `sf_budgetTq`;
(b) the printed and the lowered circuit agree on clean workspace states and preserve `Cl (T_H ∪ Cat)`.
Use: `hcore` instantiated as in `sf_modExpTq t` (`hl`, `hcs`, `hcy`, `hcw`, `hcg` from `hlay`), and `sf_core_hopTq t`. -/
theorem sf_m16_core_roundTq (hcore : sf_core_corrStmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N c m' : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hW : sf_widthsOK RL) (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hscr : 2 ≤ regSize RL.scratch.active) (hctrl : c ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel)
    (j : ℕ)
    (hws : (ofTreeShaved P t).GateWorkspaceOK
      (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL)
        (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws) ∧
    ∀ w : qs.State,
      AFP12.sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs
        (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws w →
      LowerGateClass.evalL (qs := qs) (((ofTreeShaved P t).lowerGate
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws)) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws) w ∧
      AFP12.sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
        (LowerGateClass.evalL (qs := qs) (((ofTreeShaved P t).lowerGate
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws)) w) := by
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hcy : c ∉ RL.data.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hctrl (List.mem_append_left _ h)
  have hcw : c ∉ RL.work.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_work_disjoint hctrl (List.mem_append_left _ h)
  have hcg : c ∉ (RL.data.grow 1).active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hctrl (sf_grow_owned _ h)
  have hcs : c ∉ RL.scratch.ownedQubits := fun h =>
    List.disjoint_left.mp hlay.exponent_scratch_disjoint hctrl h
  have hl : ModMulCoreLayout RL.data RL.work RL.flag c := by
    refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hctrl h,
      fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hctrl h, fun h => hlay.flag_outside_exponent (h ▸ hctrl)⟩
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have hws0 : (ofTreeShaved P t).GateWorkspaceOK
      (CmodMulInPlaceCore ((a ^ 2 ^ (m' - 1 - j)) % N) N c RL.data RL.work RL.scratch RL.flag hw hs4) := hws
  refine ⟨?_, ?_⟩
  · exact hcore (qs := qs) P hP σ p hσ RL ((a ^ 2 ^ (m' - 1 - j)) % N) N c hw hs4 hl hcs hcy hcw hcg hscr hW hlay
      hctrl hsent hws0
  · intro w hCl hcl
    obtain ⟨he, hc5⟩ := sf_core_hopTq t (qs := qs) P hP RL ((a ^ 2 ^ (m' - 1 - j)) % N) N c hw hs4 hl hcs hcy hcw hcg hlay
      (j5Run σ p RL).lay hcc htI hws0 w hCl hcl
    exact ⟨he.symm, by have h := hc5; rw [he] at h; exact h⟩

/-! ### helpers for N4 -/

/-- **N4(i) (rounds preserve cleanliness; generic in `U`).** For `H c` (N2) and every `U j` (N3b), the lowered
rounds and the printed rounds agree on `Cl (T ∪ Cat)` states with clean workspace, and keep `Cl (T ∪ Cat)`.
Use: induct on `n`; `sf_pres_of_write` + `lowerGate_correctness` for `H c`; `sf_MPres_*`, `lowerM_eval` for
`ffPhase`/`measureReset`; the hypothesis `hUb` for `U j`. -/
theorem sf_m16_rounds_clTq (P : ShorLoweringPolicy) (hP : P.Admissible) (k : KRun) (T : Set ℕ)
    (c Λ : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay) (_hcΛ : c < Λ)
    (_hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (_hUΛ : ∀ j, ∀ q ∈ (U j).qubitSupport, q < Λ)
    (hUb : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P (U j) hw) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofTreeShaved P t) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n)))
    (ψ : MState qs) (hψ : ∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r))
    (hcs : MWorkspaceCleanState qs (ofTreeShaved P t) (readoutRounds U c n) hws ψ) :
    ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n)) hws').eval ψ =
        ((ofTreeShaved P t).lowerM (readoutRounds U c n) hws).eval ψ ∧
      ∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (((ofTreeShaved P t).lowerM (readoutRounds U c n) hws).eval ψ r) := by
  have hS : c ∉ T ∪ sf16r2_catSet k.lay := fun h => h.elim hcT hcC
  exact sf_m16_h_agree_roundsTq t (qs := qs) P hP (T ∪ sf16r2_catSet k.lay) c hS U hUb n hws hws' ψ hψ hcs

theorem sf_m16_h_seq_MKTrAsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (Λ : ℕ) (hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (a b : MGate)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ba bb : ℝ) (hsupp : ∀ q ∈ a.qubitSupport, q < Λ)
    (ha : sf_n3_MKTrAsTq qs P t k 1 cls T a hws.1 hwa' ba) (hb : sf_n3_MKTrAsTq qs P t k 1 cls T b hws.2 hwb' bb)
    (hag : sf_m16_h_AgreeTq t (qs := qs) P (T ∪ sf16r2_catSet k.lay) a hws.1 hwa') :
    sf_n3_MKTrAsTq qs P t k 1 cls T (MGate.seq a b) hws hws' (ba + bb) := by
  refine sf_n3_MKTrAs_seqTq P hP t k 1 cls T T a b hws hwa' hwb' ba bb ha hb ?_ ?_ hws'
  · intro q hq hq'
    have h1 := sf16r2_lowerM_supportTq t P _ hwa' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support a h1
    have := hsupp q h2
    have := hCat q hq
    omega
  · intro ψ hψ hc
    obtain ⟨e, c⟩ := hag ψ hψ hc.1
    rw [e]
    exact ⟨c, hc.2⟩

/-- **N4(ii) (rounds `MKTrAs`; generic in `U`).** Sum of the multiplier budgets (as `budgetM`, which N1 splits).
Use: induct on `n`, unfold `readoutRounds` to the `seq` chain; `sf_n3_MKTrAs_seqTq` with `T1 = T2 = T` (`_hT2` from
`sf_m16_rounds_clTq t` and `hwcs.2`; `_hfoot` from `sf16r2_lowerM_supportTq t`, `sf16r2_mapUnitary_support`,
`sf16r2_fba_support` and `hUΛ`, `hCat`); `sf_n3_MKTrAs_unitaryTq` (N2, `hUa`); `sf_n3_MKTrAs_measTq`. -/
theorem sf_m16_rounds_MKTrAsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c Λ : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay) (hcΛ : c < Λ)
    (hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (hUΛ : ∀ j, ∀ q ∈ (U j).qubitSupport, q < Λ)
    (hH : ∀ hw : (ofTreeShaved P t).GateWorkspaceOK (Gate.H c),
      sf16r2_KTrATq qs P t k 1 cls T (Gate.H c) hw 0 ∧ sf_budgetTq P t k 1 cls (Gate.H c) hw = 0)
    (hUa : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)),
      sf16r2_KTrATq qs P t k 1 cls T (U j) hw (sf_budgetTq P t k 1 cls (U j) hw))
    (hUb : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P (U j) hw) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofTreeShaved P t) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n))) :
    sf_n3_MKTrAsTq qs P t k 1 cls T (readoutRounds U c n) hws hws'
      (sf_m16_budgetMTq P t k 1 cls (readoutRounds U c n) hws) := by
  have hS : c ∉ T ∪ sf16r2_catSet k.lay := fun h => h.elim hcT hcC
  have hsupp := sf_m16_h_support_rounds c Λ U hcΛ hUΛ
  have hid : ∀ hw : (ofTreeShaved P t).GateWorkspaceOK Gate.id,
      sf16r2_KTrATq qs P t k 1 cls T Gate.id hw 0 ∧ sf_budgetTq P t k 1 cls Gate.id hw = 0 := by
    intro hw
    have e : ∀ k' : KRun, lowerGateK P t (ofTreeShaved P t) k' 1 cls Gate.id hw = sf_printedTq t P Gate.id hw :=
      fun _ => rfl
    refine ⟨sf16r2_KTrA_of_eqTq P t k 1 cls T _ hw (e k), ?_⟩
    unfold sf_budgetTq
    rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero _ (fun h => by
      simpa [Gate.qubitSupport] using sf_printed_foot_subTq t P _ hw sentinel h)]
    simp [epsOf]
  have hsH : ∀ q ∈ (MGate.unitary (Gate.H c)).qubitSupport, q < Λ := by
    intro q hq
    simp only [MGate.qubitSupport, Gate.qubitSupport, Set.mem_singleton_iff] at hq
    rw [hq]; exact hcΛ
  induction n with
  | zero =>
    have e : sf_m16_budgetMTq P t k 1 cls (readoutRounds U c 0) hws = 0 :=
      (sf_m16_budgetM_unitaryTq P t k 1 cls Gate.id hws).trans (hid hws).2
    rw [e]
    exact sf_n3_MKTrAs_unitaryTq P t k 1 cls T Gate.id hws hws' 0 (hid hws).1
  | succ n ih =>
    have hsF : ∀ q ∈ (MGate.ffPhase c n).qubitSupport, q < Λ := by
      intro q hq
      simp only [MGate.qubitSupport, Set.mem_singleton_iff] at hq
      rw [hq]; exact hcΛ
    have e : sf_m16_budgetMTq P t k 1 cls (readoutRounds U c (n + 1)) hws =
        sf_m16_budgetMTq P t k 1 cls (readoutRounds U c n) hws.1 +
          (0 + (sf_budgetTq P t k 1 cls (U n) hws.2.2.1 + (0 + (0 + 0)))) := by
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws).trans ?_
      refine congrArg₂ (· + ·) rfl ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.1).trans (hH _).2) ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.2.1) ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_measTq P t k 1 cls c n trivial hws.2.2.2.1).2 ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2.2.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.2.2.2.1).trans (hH _).2) ?_
      exact (sf_m16_budgetM_measTq P t k 1 cls c n hws.2.2.2.2.2 trivial).1
    rw [e]
    have m5 := sf_m16_h_seq_MKTrAsTq P hP t k cls T Λ hCat (MGate.unitary (Gate.H c)) (MGate.measureReset c)
      hws.2.2.2.2 hws'.2.2.2.2.1 hws'.2.2.2.2.2 hws'.2.2.2.2 0 0 hsH
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.2.2.2.1 hws'.2.2.2.2.1 0 (hH _).1)
      (sf_n3_MKTrAs_measTq P t k 1 cls T c n hws.2.2.2.2.2 hws'.2.2.2.2.2 trivial trivial hcT hcC).1
      (sf_m16_h_agree_HTq t P hP _ c hS _ _)
    have m4 := sf_m16_h_seq_MKTrAsTq P hP t k cls T Λ hCat (MGate.ffPhase c n)
      (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))
      hws.2.2.2 hws'.2.2.2.1 hws'.2.2.2.2 hws'.2.2.2 0 (0 + 0) hsF
      (sf_n3_MKTrAs_measTq P t k 1 cls T c n trivial trivial hws.2.2.2.1 hws'.2.2.2.1 hcT hcC).2 m5
      (sf_m16_h_agree_ffTq t P hP _ c n _ _)
    have m3 := sf_m16_h_seq_MKTrAsTq P hP t k cls T Λ hCat (MGate.unitary (U n))
      (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c)))
      hws.2.2 hws'.2.2.1 hws'.2.2.2 hws'.2.2 _ (0 + (0 + 0)) (hUΛ n)
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.2.1 hws'.2.2.1 _ (hUa n _)) m4
      (sf_m16_h_agree_UTq t P hP _ _ _ _ (hUb n hws.2.2.1))
    have m2 := sf_m16_h_seq_MKTrAsTq P hP t k cls T Λ hCat (MGate.unitary (Gate.H c))
      (MGate.seq (MGate.unitary (U n))
        (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))))
      hws.2 hws'.2.1 hws'.2.2 hws'.2 0 _ hsH
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.1 hws'.2.1 0 (hH _).1) m3
      (sf_m16_h_agree_HTq t P hP _ c hS _ _)
    exact sf_m16_h_seq_MKTrAsTq P hP t k cls T Λ hCat _ _ hws hws'.1 hws'.2 hws' _ _ (hsupp n)
      (ih hws.1 hws'.1) m2 (sf_m16_h_agree_roundsTq t P hP _ c hS U hUb n _ _)

open AFP12 in
/-- Generic-layout form of N5 (helper). -/
theorem sf_m16_h_gateTq (hcore : sf_core_corrStmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N c m' : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hscr : 2 ≤ regSize RL.scratch.active) (hsent : layoutTop RL < sentinel)
    (hc : c ∈ RL.x.active.qubits)
    (hws : MWorkspaceOK (ofTreeShaved P t)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4))) :
    sf_n3_MKTrAsTq qs P t (j5Run σ p RL) 1 (j5Classifier RL)
      (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws hws'
      (sf_m16_budgetMTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws) := by
  have hP' : (ofTreeShaved P t).policy.Admissible := hP
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hcxo : c ∈ RL.x.ownedQubits := List.mem_append_left _ hc
  have hcΛ : c < layoutTop RL := sf_layoutTop_gt RL c (Or.inl hcxo)
  have hcT : c ∉ sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL := fun h => hdX c hc (Or.inl h)
  have hcC : c ∉ sf16r2_catSet (j5Run σ p RL).lay := fun h => hdX c hc (Or.inr h)
  have hCat : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q :=
    fun q hq => hcc q (List.mem_append_left _ hq)
  have hUΛ : ∀ j, ∀ q ∈ (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j).qubitSupport,
      q < layoutTop RL := fun j q hq => sf_core_supp_lt RL _ N c hw hs4 hcxo q hq
  have hH := fun hw' => sf_m16_H_atomTq (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) c (by omega) hw'
  have hUa := fun j hw' => (sf_m16_core_roundTq t (qs := qs) hcore P hP σ p hσ RL a N c m' hw hs4 hW hlay hscr hcxo hsent j hw').1
  have hUb := fun j hw' => (sf_m16_core_roundTq t (qs := qs) hcore P hP σ p hσ RL a N c m' hw hs4 hW hlay hscr hcxo hsent j hw').2
  have hR := sf_m16_rounds_MKTrAsTq (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) c (layoutTop RL)
    (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4)
    hcT hcC hcΛ hCat hUΛ hH hUa hUb m' hws.2 hws'.2
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hi := sf_initY1_zeroTq (qs := qs) P hP t (j5Run σ p RL) (j5Classifier RL) (fun _ _ _ => rfl)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.data.active hws.1 hn2
  have P2 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (initY1 RL.data.active) :=
    sf_pres_of_write (by simp only [initY1]; split <;> trivial)
      (sf_disjA RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI _
        (fun q hq => Or.inl (List.mem_append_left _ (sf_initY1_writeSupport _ hq))))
  have T2 : sf_Tr qs (ofTreeShaved P t) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active)) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hMT := sf_MTr_unitary (qs := qs) (L := ofTreeShaved P t) hws.1
    (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1) T2
  have ha := sf_n3_MKTrAs_unitaryTq (qs := qs) P t (j5Run σ p RL) 1 (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (initY1 RL.data.active) hws.1
    (hws'.1) 0 hi.1
  have hfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ ((ofTreeShaved P t).lowerM
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))) hws'.1).lowSupport := by
    intro q hq h
    have h1 := sf16r2_lowerM_supportTq t P _ hws'.1 q h
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    have h3 := Readout.initY1_qubitSupport _ h2
    have h4 := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ h3)))
    have h5 := hCat q hq
    omega
  have hT2 : ∀ ψ : MState qs, (∀ r, sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪
        sf16r2_catSet (j5Run σ p RL).lay) (ψ r)) →
      MWorkspaceCleanState qs (ofTreeShaved P t)
        (MGate.seq (MGate.unitary (initY1 RL.data.active))
          (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m')) hws ψ →
        (∀ r, sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ r)) ∧
        MWorkspaceCleanState qs (ofTreeShaved P t)
          (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws.2
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ) := by
    intro ψ hψ hwcs
    obtain ⟨c1, e1⟩ := hMT ψ hψ hwcs.1
    have l1 : ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ c1
    have l2 : ((ofTreeShaved P t).lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ =
        (MGate.unitary (initY1 RL.data.active)).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ hwcs.1
    have l3 : ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        ((ofTreeShaved P t).lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ :=
      l1.trans (e1.trans l2.symm)
    refine ⟨?_, ?_⟩
    · intro r
      have l4 := l1.trans e1
      rw [l4]
      exact sf_pres_cl P2 (hψ r)
    · rw [l3]; exact hwcs.2
  have hseq := sf_n3_MKTrAs_seqTq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
    (MGate.unitary (initY1 RL.data.active))
    (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m')
    hws hws'.1 hws'.2 0 _ ha hR hfoot hT2 hws'
  have hb : sf_m16_budgetMTq P t (j5Run σ p RL) 1 (j5Classifier RL)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      0 + sf_m16_budgetMTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws.2 := by
    have h := sf_m16_budgetM_seqTq P t (j5Run σ p RL) 1 (j5Classifier RL)
      (MGate.unitary (initY1 RL.data.active))
      (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws
    have hu := sf_m16_budgetM_unitaryTq P t (j5Run σ p RL) 1 (j5Classifier RL) (initY1 RL.data.active) hws.1
    rw [hu, hi.2] at h
    exact h
  rw [hb]
  exact hseq

/-- **N5 (whole semiclassical gate).** `initY1 ;; rounds`: `MKTrAs` on the invariant `T_H` with the
`budgetM` of the gate. Use: `sf_n3_MKTrAs_seqTq` with `sf_initY1_zeroTq` (support below `layoutTop`, `Pres` of
`initY1`, as `P2` in `sf_gate_genTq t`) and `sf_m16_rounds_MKTrAsTq` with `U := semiclassicalMultipliers ..` fed by
`sf_m16_core_roundTq t`; layout facts from `sf_N8_widthsTq t`, `sf16r2_layoutTop_lt_sentinelTq t`, `referenceSemiclassicalWorkspaceOK`. -/
theorem sf_m16_gate_MKTrAsTq (hcore : sf_core_corrStmtTq t) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m)
    (hws : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.j5SemiclassicalGate P inst m))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m))) :
    sf_n3_MKTrAsTq qs P t (j5TreeSemiclassicalRunQ P t σ p inst m) 1
      (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
      (sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)
          (j5TreeSemiclassicalRunQ P t σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
      (ReferenceAF.j5SemiclassicalGate P inst m) hws hws'
      (sf_m16_budgetMTq P t (j5TreeSemiclassicalRunQ P t σ p inst m) 1
        (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
        (ReferenceAF.j5SemiclassicalGate P inst m) hws) := by
  have hsent := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hK).1
  have hW := (sf_N8_widthsTq t P inst m hK).1
  have hscr : 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]
    unfold Reference.referenceScratchWidth; omega
  have hc : PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m ∈
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits := by
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m]
    exact List.mem_cons_self ..
  have key := sf_m16_h_gateTq t (qs := qs) hcore P hP σ p hσ
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofTreeShaved P t) inst m)
    hW hscr hsent
    hc hws hws'
  exact key

end m16

/-- The claim from the core multiplier statement: N5 then N6 for every instance. -/
theorem sf_m16_MKTrA_j5_of_coreTq (hcore : sf_core_corrStmtTq t) : sf16r2_MKTrA_j5_StmtTq t := by
  intro qs _ _ _ _ P hP σ p hσ inst m hK
  have hws : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.j5SemiclassicalGate P inst m) :=
    PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _
  have hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)) :=
    ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _
      (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _ hws
  exact sf_m16_assemblyTq t P hP σ p hσ inst m hK hws hws'
    (sf_m16_gate_MKTrAsTq t hcore P hP σ p hσ inst m hK hws hws')

/-- The claim from the open kicked-QFT node (`hcore` from `sf_coreTq t (sf_step15Tq t ..) (sf_step234Tq t ..)`). -/
theorem sf_m16_MKTrA_j5_of_qftTq (hqft : sf16r2_KTrA_qft_StmtTq) : sf16r2_MKTrA_j5_StmtTq t := by
  have hM : sf16r2_KTrA_macro_StmtTq := sf16r2_KTrA_macro_of_leafTq @sf_leaf_site_errorTq
  intro qs _ _ _ _
  exact sf_m16_MKTrA_j5_of_coreTq t (sf_coreTq t (sf_step15Tq t hM hqft) (sf_step234Tq t hM hqft))

end Shor.AF.SF16

namespace Shor
namespace AF

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-- **The tree's coherent J5 kick certificate.** -/
theorem j5_tree_coherent_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    KickCert.J5TreeCoherentKickCorrectStmt P t :=
  j5_coherent_kick_of_qftTq t @SF16.sf_qk_mainTq P

/-- **The tree's semiclassical J5 kick certificate.** -/
theorem j5_tree_semiclassical_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    KickCert.J5TreeSemiclassicalKickCorrectStmt P t :=
  j5_semiclassical_kick_ofTq t (SF16.sf_m16_MKTrA_j5_of_qftTq t @SF16.sf_qk_mainTq) P

end AF
end Shor
