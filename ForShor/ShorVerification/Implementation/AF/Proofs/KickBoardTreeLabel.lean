import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Label
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTree

/-!
# The tree's kick board peaks against the printed full-board label (lane G; K2's `KickBoardK2Label`, the tree twin)

Lane Q's `AF.j5_tree_semiclassical_kick_peak` / `j5_tree_coherent_kick_peak` (Q20b) are K19's tree statements for
every policy and tree. As K2's `j5Semi_label` / `j5Coh_label` do for the policy board, this module proves that the
printer's rule (`KickBoardQ.covered`: one form on every scope, `4 ≤ W ≤ 64`, `stmtQ = Q`) is sound on the tree board:
the printed scope map is a leaf's (`k2_stmtForm_spec`, `k2_leaf_of_form`, board-independent), so the tree statements'
circuit is the printed one at the printed `W, g`, and its peak is the printed `Q`. The coherent figure is the
benchmark width's (`referenceXWidth inst = 4095`; one more above it, `j5TreeCoh_label_4096`). The same for the tree's
plain hybrid (Q20b v2: `AF.tree_hybrid_measured_kick_peak`, `tree_hybrid_coherent_kick_peak`; coherent at odd `N`).
-/

set_option autoImplicit false

namespace Shor
namespace AF
namespace KickBoardQ

open KickForm KickLower KickCert KickBoards PhaseProductLowerer

/-- **The tree's semiclassical J5 label is sound.** -/
theorem j5TreeSemi_label (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    (j5TreeSemiclassicalK P t σ p inst Reference.m2048).peakQubitsFor P.negation
        (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
          RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run σ p RL).lay.cat) =
      stmtQ .treeJ5Semi f p.W := by
  obtain ⟨hall, hf, hneg⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact j5_tree_semiclassical_kick_peak P t hP (hneg rfl) l f p hl hW4 hW64 inst hN

/-- **The tree's coherent J5 label, any instance.** -/
theorem j5TreeCoh_label_any (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 8795 + catW f p.W + max 3 (2 + carW f p.W) := by
  obtain ⟨hall, hf, hneg⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact j5_tree_coherent_kick_peak P t hP (hneg rfl) l f p hl hW4 hW64 inst hN h hws

/-- **The tree's coherent J5 label is sound** at the benchmark's exponent width (`referenceXWidth inst = 4095`). -/
theorem j5TreeCoh_label (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hx : Reference.referenceXWidth inst = rounds)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeJ5Coh f p.W := by
  rw [j5TreeCoh_label_any P hP t plain σ f hσ p hW4 hW64 inst hN h hws, hx]
  rfl

/-- Above the benchmark's width the tree's coherent J5 circuit peaks one qubit over the printed `stmtQ`. -/
theorem j5TreeCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeJ5Coh f p.W + 1 := by
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  have hne : Reference.referenceXWidth inst ≠ rounds := fun e => hx ((k2_xW_rounds_iff inst hN).1 e)
  have h4096 : Reference.referenceXWidth inst = 4096 := by
    unfold Reference.referenceXWidth at hb ⊢; unfold rounds at hne
    unfold Reference.referenceXWidth at hne
    omega
  rw [j5TreeCoh_label_any P hP t plain σ f hσ p hW4 hW64 inst hN h hws, h4096]
  cases f <;> simp only [stmtQ, stmtCatW, stmtCarW, rounds, catW, carW] <;> omega

/-- **A covered printed tree semiclassical choice** (`covered`'s conditions, minus the theorem's name): the printed
tree circuit at Lean's `W, g` peaks at the printed `Q`. -/
theorem j5TreeSemi_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .treeJ5Semi) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .treeJ5Semi f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    (j5TreeSemiclassicalK P t σ k.p inst Reference.m2048).peakQubitsFor P.negation
        (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
          RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run σ k.p RL).lay.cat) = k.Q := by
  have hc : k.circuit = .j5 := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact j5TreeSemi_label P hP t plain σ f hσ k.p hW4 hW64 inst hN

/-- **A covered printed tree coherent choice**: the printed tree circuit at Lean's `W, g` peaks at the printed `Q`,
on every instance whose exponent register has the benchmark's width. -/
theorem j5TreeCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .treeJ5Coh) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .treeJ5Coh f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hx : Reference.referenceXWidth inst = rounds)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t σ k.p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  have hc : k.circuit = .j5 := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact j5TreeCoh_label P hP t plain σ f hσ k.p hW4 hW64 inst hN hx h hws

/-! ## The tree's hybrid boards (lane Q's Q20b v2: `AF.tree_hybrid_{measured,coherent}_kick_peak`) -/

open IR.HRSHybrid.ShaveKick

/-- **The tree's measured hybrid label is sound** (the plain hybrid: `stmtForm` takes `plainHybrid`). -/
theorem treeHybMeas_label (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afTreeMeasuredHybridK P t σ p inst Reference.m2048).peakQubitsFor P.negation
        (measuredBaseKTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeHybMeas f p.W := by
  obtain ⟨hall, hf, -⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact tree_hybrid_measured_kick_peak P t hP l f p hl hW4 hW64 inst hN

/-- **The tree's coherent hybrid label, any odd instance.** -/
theorem treeHybCoh_label_any (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afTreeCoherentHybridK P t σ p inst Reference.m2048 hq).peakQubitsFor P.negation
        (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  obtain ⟨hall, hf, -⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact tree_hybrid_coherent_kick_peak P t hP l f p hl hW4 hW64 inst hN hodd hq

/-- **The tree's coherent hybrid label is sound** at the benchmark's exponent width. -/
theorem treeHybCoh_label (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afTreeCoherentHybridK P t σ p inst Reference.m2048 hq).peakQubitsFor P.negation
        (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeHybCoh f p.W := by
  rw [treeHybCoh_label_any P hP t plain σ f hσ p hW4 hW64 inst hN hodd hq, hx]
  rfl

/-- Above the benchmark's width the tree's coherent hybrid peaks one qubit over the printed `stmtQ`. -/
theorem treeHybCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (plain : Bool)
    (σ : KScopes) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afTreeCoherentHybridK P t σ p inst Reference.m2048 hq).peakQubitsFor P.negation
        (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeHybCoh f p.W + 1 := by
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  have hne : Reference.referenceXWidth inst ≠ rounds := fun e => hx ((k2_xW_rounds_iff inst hN).1 e)
  have h4096 : Reference.referenceXWidth inst = 4096 := by
    unfold Reference.referenceXWidth at hb ⊢; unfold rounds at hne
    unfold Reference.referenceXWidth at hne
    omega
  rw [treeHybCoh_label_any P hP t plain σ f hσ p hW4 hW64 inst hN hodd hq, h4096]
  cases f <;> simp only [stmtQ, stmtCatW, stmtCarW, rounds, catW, carW] <;> omega

/-- **A covered printed tree measured-hybrid choice**: the printed circuit at Lean's `W, g` peaks at the printed `Q`. -/
theorem treeHybMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .treeHybMeas) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .treeHybMeas f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afTreeMeasuredHybridK P t σ k.p inst Reference.m2048).peakQubitsFor P.negation
        (measuredBaseKTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  have hc : k.circuit = .hybrid := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact treeHybMeas_label P hP t plain σ f hσ k.p hW4 hW64 inst hN

/-- **A covered printed tree coherent-hybrid choice**, at the benchmark's exponent width, odd `N`. -/
theorem treeHybCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .treeHybCoh) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .treeHybCoh f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afTreeCoherentHybridK P t σ k.p inst Reference.m2048 hq).peakQubitsFor P.negation
        (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
          regQubitSet (treeHybridRun P t σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  have hc : k.circuit = .hybrid := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact treeHybCoh_label P hP t plain σ f hσ k.p hW4 hW64 inst hN hodd hx hq

end KickBoardQ
end AF
end Shor
