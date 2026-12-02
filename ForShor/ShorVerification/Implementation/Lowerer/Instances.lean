import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Compiler.Main

/-!
# The two instances of the abstract lowerer

* At `PhaseProductLowerer.ofPolicy P` the generic chain is upstream's: the
  workspace predicates are equivalent and the lowered circuit is the same
  `LowGate` (`PhaseProductLowerer.ofPolicy_lowerGate`).
* At `PhaseProductLowerer.ofTree P t` the generic correctness theorem is the
  compiler's correctness for a tree (`Tree.lowerGate_correct`), and
  `Tree.submission_lowerGate_correct` is it at a tree submission.
-/

namespace Shor

open Gate Operations

namespace PhaseProductLowerer

/-! =========================================================
    The policy instance is upstream's chain
========================================================= -/

/-- The unsigned phase-product plan at the policy instance is upstream's. -/
theorem ofPolicy_phaseProdUsingPlan (P : ShorLoweringPolicy) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    (ofPolicy P).phaseProdUsingPlan phi ws = Policy.phaseProdUsingPlan P phi ws := rfl

/-- The QFT plan at the policy instance is upstream's. -/
theorem ofPolicy_qftPlan (P : ShorLoweringPolicy) (r xWork zWork : Reg)
    (h : (ofPolicy P).QFTWorkspaceOK r xWork zWork)
    (h' : Policy.QFTWorkspaceOK P r xWork zWork) :
    (ofPolicy P).qftPlan r xWork zWork h = Policy.qftPlan P r xWork zWork h' := by
  by_cases hzero : regSize r = 0
  · unfold qftPlan Policy.qftPlan
    simp only [hzero, ↓reduceDIte]
    rfl
  · by_cases hone : regSize r = 1
    · unfold qftPlan Policy.qftPlan
      simp only [hone, ↓reduceDIte]
      rfl
    · have hlarge : 2 ≤ regSize r := by omega
      have hright := ofPolicy_qftPlan P (rightReg r) xWork zWork (h.right hlarge) (h'.right hlarge)
      have hleft := ofPolicy_qftPlan P (leftReg r) xWork zWork (h.left hlarge) (h'.left hlarge)
      rw [qftPlan, Policy.qftPlan]
      simp only [hzero, hone, ↓reduceDIte]
      rw [hright, hleft]
      rfl
termination_by regSize r
decreasing_by
  · have hhalfPos : 0 < regSize r / 2 := Nat.div_pos (by omega) (by decide)
    have hright : regSize r - regSize r / 2 < regSize r := Nat.sub_lt (by omega) hhalfPos
    simpa [rightReg, halfSplitPoint] using hright
  · have hleft : regSize r / 2 < regSize r := Nat.div_lt_self (by omega) (by decide)
    simpa [leftReg, halfSplitPoint] using hleft

/-- The lowered QFT at the policy instance is upstream's. -/
theorem ofPolicy_lowerQFT (P : ShorLoweringPolicy) (r : ExtReg)
    (hworkspace : Policy.QFTReserveOK P r) :
    (ofPolicy P).lowerQFT r hworkspace = Policy.lowerQFT P r hworkspace := by
  unfold lowerQFT Policy.lowerQFT reserveQftPlan Policy.reserveQftPlan
  exact congrArg lowerQFTPlan
    (ofPolicy_qftPlan P r.active (Policy.qftXWork P r) (Policy.qftZWork P r)
      hworkspace.explicitWorkspace hworkspace.explicitWorkspace)

/-- The workspace condition at the policy instance is upstream's. -/
theorem ofPolicy_gateWorkspaceOK_iff (P : ShorLoweringPolicy) :
    ∀ G : Gate, (ofPolicy P).GateWorkspaceOK G ↔ Policy.GateWorkspaceOK P G := by
  intro G
  induction G with
  | seq U V ihU ihV =>
      simp only [GateWorkspaceOK, Policy.GateWorkspaceOK]
      rw [ihU, ihV]
  | adj U ihU =>
      simp only [GateWorkspaceOK, Policy.GateWorkspaceOK]
      rw [ihU]
  | QFT r => exact Iff.rfl
  | SignedPhaseProd phi x z => exact workspaceOKOf_policy_iff
  | CSignedPhaseProd ctrl phi x z => exact cWorkspaceOKOf_policy_iff
  | _ => exact Iff.rfl

/-- **The generic chain specializes to upstream's.** At the policy instance,
the lowered circuit is the same `LowGate` as `Policy.lowerGate`, for any
proofs of the two (equivalent) workspace conditions. -/
theorem ofPolicy_lowerGate (P : ShorLoweringPolicy) :
    ∀ (G : Gate) (h : (ofPolicy P).GateWorkspaceOK G) (h' : Policy.GateWorkspaceOK P G),
      (ofPolicy P).lowerGate G h = Policy.lowerGate P G h' := by
  intro G
  induction G with
  | seq U V ihU ihV =>
      intro h h'
      simp only [lowerGate, Policy.lowerGate]
      rw [ihU h.1 h'.1, ihV h.2 h'.2]
  | adj U ihU =>
      intro h h'
      simp only [lowerGate, Policy.lowerGate]
      rw [ihU h h']
  | QFT r =>
      intro h h'
      simp only [lowerGate, Policy.lowerGate]
      exact ofPolicy_lowerQFT P r h'
  | idealCtrlModMul c N data ctrl =>
      intro h
      exact (h : False).elim
  | _ =>
      intro h h'
      rfl

/-- `ofPolicy_lowerGate` with the upstream workspace proof derived. -/
theorem ofPolicy_lowerGate' (P : ShorLoweringPolicy) (G : Gate)
    (h : (ofPolicy P).GateWorkspaceOK G) :
    (ofPolicy P).lowerGate G h
      = Policy.lowerGate P G ((ofPolicy_gateWorkspaceOK_iff P G).mp h) :=
  ofPolicy_lowerGate P G h _

/-- The clean-state condition at the policy instance is upstream's, for any proofs of the two
(equivalent) workspace conditions. -/
theorem ofPolicy_gateWorkspaceCleanState_iff (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] (P : ShorLoweringPolicy) :
    ∀ (G : Gate) (h : (ofPolicy P).GateWorkspaceOK G) (h' : Policy.GateWorkspaceOK P G)
      (ψ : qs.State),
      (ofPolicy P).GateWorkspaceCleanState qs G h ψ ↔ Policy.GateWorkspaceCleanState qs P G h' ψ := by
  intro G
  induction G with
  | seq U V ihU ihV =>
      intro h h' ψ
      simp only [GateWorkspaceCleanState, Policy.GateWorkspaceCleanState]
      rw [ihU h.1 h'.1 ψ, ofPolicy_lowerGate P U h.1 h'.1,
        ihV h.2 h'.2 (LowerGateClass.evalL (qs := qs) (Policy.lowerGate P U h'.1) ψ)]
  | adj U ihU =>
      intro h h' ψ
      simp only [GateWorkspaceCleanState, Policy.GateWorkspaceCleanState]
      exact ihU h h' _
  | idealCtrlModMul c N data ctrl =>
      intro h
      exact (h : False).elim
  | _ =>
      intro h h' ψ
      exact Iff.rfl

end PhaseProductLowerer

/-! =========================================================
    The tree instance
========================================================= -/

namespace Tree

/-- Every block of a gate has the workspace its lowering through the tree `t`
needs. -/
abbrev GateWorkspaceOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (G : Gate) : Prop :=
  (PhaseProductLowerer.ofTree P t).GateWorkspaceOK G

/-- Lower a gate, sending every phase product (the ones inside QFTs included)
through the tree `t`. -/
abbrev lowerGate (P : ShorLoweringPolicy) (t : ShorLoweringTree) (G : Gate)
    (hworkspace : GateWorkspaceOK P t G) : LowGate :=
  (PhaseProductLowerer.ofTree P t).lowerGate G hworkspace

/-- The clean-state precondition of `Tree.lowerGate`. -/
noncomputable abbrev GateWorkspaceCleanState (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (G : Gate) (hworkspace : GateWorkspaceOK P t G) (ψ : qs.State) : Prop :=
  (PhaseProductLowerer.ofTree P t).GateWorkspaceCleanState qs G hworkspace ψ

/-- **Whole-program lowering correctness through a tree.** For an admissible
policy and any tree over its bands, the lowered program of a gate with enough
workspace acts on a clean state exactly as the gate does. No hypothesis on the
tree. -/
theorem lowerGate_correct
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (G : Gate) (hworkspace : GateWorkspaceOK P t G) (ψ : qs.State)
    (hclean : GateWorkspaceCleanState qs P t G hworkspace ψ) :
    LowerGateClass.evalL (qs := qs) (lowerGate P t G hworkspace) ψ = qs.eval G ψ :=
  PhaseProductLowerer.lowerGate_correctness qs (PhaseProductLowerer.ofTree P t) hP G hworkspace ψ
    hclean

/-- **What a tree submission proves, for a whole program.** -/
theorem submission_lowerGate_correct
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (s : ShorTreeSubmission)
    (G : Gate) (hworkspace : GateWorkspaceOK s.policy s.tree G) (ψ : qs.State)
    (hclean : GateWorkspaceCleanState qs s.policy s.tree G hworkspace ψ) :
    LowerGateClass.evalL (qs := qs) (lowerGate s.policy s.tree G hworkspace) ψ = qs.eval G ψ :=
  lowerGate_correct qs s.policy s.policy_admissible s.tree G hworkspace ψ hclean

/-- The QFT lowered through a tree agrees with `Gate.QFT`. -/
theorem evalL_lowerQFT
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (r : ExtReg)
    (ψ : qs.State)
    (hworkspace : (PhaseProductLowerer.ofTree P t).QFTWorkspaceStateOK qs r ψ) :
    LowerGateClass.evalL (qs := qs)
        ((PhaseProductLowerer.ofTree P t).lowerQFT r hworkspace.static) ψ
      = qs.eval (Gate.QFT r) ψ :=
  PhaseProductLowerer.evalL_lowerQFT qs (PhaseProductLowerer.ofTree P t) hP r ψ hworkspace

end Tree

end Shor
