import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.PlanSemantics
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.OffersSemantics

/-!
# The QFT over an abstract phase-product lowerer

`QFT/Statement.lean` builds the QFT plan by calling `Policy.signedPlan` at the
middle phase product, and `QFT/Proofs/Lowering/Readiness.lean` proves that
plan ready from `Policy.signedPlan_ready_and_clean`. This file is the same
construction and the same proof with `L.plan` and `L.ready` in those two
places, for an arbitrary `L : PhaseProductLowerer`.

The reserve budget (`qftWorkspaceNeedOf`), the workspace predicates
(`QFTReserveOKOf`, `QFTWorkspaceOKOf`), the plan type (`QFTLoweringPlan`), its
readiness predicate and `evalL_lowerQFTPlan_offers` are upstream's, unchanged: they
were already generic.
-/

namespace Shor

open Gate
open Operations

/-! =========================================================
    The budget and the workspace predicates
========================================================= -/

namespace PhaseProductLowerer

/-- The QFT budget under `L`: upstream's recursion over `L`'s reserve model. -/
def qftWorkspaceNeed (L : PhaseProductLowerer) : ℕ → ℕ × ℕ :=
  qftWorkspaceNeedOf L.need

/-- The x-side workspace pool. -/
abbrev qftXWork (L : PhaseProductLowerer) (r : ExtReg) : Reg :=
  qftXWorkOf L.qftWorkspaceNeed r

/-- The z-side workspace pool. -/
abbrev qftZWork (L : PhaseProductLowerer) (r : ExtReg) : Reg :=
  qftZWorkOf L.qftWorkspaceNeed r

/-- The reserve of `r` is large enough for the QFT lowered through `L`. -/
abbrev QFTReserveOK (L : PhaseProductLowerer) (r : ExtReg) : Prop :=
  QFTReserveOKOf L.qftWorkspaceNeed r

/-- The static condition on an already-selected pair of workspace pools. -/
abbrev QFTWorkspaceOK (L : PhaseProductLowerer) (r xWork zWork : Reg) : Prop :=
  QFTWorkspaceOKOf L.qftWorkspaceNeed r xWork zWork

theorem ofPolicy_qftWorkspaceNeed (P : ShorLoweringPolicy) :
    (ofPolicy P).qftWorkspaceNeed = Policy.qftWorkspaceNeed P := rfl

end PhaseProductLowerer

namespace QFTWorkspaceOKOf

/-- The middle phase product of a QFT node has the workspace its lowerer
needs, for any reserve model `res`. (`policySignedWorkspaceOK` is the case
`res = Policy.reserveNeed P`.) -/
lemma signedWorkspaceOKOf {res : ℕ → ℕ → ℕ × ℕ} {r xWork zWork : Reg}
    (hworkspace : QFTWorkspaceOKOf (qftWorkspaceNeedOf res) r xWork zWork)
    (hsize : 2 ≤ regSize r) :
    let ws := hworkspace.phaseWorkspace hsize
    WorkspaceOKOf res (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  dsimp only
  let ws := hworkspace.phaseWorkspace hsize
  have width_grow : ∀ e : ExtReg, e.CanGrow 1 → (e.grow 1).width = e.width + 1 := by
    intro e hcap
    simp [ExtReg.width, ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, regSize, Reg.width,
      ExtReg.CanGrow, ExtReg.capacity] at hcap ⊢
    omega
  have capacity_grow : ∀ e : ExtReg, (e.grow 1).capacity = e.capacity - 1 := by
    intro e
    simp [ExtReg.capacity, ExtReg.grow, ExtReg.remainingReserve, Reg.drop, regSize, Reg.width]
  have hxWidth : (ws.xExt.grow 1).width = regSize (leftReg r) + 1 := by
    calc
      (ws.xExt.grow 1).width = ws.xExt.width + 1 := width_grow ws.xExt ws.xExt_canGrow
      _ = regSize (leftReg r) + 1 := rfl
  have hzWidth : (ws.zExt.grow 1).width = regSize (rightReg r) + 1 := by
    calc
      (ws.zExt.grow 1).width = ws.zExt.width + 1 := width_grow ws.zExt ws.zExt_canGrow
      _ = regSize (rightReg r) + 1 := rfl
  have hxCapacity : (ws.xExt.grow 1).capacity = regSize xWork - 1 := by
    calc
      (ws.xExt.grow 1).capacity = ws.xExt.capacity - 1 :=
        capacity_grow ws.xExt
      _ = regSize xWork - 1 := rfl
  have hzCapacity : (ws.zExt.grow 1).capacity = regSize zWork - 1 := by
    calc
      (ws.zExt.grow 1).capacity = ws.zExt.capacity - 1 :=
        capacity_grow ws.zExt
      _ = regSize zWork - 1 := rfl
  have hxPhaseBound :
      1 + (res (regSize (leftReg r) + 1) (regSize (rightReg r) + 1)).1 ≤ regSize xWork := by
    rw [regSize_leftReg, regSize_rightReg]
    exact le_trans (by obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hsize; simp [hm, qftWorkspaceNeedOf])
      hworkspace.x_large_enough
  have hzPhaseBound :
      1 + (res (regSize (leftReg r) + 1) (regSize (rightReg r) + 1)).2 ≤ regSize zWork := by
    rw [regSize_leftReg, regSize_rightReg]
    exact le_trans (by obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hsize; simp [hm, qftWorkspaceNeedOf])
      hworkspace.z_large_enough
  refine {
    owned_disjoint := Gate.PhaseProdWorkspace.ownedDisjoint_grow ws
    x_reserve_sufficient := ?_
    z_reserve_sufficient := ?_
  }
  · rw [hxWidth, hzWidth, hxCapacity]
    omega
  · rw [hxWidth, hzWidth, hzCapacity]
    omega

end QFTWorkspaceOKOf

namespace PhaseProductLowerer

/-! =========================================================
    The plan
========================================================= -/

/-- The lowering plan for an unsigned phase product: zero-extend both
operands, lower the signed phase product through `L`, deallocate. This is the
only place the QFT calls the phase-product lowerer. -/
def phaseProdUsingPlan (L : PhaseProductLowerer) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    PhaseLoweringPlan L.policy (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1))
      (Gate.PhaseProdUsing phi x z ws) :=
  PhaseLoweringPlan.seq
    (PhaseLoweringPlan.zeroExtend (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1)) ws.xExt 1)
    (PhaseLoweringPlan.seq
      (PhaseLoweringPlan.zeroExtend (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1)) ws.zExt 1)
      (PhaseLoweringPlan.seq
        (L.plan phi (ws.xExt.grow 1) (ws.zExt.grow 1))
        (PhaseLoweringPlan.seq
          (PhaseLoweringPlan.zeroDealloc (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1)) ws.zExt 1)
          (PhaseLoweringPlan.zeroDealloc (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1)) ws.xExt 1))))

/-- The standard recursive QFT plan from explicit workspace pools. -/
def qftPlan (L : PhaseProductLowerer) (r xWork zWork : Reg)
    (hworkspace : L.QFTWorkspaceOK r xWork zWork) :
    QFTLoweringPlan L.policy r := by
  by_cases hzero : regSize r = 0
  · exact QFTLoweringPlan.empty r hzero
  · by_cases hone : regSize r = 1
    · exact QFTLoweringPlan.singleton r hone
    · have hlarge : 2 ≤ regSize r := by omega
      let ws : Gate.PhaseProdWorkspace (leftReg r) (rightReg r) :=
        hworkspace.phaseWorkspace hlarge
      have hrightWorkspace : L.QFTWorkspaceOK (rightReg r) xWork zWork :=
        hworkspace.right hlarge
      have hleftWorkspace : L.QFTWorkspaceOK (leftReg r) xWork zWork :=
        hworkspace.left hlarge
      let phasePlan : PhaseLoweringPlan L.policy (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1))
          (Gate.PhaseProdUsing (qftPhi (regSize r)) (leftReg r) (rightReg r) ws) :=
        L.phaseProdUsingPlan (qftPhi (regSize r)) ws
      let rightPlan : QFTLoweringPlan L.policy (rightReg r) :=
        qftPlan L (rightReg r) xWork zWork hrightWorkspace
      let leftPlan : QFTLoweringPlan L.policy (leftReg r) :=
        qftPlan L (leftReg r) xWork zWork hleftWorkspace
      exact QFTLoweringPlan.split r hlarge ws (phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1))
          phasePlan rightPlan leftPlan
termination_by regSize r
decreasing_by
  · have hhalfPos : 0 < regSize r / 2 := Nat.div_pos (by omega) (by decide)
    have hright : regSize (rightReg r) < regSize r := by
      rw [regSize_rightReg]
      exact Nat.sub_lt (by omega) hhalfPos
    exact hright
  · have hleft : regSize (leftReg r) < regSize r := by
      rw [regSize_leftReg]
      exact Nat.div_lt_self (by omega) (by decide)
    exact hleft

/-- The canonical reserve-backed QFT plan. -/
def reserveQftPlan (L : PhaseProductLowerer) (r : ExtReg) (hworkspace : L.QFTReserveOK r) :
    QFTLoweringPlan L.policy r.active :=
  L.qftPlan r.active (L.qftXWork r) (L.qftZWork r) hworkspace.explicitWorkspace

/-- The canonical lowered QFT under `L`. -/
def lowerQFT (L : PhaseProductLowerer) (r : ExtReg) (hworkspace : L.QFTReserveOK r) : LowGate :=
  lowerQFTPlan (L.reserveQftPlan r hworkspace)

/-- The public QFT workspace precondition under `L`. -/
structure QFTWorkspaceStateOK (qs : QSemantics) [RegEncoding qs.Basis] (L : PhaseProductLowerer)
    (r : ExtReg) (ψ : qs.State) : Prop where
  /-- The reserve is large enough for the whole QFT recursion. -/
  static : L.QFTReserveOK r
  /-- Both workspace pools are clean. -/
  clean : QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r) ψ

/-- The canonical recursive lowering of a QFT gate under `L` agrees with
`Gate.QFT`, provided `L`'s policy is admissible. -/
def LowerQFTCorrect (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) (r : ExtReg) : Prop :=
  ∀ (ψ : qs.State) (hworkspace : L.QFTWorkspaceStateOK qs r ψ),
    L.policy.Admissible →
    ⟦L.lowerQFT r hworkspace.static⟧ₗ ψ = ⟦Gate.QFT r⟧ ψ

/-! =========================================================
    Readiness
========================================================= -/

theorem phaseProdUsingPlan_ready_and_clean
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (phi : Angle) {x z xWork zWork : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hxReserve : ws.xReserve = xWork) (hzReserve : ws.zReserve = zWork) (ψ : qs.State)
    (hstatic : L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1))
    (hclean : QFTWorkspaceCleanState qs xWork zWork ψ) :
    let plan := L.phaseProdUsingPlan phi ws
    PhaseLoweringOffersReady qs plan ψ
      ∧
    QFTWorkspaceCleanState qs xWork zWork
      (LowerGateClass.evalL (qs := qs) (lowerGateRec plan) ψ) := by
  dsimp only
  have hsignedClean : RecursiveWorkspaceCleanState qs (ws.xExt.grow 1) (ws.zExt.grow 1) ψ :=
    QFTWorkspaceCleanState.signedCleanState qs ws hxReserve hzReserve hclean
  have hsigned : PhaseLoweringOffersReady qs (L.plan phi (ws.xExt.grow 1) (ws.zExt.grow 1)) ψ :=
    L.ready qs hP phi (ws.xExt.grow 1) (ws.zExt.grow 1) ψ hstatic hsignedClean
  have hready : PhaseLoweringOffersReady qs (L.phaseProdUsingPlan phi ws) ψ := by
    refine And.intro trivial (And.intro trivial (And.intro ?_ (And.intro trivial trivial)))
    simp only [lowerGateRec, LowerGateClass.evalL_zeroExtend, ExtensionSemantics.eval_zeroExtend]
    exact hsigned
  constructor
  · exact hready
  · have heval :
        LowerGateClass.evalL (qs := qs) (lowerGateRec (L.phaseProdUsingPlan phi ws)) ψ
          =
        qs.eval (Gate.PhaseProdUsing phi x z ws) ψ :=
      evalL_lowerGateRec_correct_offers (qs := qs) hP (L.phaseProdUsingPlan phi ws) ψ hready
    rw [heval]
    exact eval_PhaseProdUsing_preserves_QFTWorkspaceCleanState
      qs phi ws hxReserve hzReserve hclean

theorem qftPlan_ready_and_clean_explicit
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (data xWork zWork : Reg) (ψ : qs.State)
    (hstatic : L.QFTWorkspaceOK data xWork zWork)
    (hclean : QFTWorkspaceCleanState qs xWork zWork ψ) :
    let plan := L.qftPlan data xWork zWork hstatic
    QFTLoweringOffersReady qs plan ψ
      ∧
    QFTWorkspaceCleanState qs xWork zWork
      (LowerGateClass.evalL (qs := qs) (lowerQFTPlan plan) ψ) := by
  dsimp only
  by_cases hzero : regSize data = 0
  · have hready : QFTLoweringOffersReady qs (L.qftPlan data xWork zWork hstatic) ψ := by
      simp [qftPlan, hzero, QFTLoweringOffersReady]
    constructor
    · exact hready
    · have heval :=
        evalL_lowerQFTPlan_offers (qs := qs) hP
          (plan := L.qftPlan data xWork zWork hstatic) (ψ := ψ) hready
      rw [heval]
      exact eval_QFT_preserves_QFTWorkspaceCleanState qs data xWork zWork
        hstatic.data_x_disjoint hstatic.data_z_disjoint hclean
  · by_cases hone : regSize data = 1
    · have hready : QFTLoweringOffersReady qs (L.qftPlan data xWork zWork hstatic) ψ := by
        simp [qftPlan, hone, QFTLoweringOffersReady]
      constructor
      · exact hready
      · have heval :=
          evalL_lowerQFTPlan_offers (qs := qs) hP
            (plan := L.qftPlan data xWork zWork hstatic) (ψ := ψ) hready
        rw [heval]
        exact eval_QFT_preserves_QFTWorkspaceCleanState qs data xWork zWork
          hstatic.data_x_disjoint hstatic.data_z_disjoint hclean
    · have hlarge : 2 ≤ regSize data := by omega
      let ws : Gate.PhaseProdWorkspace (leftReg data) (rightReg data) :=
        hstatic.phaseWorkspace hlarge
      have hphaseStatic : L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := by
        simpa [ws] using hstatic.signedWorkspaceOKOf hlarge
      have hright :=
        qftPlan_ready_and_clean_explicit qs L hP (rightReg data) xWork zWork ψ
          (hstatic.right hlarge) hclean
      have hphase :=
        phaseProdUsingPlan_ready_and_clean qs L hP (qftPhi (regSize data)) ws rfl rfl
          (LowerGateClass.evalL (qs := qs)
            (lowerQFTPlan (L.qftPlan (rightReg data) xWork zWork (hstatic.right hlarge))) ψ)
          hphaseStatic hright.2
      have hleft :=
        qftPlan_ready_and_clean_explicit qs L hP (leftReg data) xWork zWork
          (LowerGateClass.evalL (qs := qs)
            (lowerGateRec (L.phaseProdUsingPlan (qftPhi (regSize data)) ws))
            (LowerGateClass.evalL (qs := qs)
              (lowerQFTPlan (L.qftPlan (rightReg data) xWork zWork (hstatic.right hlarge))) ψ))
          (hstatic.left hlarge) hphase.2
      have hphaseClean : Gate.PhaseProdWorkspace.CleanState qs ws ψ :=
        QFTWorkspaceCleanState.phaseCleanState qs ws rfl rfl hclean
      have hready : QFTLoweringOffersReady qs (L.qftPlan data xWork zWork hstatic) ψ := by
        unfold qftPlan
        simp only [hzero, hone, ↓reduceDIte]
        change
          Gate.PhaseProdWorkspace.CleanState qs ws ψ
            ∧
          QFTLoweringOffersReady qs
            (L.qftPlan (rightReg data) xWork zWork (hstatic.right hlarge))
            ψ
            ∧
          PhaseLoweringOffersReady qs
            (L.phaseProdUsingPlan (qftPhi (regSize data)) ws)
            (LowerGateClass.evalL (qs := qs)
              (lowerQFTPlan (L.qftPlan (rightReg data) xWork zWork (hstatic.right hlarge))) ψ)
            ∧
          QFTLoweringOffersReady qs
            (L.qftPlan (leftReg data) xWork zWork (hstatic.left hlarge))
            (LowerGateClass.evalL (qs := qs)
              (lowerGateRec (L.phaseProdUsingPlan (qftPhi (regSize data)) ws))
              (LowerGateClass.evalL (qs := qs)
                (lowerQFTPlan (L.qftPlan (rightReg data) xWork zWork (hstatic.right hlarge))) ψ))
        exact And.intro hphaseClean (And.intro hright.1 (And.intro hphase.1 hleft.1))
      constructor
      · exact hready
      · have heval :=
          evalL_lowerQFTPlan_offers (qs := qs) hP
            (plan := L.qftPlan data xWork zWork hstatic) (ψ := ψ) hready
        rw [heval]
        exact eval_QFT_preserves_QFTWorkspaceCleanState qs data xWork zWork
          hstatic.data_x_disjoint hstatic.data_z_disjoint hclean
termination_by regSize data
decreasing_by
  · have hhalfPos : 0 < regSize data / 2 := by
      exact Nat.div_pos (by omega) (by decide)
    have hright : regSize data - regSize data / 2 < regSize data :=
      Nat.sub_lt (by omega) hhalfPos
    simpa [rightReg, halfSplitPoint] using hright
  · have hleft : regSize data / 2 < regSize data :=
      Nat.div_lt_self (by omega) (by decide)
    simpa [leftReg, halfSplitPoint] using hleft

theorem qftPlan_ready_and_clean
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg) (ψ : qs.State)
    (hworkspace : L.QFTWorkspaceStateOK qs r ψ) :
    let plan := L.reserveQftPlan r hworkspace.static
    QFTLoweringOffersReady qs plan ψ
      ∧
    QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r)
      (LowerGateClass.evalL (qs := qs) (lowerQFTPlan plan) ψ) :=
  qftPlan_ready_and_clean_explicit qs L hP r.active (L.qftXWork r) (L.qftZWork r) ψ
    hworkspace.static.explicitWorkspace hworkspace.clean

lemma reserveQftPlan_ready_ket
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg) (b : qs.Basis)
    (hstatic : L.QFTReserveOK r)
    (hx : FreshZero (L.qftXWork r) b) (hz : FreshZero (L.qftZWork r) b) :
    QFTLoweringOffersReady qs (L.reserveQftPlan r hstatic) (qs.ket b) :=
  (qftPlan_ready_and_clean qs L hP r (qs.ket b)
    { static := hstatic, clean := QFTWorkspaceCleanState.ket b hx hz }).1

lemma reserveQftPlan_preserves_clean_of_ready
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg) (ψ : qs.State)
    (hstatic : L.QFTReserveOK r)
    (hclean : QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r) ψ)
    (_hready : QFTLoweringOffersReady qs (L.reserveQftPlan r hstatic) ψ) :
    QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r)
      (LowerGateClass.evalL (qs := qs) (lowerQFTPlan (L.reserveQftPlan r hstatic)) ψ) :=
  (qftPlan_ready_and_clean qs L hP r ψ { static := hstatic, clean := hclean }).2

/-- **Correctness of the QFT over an abstract phase-product lowerer.** -/
theorem evalL_lowerQFT
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg) (ψ : qs.State)
    (hworkspace : L.QFTWorkspaceStateOK qs r ψ) :
    LowerGateClass.evalL (qs := qs) (L.lowerQFT r hworkspace.static) ψ
      =
    qs.eval (Gate.QFT r) ψ := by
  unfold lowerQFT
  have hready : QFTLoweringOffersReady qs (L.reserveQftPlan r hworkspace.static) ψ :=
    (qftPlan_ready_and_clean qs L hP r ψ hworkspace).1
  have hcore :
      LowerGateClass.evalL (qs := qs) (lowerQFTPlan (L.reserveQftPlan r hworkspace.static)) ψ
        =
      qs.eval (Gate.QFT (ExtReg.ofReg r.active)) ψ :=
    evalL_lowerQFTPlan_offers (qs := qs) hP
      (plan := L.reserveQftPlan r hworkspace.static) (ψ := ψ) hready
  rw [hcore]
  exact eval_QFT_eq_of_active_eq (qs := qs) (ExtReg.ofReg r.active) r rfl ψ

/-- The statement form of `evalL_lowerQFT`. -/
theorem lowerQFT_correct
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (r : ExtReg) :
    L.LowerQFTCorrect qs r :=
  fun ψ hworkspace hP => evalL_lowerQFT qs L hP r ψ hworkspace

end PhaseProductLowerer

end Shor
