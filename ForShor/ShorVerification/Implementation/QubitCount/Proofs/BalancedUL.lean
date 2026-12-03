import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedU
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Balanced

/-!
# Qubit count: the balanced reference circuit through a lowerer, from the widths alone

At the reference layout over `Lw` every site holds its own split's need (`referenceSiteReserve`), so
every site of the default rule splits and the balanced count `orderFindingPeakBalancedL` depends on
the register widths alone: `referencePeakBalancedL` gives the balanced reference circuit's peak as
`orderFindingPeakWith` with every product charged `sitePeakU need defaultRule` and every QFT
`Rec.qftPeakOf need` (upstream's width-only formula, `orderFindingPeakUD`, with `Lw`'s budgets), and
`treeReferencePeakBalanced` states it for every tree at `Tree.peakNeed`.
-/

namespace Shor
namespace QubitCount

open _root_.Shor.Balanced

/-! ## A site that holds its split's need fits it -/

/-- A plan with well-formed blocks fits capacities that hold its `planNeedOf`. -/
theorem planFitsOf_of_planNeedOf (rn : ℕ → ℕ → ℕ × ℕ) :
    ∀ {bs : List Block} {t wx cx wz cz : ℕ}, PlanWF bs t wx wz →
      (planNeedOf rn bs t wx wz).1 ≤ cx → (planNeedOf rn bs t wx wz).2 ≤ cz →
      planFitsOf rn bs t wx cx wz cz = true
  | [], t, wx, cx, wz, cz, hwf, hx, hz => by
      simp only [PlanWF] at hwf
      simp only [planNeedOf] at hx hz
      simp [planFitsOf, hwf.1, hwf.2, hx, hz]
  | b :: bs, t, wx, cx, wz, cz, hwf, hx, hz => by
      obtain ⟨h1, h2, h3, hrest⟩ := hwf
      simp only [planNeedOf, max_le_iff] at hx hz
      simp [planFitsOf, h1, h2, h3, hx.1, hz.1, planFitsOf_of_planNeedOf rn hrest hx.2 hz.2]

/-- A site whose capacities hold the default rule's `siteNeedOf rn` peaks as its split. -/
theorem sitePeakOf_eq_U_of_siteNeed (pp : ℕ → ℕ → ℕ) (rn : ℕ → ℕ → ℕ × ℕ) {wx cx wz cz : ℕ}
    (hx : (siteNeedOf rn defaultRule wx wz).1 ≤ cx) (hz : (siteNeedOf rn defaultRule wx wz).2 ≤ cz) :
    sitePeakOf pp rn defaultRule wx cx wz cz = sitePeakU pp defaultRule wx wz := by
  apply sitePeakOf_eq_U
  unfold siteNeedOf at hx hz
  refine ⟨fun h1 p hp => ?_, fun h2 p hp => ?_⟩
  · simp only [h1, ↓reduceIte, hp] at hx hz
    exact planFitsOf_of_planNeedOf rn (defaultPlan_wf hp) hx hz
  · have hn : ¬ wz < wx := by omega
    simp only [hn, h2, ↓reduceIte, hp] at hx hz
    exact planFitsOf_of_planNeedOf rn (defaultPlan_wf hp) hz hx

/-! ## The width-only count -/

/-- The order-finding peak through `Lw` is upstream's generic `orderFindingPeakWith` at `Lw`'s
negation, the QFTs charged `Rec.qftPeakOf need`. -/
theorem orderFindingPeakWithL_eq (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (pp : ℕ → ℕ → ℕ → ℕ → ℕ) (xW dW dC wW wC sW sC : ℕ) :
    Rec.orderFindingPeakWithL Lw need pp xW dW dC wW wC sW sC
      = _root_.Shor.orderFindingPeakWith Lw.policy.negation pp (Rec.qftPeakOf need) xW dW dC wW wC sW sC :=
  rfl

/-- Peak extra qubits of the balanced order-finding circuit through `Lw` when every site splits:
upstream's `orderFindingPeakUD` with `need` and `Rec.qftPeakOf need`, from the widths alone. -/
def Rec.orderFindingPeakUL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (xW dW wW sW : ℕ) : ℕ :=
  _root_.Shor.orderFindingPeakWith Lw.policy.negation
    (fun wx _ wz _ => _root_.Shor.sitePeakU need defaultRule wx wz) (Rec.qftPeakOf need) xW dW 0 wW 0 sW 0

/-- When the four sites of a multiplication hold their splits' need, the capacity-aware balanced
peak through `Lw` is the width-only one. -/
theorem orderFindingPeakWithL_eq_U (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (xW dW dC wW wC sW sC : ℕ)
    (h1x : (siteNeedOf Lw.need defaultRule (dW + 1) (wW + 1)).1 ≤ dC - 2)
    (h1z : (siteNeedOf Lw.need defaultRule (dW + 1) (wW + 1)).2 ≤ wC - 1)
    (h2x : (siteNeedOf Lw.need defaultRule (wW + 1) (dW + 2)).1 ≤ wC - 1)
    (h2z : (siteNeedOf Lw.need defaultRule (wW + 1) (dW + 2)).2 ≤ dC - 2)
    (h4x : (siteNeedOf Lw.need defaultRule (wW + 1) (sW + 1)).1 ≤ wC - 1)
    (h4z : (siteNeedOf Lw.need defaultRule (wW + 1) (sW + 1)).2 ≤ sC - 1)
    (h5x : (siteNeedOf Lw.need defaultRule (dW + 2) (wW + 1)).1 ≤ dC - 2)
    (h5z : (siteNeedOf Lw.need defaultRule (dW + 2) (wW + 1)).2 ≤ wC - 1) :
    Rec.orderFindingPeakWithL Lw need (sitePeakOf need Lw.need defaultRule) xW dW dC wW wC sW sC
      = Rec.orderFindingPeakUL Lw need xW dW wW sW := by
  rw [orderFindingPeakWithL_eq]
  unfold Rec.orderFindingPeakUL _root_.Shor.orderFindingPeakWith _root_.Shor.modMulPeakWith
    _root_.Shor.modMulPhasePeaksWith
  dsimp only
  rw [sitePeakOf_eq_U_of_siteNeed _ _ h1x h1z, sitePeakOf_eq_U_of_siteNeed _ _ h2x h2z,
    sitePeakOf_eq_U_of_siteNeed _ _ h4x h4z, sitePeakOf_eq_U_of_siteNeed _ _ h5x h5z]

/-! ## The reference circuit -/

private lemma le_sub_of_add_max {k a b c : ℕ} (h : k + max a b ≤ c) : b ≤ c - k := by omega

/-- **The balanced reference circuit over `Lw` peaks at its base set's size plus the width-only
`Rec.orderFindingPeakUL Lw need`** at the reference widths, when `Lw`'s products walk with `need`. -/
theorem referencePeakBalancedL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PhaseProductLowerer.PlanWalk Lw need) (hC : PhaseProductLowerer.CPlanWalk Lw need)
    (hP : Lw.policy.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ) :
    let layout := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
    (PhaseProductLowerer.Reference.balancedShorCircuit Lw defaultRule inst m).peakQubitsFor
        Lw.policy.negation
        (orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag)
      = Reference.referenceXWidth inst + (Reference.referenceDataWidth inst + 1)
          + Reference.referenceWorkWidth inst m + Reference.referenceScratchWidth inst m + 1
        + Rec.orderFindingPeakUL Lw need (Reference.referenceXWidth inst)
            (Reference.referenceDataWidth inst) (Reference.referenceWorkWidth inst m)
            (Reference.referenceScratchWidth inst m) := by
  intro layout
  have hlay : OrderFindingSpaceLayout layout.x layout.data layout.work layout.scratch layout.flag :=
    ⟨PhaseProductLowerer.Reference.reference_exponent_data_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_exponent_work_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_exponent_scratch_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_flag_outside_exponent Lw inst m⟩
  have hp := orderFindingPeakBalancedL Lw need defaultRule hW hC hP inst.a inst.N layout.x layout.data
    layout.work layout.scratch layout.flag
    (PhaseProductLowerer.Reference.reference_modMulCircuitWorkspaceOK Lw inst m)
    (PhaseProductLowerer.Reference.reference_step4Workspace Lw inst m)
    (PhaseProductLowerer.Reference.reference_gateWorkspaceOK Lw inst m) hlay
  have hxw : layout.x.width = Reference.referenceXWidth inst := by
    show regSize layout.x.active = _
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width]; rfl
  have hdw : layout.data.width = Reference.referenceDataWidth inst := by
    show regSize layout.data.active = _
    simp [layout, Reference.referenceDataWidth]
  have hww : layout.work.width = Reference.referenceWorkWidth inst m := by
    show regSize layout.work.active = _
    simp [layout, Reference.referenceWorkWidth]
  have hsw : layout.scratch.width = Reference.referenceScratchWidth inst m := by
    show regSize layout.scratch.active = _
    simp [layout]
  -- every site holds its split's need: the layout's reserves are at least the site reserves
  have hD : (PhaseProductLowerer.Reference.referenceWorkspaceNeed Lw inst m).data ≤ layout.data.capacity := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_capacity]
    exact le_max_right _ _
  have hWk : (PhaseProductLowerer.Reference.referenceWorkspaceNeed Lw inst m).auxiliary
      ≤ layout.work.capacity := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_work_capacity]
    exact le_max_right _ _
  have hS : (PhaseProductLowerer.Reference.referenceWorkspaceNeed Lw inst m).scratch
      ≤ layout.scratch.capacity := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_capacity]
    exact le_max_right _ _
  have e : ∀ n, (Reference.widthShell n).width = n := fun n => regSize_interval 0 n
  simp only [PhaseProductLowerer.Reference.referenceWorkspaceNeed, shorWorkspaceNeedOf,
    PhaseProductLowerer.Reference.referenceSiteReserve, e] at hD hWk hS
  have d1 := (le_max_left _ _).trans hD
  have d2 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have d5 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have w1 := (le_max_left _ _).trans ((le_max_right _ _).trans hWk)
  have w2 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hWk))
  have w4 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hWk)))
  have w5 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hWk)))
  have s4 := (le_max_right _ _).trans hS
  rw [hxw, hdw, hww, hsw] at hp
  refine hp.trans ?_
  rw [orderFindingPeakWithL_eq_U Lw need _ _ _ _ _ _ _ (le_sub_of_add_max d1) (le_sub_of_add_max w1)
    (le_sub_of_add_max w2) (le_sub_of_add_max d2) (le_sub_of_add_max w4) (le_sub_of_add_max s4)
    (le_sub_of_add_max d5) (le_sub_of_add_max w5)]

/-- **Every tree's balanced reference circuit peaks at its base set's size plus the width-only
`Rec.orderFindingPeakUL` at the tree's `Tree.peakNeed`**, from admissibility alone. -/
theorem treeReferencePeakBalanced (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    let layout := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst m
    (PhaseProductLowerer.Reference.balancedShorCircuit (PhaseProductLowerer.ofTree P t) defaultRule inst
        m).peakQubitsFor P.negation
        (orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag)
      = Reference.referenceXWidth inst + (Reference.referenceDataWidth inst + 1)
          + Reference.referenceWorkWidth inst m + Reference.referenceScratchWidth inst m + 1
        + Rec.orderFindingPeakUL (PhaseProductLowerer.ofTree P t) (Tree.peakNeed P t)
            (Reference.referenceXWidth inst) (Reference.referenceDataWidth inst)
            (Reference.referenceWorkWidth inst m) (Reference.referenceScratchWidth inst m) :=
  referencePeakBalancedL (PhaseProductLowerer.ofTree P t) (Tree.peakNeed P t)
    (PhaseProductLowerer.ofTree_walk P t) (PhaseProductLowerer.ofTree_cwalk P t) hP inst m

end QubitCount
end Shor

#print axioms Shor.QubitCount.referencePeakBalancedL
#print axioms Shor.QubitCount.treeReferencePeakBalanced
