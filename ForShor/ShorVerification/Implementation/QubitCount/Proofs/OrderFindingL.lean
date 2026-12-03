import ForShor.ShorVerification.Implementation.QubitCount.Proofs.OrderFinding
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulL
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Lowerer.Facts

/-!
# Qubit count: the order-finding circuit, through a lowerer

`OrderFinding.lean` with `Lw : PhaseProductLowerer` in place of the policy: from the base set of its five
registers the order-finding circuit lowered through `Lw` peaks at the set's size plus
`Rec.orderFindingPeakL Lw need`, the largest part's extra with every product charged `need` and every QFT
`Rec.qftPeakOf need`, whenever `Lw`'s products walk with `need` (`orderFindingPeakL`); so does the
reference circuit over `Lw` (`referencePeakL`), and every tree's, at its `Tree.peakNeed`
(`treeReferencePeak`). The base-set facts are upstream's own.
-/

namespace Shor
namespace QubitCount

open Gate

namespace Rec

/-- `orderFindingPeakWith` through `Lw`: the multiplications' peak (when there is an exponent qubit) or
the exponent's inverse QFT, `qftPeakOf need`. -/
def orderFindingPeakWithL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (pp : ℕ → ℕ → ℕ → ℕ → ℕ)
    (xW dW dC wW wC sW sC : ℕ) : ℕ :=
  max (if 0 < xW then modMulPeakWithL Lw need pp dW dC wW wC sW sC else 0) (qftPeakOf need xW)

/-- Peak extra qubits of the order-finding circuit through `Lw`, every product charged `need`. -/
def orderFindingPeakL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (xW dW wW sW : ℕ) : ℕ :=
  orderFindingPeakWithL Lw need (fun wx _ wz _ => need wx wz) xW dW 0 wW 0 sW 0

end Rec

variable {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}

/-! ## The exponentiation -/

lemma modExpSteps_factL {D W S : ExtReg} {flag a N : ℕ} {L : Finset ℕ}
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag) :
    ∀ (ctrls : List ℕ) (e : ℕ), (∀ c ∈ ctrls, MulSpace D W S flag c L) →
      SFactL Lw need pc (modExpApproxStepsValid a N D W S flag hmod hs4 e ctrls) true L L
        (L.card + if ctrls = [] then 0 else
          Rec.modMulPeakWithL Lw need pc D.width D.capacity W.width W.capacity S.width S.capacity) := by
  intro ctrls
  induction ctrls with
  | nil => intro e _; exact SFactL.id true L
  | cons ctrl rest ih =>
      intro e h
      have f1 := core_factL (Lw := Lw) (need := need) (pc := pc) ((a ^ (2 ^ e)) % N) N hmod hs4 (h ctrl (by simp))
      have f2 := ih (e + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      refine (SFactL.seq f1 f2).congr_peak ?_
      simp only [reduceCtorEq, ite_false]
      congr 1
      split <;> simp

/-! ## The order-finding circuit -/

theorem orderFinding_factL {x y work scratch : ExtReg} {flag N : ℕ} (a : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hlay : OrderFindingSpaceLayout x y work scratch flag) :
    SFactL Lw need pc (orderFindingApprox a N x y work scratch flag hmod hs4) true
      (orderFindingBaseSet x y work scratch flag) (orderFindingBaseSet x y work scratch flag)
      ((orderFindingBaseSet x y work scratch flag).card
        + Rec.orderFindingPeakWithL Lw need pc x.width y.width y.capacity work.width work.capacity
          scratch.width scratch.capacity) := by
  set L0 := orderFindingBaseSet x y work scratch flag with hL0
  have hx : regQubitSet x.active ⊆ L0 := fun q h => mem_base_of (Or.inl h)
  have hy : regQubitSet (y.grow 1).active ⊆ L0 :=
    fun q h => mem_base_of (Or.inr (Or.inl h))
  have fH := SFactL.H_reg (Lw := Lw) (need := need) (pc := pc) hx true
  have fI : SFactL Lw need pc (initY1 y.active) true L0 L0 (L0.card + 0) := by
    unfold initY1
    split
    · exact SFactL.id true L0
    · next q rest heq =>
        apply SFactL.X
        apply hy
        rw [grow_active]
        apply Finset.mem_union_left
        rw [mem_regQubitSet, heq]
        exact List.mem_cons_self
  have fM := modExpSteps_factL (Lw := Lw) (need := need) (pc := pc) (a := a) (L := L0) hmod hs4 x.active.qubits 0
    (fun c hc => mulSpace_base hmod hs4 hlay ((mem_regQubitSet).mpr hc))
  have fQ : SFactL Lw need pc (IQFT x) true L0 L0 (L0.card + Rec.qftPeakOf need x.width) :=
    SFactL.adj (SFactL.qft hx (base_x_reserve hmod hs4 hlay) false)
  have := SFactL.seq fH (SFactL.seq fI (SFactL.seq fM fQ))
  refine this.congr_peak ?_
  congr 1
  simp only [Rec.orderFindingPeakWithL]
  have hw : x.width = x.active.qubits.length := rfl
  by_cases hnil : x.active.qubits = []
  · have : ¬ 0 < x.width := by rw [hw, hnil]; simp
    simp [hnil, this]
  · have : 0 < x.width := by rw [hw]; exact List.length_pos_of_ne_nil hnil
    simp [hnil, this]

/-! ## The claims -/

/-- **The order-finding circuit lowered through `Lw` peaks at its base set's size plus
`orderFindingPeakL`**, when `Lw`'s products walk with `need`. -/
theorem orderFindingPeakL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PhaseProductLowerer.PlanWalk Lw need) (hC : PhaseProductLowerer.CPlanWalk Lw need)
    (hP : Lw.policy.Admissible) (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : Lw.GateWorkspaceOK (orderFindingApprox a N x y work scratch flag hmod hs4))
    (hlay : OrderFindingSpaceLayout x y work scratch flag) :
    (Lw.lowerGate (orderFindingApprox a N x y work scratch flag hmod hs4) hws).peakQubitsFor
        Lw.policy.negation (orderFindingBaseSet x y work scratch flag)
      = x.width + (y.width + 1) + work.width + scratch.width + 1
        + Rec.orderFindingPeakL Lw need x.width y.width work.width scratch.width := by
  obtain ⟨g, -, hp⟩ := orderFinding_factL (Lw := Lw) (need := need) (pc := fun wx _ wz _ => need wx wz)
    a hmod hs4 hlay
  obtain ⟨-, lp⟩ := lower_walkL Lw need hW hC hP _ hws true _ g
  have hcard := base_card hmod hs4 hlay
  show peak (QubitCount.scratchFor Lw.policy.negation) (Lw.lowerGate _ hws) true _ = _
  rw [lp, hp, hcard]; rfl

/-- **The reference circuit over `Lw` peaks at its base set's size plus `orderFindingPeakL`** at the
reference widths. -/
theorem referencePeakL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PhaseProductLowerer.PlanWalk Lw need) (hC : PhaseProductLowerer.CPlanWalk Lw need)
    (hP : Lw.policy.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ) :
    let layout := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
    (PhaseProductLowerer.Reference.referenceShorCircuit Lw inst m).peakQubitsFor Lw.policy.negation
        (orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag)
      = Reference.referenceXWidth inst + (Reference.referenceDataWidth inst + 1)
          + Reference.referenceWorkWidth inst m + Reference.referenceScratchWidth inst m + 1
        + Rec.orderFindingPeakL Lw need (Reference.referenceXWidth inst) (Reference.referenceDataWidth inst)
            (Reference.referenceWorkWidth inst m) (Reference.referenceScratchWidth inst m) := by
  intro layout
  have hlay : OrderFindingSpaceLayout layout.x layout.data layout.work layout.scratch layout.flag :=
    ⟨PhaseProductLowerer.Reference.reference_exponent_data_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_exponent_work_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_exponent_scratch_disjoint Lw inst m,
     PhaseProductLowerer.Reference.reference_flag_outside_exponent Lw inst m⟩
  have hp := orderFindingPeakL Lw need hW hC hP inst.a inst.N layout.x layout.data layout.work
    layout.scratch layout.flag (PhaseProductLowerer.Reference.reference_modMulCircuitWorkspaceOK Lw inst m)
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
  rw [hxw, hdw, hww, hsw] at hp
  exact hp

/-- **Every tree's reference circuit peaks at its base set's size plus `orderFindingPeakL` at the tree's
`Tree.peakNeed`**, with no hypothesis beyond admissibility (`treeFacts`). -/
theorem treeReferencePeak (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    let layout := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst m
    (PhaseProductLowerer.Reference.referenceShorCircuit (PhaseProductLowerer.ofTree P t) inst m).peakQubitsFor
        P.negation (orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag)
      = Reference.referenceXWidth inst + (Reference.referenceDataWidth inst + 1)
          + Reference.referenceWorkWidth inst m + Reference.referenceScratchWidth inst m + 1
        + Rec.orderFindingPeakL (PhaseProductLowerer.ofTree P t) (Tree.peakNeed P t)
            (Reference.referenceXWidth inst) (Reference.referenceDataWidth inst)
            (Reference.referenceWorkWidth inst m) (Reference.referenceScratchWidth inst m) :=
  referencePeakL (PhaseProductLowerer.ofTree P t) (Tree.peakNeed P t)
    (PhaseProductLowerer.ofTree_walk P t) (PhaseProductLowerer.ofTree_cwalk P t) hP inst m

end QubitCount
end Shor

#print axioms Shor.QubitCount.orderFindingPeakL
#print axioms Shor.QubitCount.referencePeakL
#print axioms Shor.QubitCount.treeReferencePeak
