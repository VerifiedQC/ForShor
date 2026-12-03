import ForShor.ShorVerification.Implementation.Lowerer.Reference.BalancedFits
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedUL

/-!
# Qubit count: the sites of a balanced circuit that fit, through a lowerer

`QubitCount/Proofs/BalancedU.lean` (the sites part) with `Lw : PhaseProductLowerer` in place of the
policy. `SiteFitsAtL Lw R s` says a site given by its widths and spare capacities has its plan fit
(`planFitsOf Lw.need`): a site that fits (`Balanced.SiteFits`) does (`siteFitsL_at`), the four sites of
a multiplication whose `Balanced.CoreFits` hold do (`coreFitsL_sites`), a circuit that fits has its
sites fit (`coreFitsL_of_fits`), and at the reference layout over `Lw` every site fits the default rule
(`reference_sitesL`, from `reference_fitsL`). Where the four sites fit, the capacity-aware balanced
peaks, plain and semiclassical, are the width-only ones (`orderFindingPeakWithL_eq_U_of_sites`,
`orderFindingPeakSCWith_eq_U_of_sites`).
-/

namespace Shor
namespace QubitCount

open _root_.Shor.Balanced (Rule defaultRule)

/-- The fit conditions `sitePeakOf_eq_U` asks of a site `(wx, cx, wz, cz)`, through `Lw`'s need. -/
def SiteFitsAtL (Lw : PhaseProductLowerer) (R : Rule) (s : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (s.2.2.1 < s.1 → ∀ p, R.plan s.1 s.2.2.1 = some p →
    planFitsOf Lw.need p.lower p.top s.1 s.2.1 s.2.2.1 s.2.2.2 = true) ∧
  (s.1 < s.2.2.1 → ∀ p, R.plan s.2.2.1 s.1 = some p →
    planFitsOf Lw.need p.lower p.top s.2.2.1 s.2.2.2 s.1 s.2.1 = true)

/-- A site that fits, as the conditions of `SiteFitsAtL`. -/
lemma siteFitsL_at (Lw : PhaseProductLowerer) (R : Rule) {x z : ExtReg}
    (h : PhaseProductLowerer.Balanced.SiteFits Lw R x z) :
    SiteFitsAtL Lw R (x.width, x.capacity, z.width, z.capacity) := by
  unfold SiteFitsAtL PhaseProductLowerer.Balanced.SiteFits at *
  dsimp only at *
  refine ⟨fun hlt p hp => ?_, fun hlt p hp => ?_⟩
  · simp only [hlt, ↓reduceIte] at h
    rw [← fitsB_eq_planFitsL]
    exact h p hp
  · have hne : ¬ z.width < x.width := by omega
    simp only [hne, hlt, ↓reduceIte] at h
    rw [← fitsB_eq_planFitsL]
    exact h p hp

/-- The four sites of a modular multiplication whose sites fit. -/
lemma coreFitsL_sites (Lw : PhaseProductLowerer) (R : Rule) {N : ℕ} {D W S : ExtReg} {flag : ℕ}
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (h : PhaseProductLowerer.Balanced.CoreFits Lw R hmod hs4) :
    ∀ s ∈ orderFindingSites D.width D.capacity W.width W.capacity S.width S.capacity,
      SiteFitsAtL Lw R s := by
  have hDg : D.CanGrow 1 := le_trans (by norm_num) hmod.1
  have wid1x : (hmod.step1Workspace.xExt.grow 1).width = D.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; rfl
  have cap1x : (hmod.step1Workspace.xExt.grow 1).capacity = D.capacity - 2 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; exact step1_xcap hmod
  have wid1z : (hmod.step1Workspace.zExt.grow 1).width = W.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; rfl
  have cap1z : (hmod.step1Workspace.zExt.grow 1).capacity = W.capacity - 1 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; exact step1_zcap hmod
  have wid2x : (hmod.step2Workspace.xExt.grow 1).width = W.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; rfl
  have cap2x : (hmod.step2Workspace.xExt.grow 1).capacity = W.capacity - 1 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; exact step2_xcap hmod
  have wid2z : (hmod.step2Workspace.zExt.grow 1).width = D.width + 2 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
    show (D.grow 1).width + 1 = D.width + 2
    rw [ExtReg.width_grow D 1 hDg]
  have cap2z : (hmod.step2Workspace.zExt.grow 1).capacity = D.capacity - 2 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; exact step2_zcap hmod
  have wid4x : (hs4.mulWorkspace.xExt.grow 1).width = W.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; rfl
  have cap4x : (hs4.mulWorkspace.xExt.grow 1).capacity = W.capacity - 1 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
    show regSize hs4.mulWorkspace.xReserve - 1 = _
    rw [hs4.mul_xReserve_eq]; rfl
  have wid4z : (hs4.mulWorkspace.zExt.grow 1).width = S.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; rfl
  have cap4z : (hs4.mulWorkspace.zExt.grow 1).capacity = S.capacity - 1 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
    show regSize hs4.mulWorkspace.zReserve - 1 = _
    rw [hs4.mul_zReserve_eq]; rfl
  have wid5x : (hmod.step5Workspace.xExt.grow 1).width = D.width + 2 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
    show (D.grow 1).width + 1 = D.width + 2
    rw [ExtReg.width_grow D 1 hDg]
  have cap5x : (hmod.step5Workspace.xExt.grow 1).capacity = D.capacity - 2 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]; exact step5_xcap hmod
  have wid5z : (hmod.step5Workspace.zExt.grow 1).width = W.width + 1 := by
    rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; rfl
  have cap5z : (hmod.step5Workspace.zExt.grow 1).capacity = W.capacity - 1 := by
    rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]; exact step5_zcap hmod
  have h1 := siteFitsL_at Lw R h.step1
  have h2 := siteFitsL_at Lw R h.step2
  have h4 := siteFitsL_at Lw R h.step4
  have h5 := siteFitsL_at Lw R h.step5
  rw [wid1x, cap1x, wid1z, cap1z] at h1
  rw [wid2x, cap2x, wid2z, cap2z] at h2
  rw [wid4x, cap4x, wid4z, cap4z] at h4
  rw [wid5x, cap5x, wid5z, cap5z] at h5
  simp only [orderFindingSites, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  exact ⟨h1, h2, h4, h5⟩

/-- A modular multiplication that fits has its four sites fitting. -/
lemma coreFitsL_of_fits_core (Lw : PhaseProductLowerer) (R : Rule) (c N ctrl : ℕ)
    {D W S : ExtReg} {flag : ℕ} (hmod : ModMulCircuitWorkspaceOK D W)
    (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (h : PhaseProductLowerer.Balanced.Fits Lw R (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) :
    PhaseProductLowerer.Balanced.CoreFits Lw R hmod hs4 := by
  unfold CmodMulInPlaceCore step1 step2 step3 step4 step5 cmpLtNW fastConstMulInto cmpLtNWDifference
    IQFT Gate.PhaseProdUsing Gate.CPhaseProdUsing at h
  simp only [PhaseProductLowerer.Balanced.Fits] at h
  exact ⟨by tauto, by tauto, by tauto, by tauto⟩

/-- An order-finding circuit with a nonempty exponent register that fits has its
four sites fitting. -/
lemma coreFitsL_of_fits (Lw : PhaseProductLowerer) (R : Rule) (a N : ℕ) (x y work scratch : ExtReg)
    (flag : ℕ) (hmod : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hf : PhaseProductLowerer.Balanced.Fits Lw R (orderFindingApprox a N x y work scratch flag hmod hstep4))
    (hx : x.width ≠ 0) : PhaseProductLowerer.Balanced.CoreFits Lw R hmod hstep4 := by
  unfold orderFindingApprox modExpApproxValid at hf
  obtain ⟨q, rest, hq⟩ : ∃ q rest, x.active.qubits = q :: rest := by
    cases hl : x.active.qubits with
    | nil => exact absurd (by simp [ExtReg.width, regSize, Reg.width, hl]) hx
    | cons q rest => exact ⟨q, rest, rfl⟩
  rw [hq] at hf
  simp only [modExpApproxStepsValid, PhaseProductLowerer.Balanced.Fits] at hf
  exact coreFitsL_of_fits_core Lw R _ N q hmod hstep4 (by tauto)


/-! ## The reference layout -/

/-- The reference layout's four sites fit the default rule through `Lw`. -/
theorem reference_coreFitsL (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    PhaseProductLowerer.Balanced.CoreFits L defaultRule
      (PhaseProductLowerer.Reference.reference_modMulCircuitWorkspaceOK L inst m)
      (PhaseProductLowerer.Reference.reference_step4Workspace L inst m) :=
  coreFitsL_of_fits L _ inst.a inst.N _ _ _ _ _ _ _
    (PhaseProductLowerer.Balanced.reference_fitsL L inst m)
    (PhaseProductLowerer.Reference.referenceX_pos L inst m).ne'

/-- The four sites of the reference multiplier, as widths and spare capacities, fit the default
rule through `Lw`. -/
theorem reference_sitesL (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ s ∈ orderFindingSites (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.width
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.capacity
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.width
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.capacity
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.width
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.capacity,
      SiteFitsAtL L defaultRule s :=
  coreFitsL_sites L _ _ _ (reference_coreFitsL L inst m)

/-! ## The width-only count -/

/-- Where the four sites fit, the capacity-aware balanced order-finding peak through `Lw` is the
width-only one. -/
theorem orderFindingPeakWithL_eq_U_of_sites (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (R : Rule)
    (xW dW dC wW wC sW sC : ℕ) (h : ∀ s ∈ orderFindingSites dW dC wW wC sW sC, SiteFitsAtL Lw R s) :
    Rec.orderFindingPeakWithL Lw need (sitePeakOf need Lw.need R) xW dW dC wW wC sW sC
      = _root_.Shor.orderFindingPeakWith Lw.policy.negation
          (fun wx _ wz _ => _root_.Shor.sitePeakU need R wx wz) (Rec.qftPeakOf need)
          xW dW 0 wW 0 sW 0 := by
  simp only [orderFindingSites, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, SiteFitsAtL] at h
  obtain ⟨h1, h2, h4, h5⟩ := h
  rw [orderFindingPeakWithL_eq]
  unfold _root_.Shor.orderFindingPeakWith _root_.Shor.modMulPeakWith _root_.Shor.modMulPhasePeaksWith
  dsimp only
  rw [sitePeakOf_eq_U _ _ _ _ _ _ _ h1, sitePeakOf_eq_U _ _ _ _ _ _ _ h2,
    sitePeakOf_eq_U _ _ _ _ _ _ _ h4, sitePeakOf_eq_U _ _ _ _ _ _ _ h5]

/-- Where the four sites fit, the capacity-aware balanced semiclassical peak through `Lw` is the
width-only one. -/
theorem orderFindingPeakSCWith_eq_U_of_sites (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (R : Rule) (dW dC wW wC sW sC : ℕ)
    (h : ∀ s ∈ orderFindingSites dW dC wW wC sW sC, SiteFitsAtL Lw R s) :
    _root_.Shor.orderFindingPeakSCWith Lw.policy.negation (sitePeakOf need Lw.need R)
        (Rec.qftPeakOf need) dW dC wW wC sW sC
      = _root_.Shor.orderFindingPeakSCWith Lw.policy.negation
          (fun wx _ wz _ => _root_.Shor.sitePeakU need R wx wz) (Rec.qftPeakOf need)
          dW 0 wW 0 sW 0 := by
  simp only [orderFindingSites, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, SiteFitsAtL] at h
  obtain ⟨h1, h2, h4, h5⟩ := h
  unfold _root_.Shor.orderFindingPeakSCWith _root_.Shor.modMulPeakWith _root_.Shor.modMulPhasePeaksWith
  dsimp only
  rw [sitePeakOf_eq_U _ _ _ _ _ _ _ h1, sitePeakOf_eq_U _ _ _ _ _ _ _ h2,
    sitePeakOf_eq_U _ _ _ _ _ _ _ h4, sitePeakOf_eq_U _ _ _ _ _ _ _ h5]

end QubitCount
end Shor
