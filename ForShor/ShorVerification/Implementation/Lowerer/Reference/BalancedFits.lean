import ForShor.ShorVerification.Implementation.Lowerer.Reference.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Readiness
import ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Fits
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMul

/-!
# Balanced phase products through a lowerer: the sites whose plans fit

`Reference/Balanced/Proofs/Fits.lean` with `L : PhaseProductLowerer` in place of the policy. The pass
without the fit check (`Balanced.balanceU`, upstream's, policy-free) is the guarded pass through `L`
(`PhaseProductLowerer.Balanced.balance L R`) wherever every site's plan fits `L`'s fit check
(`Balanced.Fits L R`): `balanceU_eq`, `balanceU_ok`, `lowerGate_balanceU`. The default rule's blocks
are well formed, so its plan fits whenever the operands hold its `siteNeed L` (`siteFits_of_siteNeed`),
and the reference layout over `L` holds it at every site of every instance (`reference_fitsL`).

At `ofPolicy P` the fit check is upstream's (`fitsB_ofPolicy`), so `SiteFits` and `Fits` agree with
upstream's (`siteFits_ofPolicy_iff`, `fits_ofPolicy_iff`).
-/

namespace Shor

namespace PhaseProductLowerer

namespace Balanced

open Gate
open _root_.Shor.Balanced (Ctl Rule Block PlanWF defaultRule defaultPlan_wf splitGate siteGateU balanceU)
open _root_.Shor.Reference

/-! ## The claims -/

/-- The rule's plan at a site fits the operands' spare qubits, through `L`'s fit check. -/
def SiteFits (L : PhaseProductLowerer) (R : Rule) (x z : ExtReg) : Prop :=
  if z.width < x.width then
    ∀ p, R.plan x.width z.width = some p → fitsB L p.lower p.top x z = true
  else if x.width < z.width then
    ∀ p, R.plan z.width x.width = some p → fitsB L p.lower p.top z x = true
  else True

/-- Every phase-product site's plan fits, through `L`'s fit check. -/
def Fits (L : PhaseProductLowerer) (R : Rule) : Gate → Prop
  | .seq U V => Fits L R U ∧ Fits L R V
  | .adj U => Fits L R U
  | .SignedPhaseProd _ x z => SiteFits L R x z
  | .CSignedPhaseProd _ _ x z => SiteFits L R x z
  | _ => True

theorem siteFits_ofPolicy_iff (P : ShorLoweringPolicy) (R : Rule) (x z : ExtReg) :
    SiteFits (ofPolicy P) R x z ↔ _root_.Shor.Balanced.SiteFits P R x z := by
  unfold SiteFits _root_.Shor.Balanced.SiteFits
  simp only [fitsB_ofPolicy]

theorem fits_ofPolicy_iff (P : ShorLoweringPolicy) (R : Rule) :
    ∀ G : Gate, Fits (ofPolicy P) R G ↔ _root_.Shor.Balanced.Fits P R G
  | .seq U V => by
      simp only [Fits, _root_.Shor.Balanced.Fits, fits_ofPolicy_iff P R U, fits_ofPolicy_iff P R V]
  | .adj U => by simp only [Fits, _root_.Shor.Balanced.Fits, fits_ofPolicy_iff P R U]
  | .SignedPhaseProd _ x z => siteFits_ofPolicy_iff P R x z
  | .CSignedPhaseProd _ _ x z => siteFits_ofPolicy_iff P R x z
  | .id | .H _ | .X _ | .CNOT _ _ | .Toffoli _ _ _ | .QFT _ | .RadixReverse _ _
  | .CmpGeConst _ _ _ _ | .CSubConst _ _ _ _ | .ShiftL _ _ | .ShiftR _ _ | .Negate _
  | .AddScaled _ _ _ _ | .zeroExtend _ _ | .signExtend _ _ | .zeroDealloc _ _ | .signDealloc _ _
  | .idealCtrlModMul _ _ _ _ => Iff.rfl

/-! ## The pass without the fit check is the guarded pass -/

theorem siteGateU_eq {L : PhaseProductLowerer} {R : Rule} (c : Ctl) (φ : Angle) {x z : ExtReg}
    (h : SiteFits L R x z) : siteGateU R c φ x z = siteGate L R c φ x z := by
  unfold siteGateU siteGate SiteFits at *
  split_ifs at h ⊢ with h1 h2
  · cases hp : R.plan x.width z.width with
    | none => rfl
    | some p => simp [h p hp]
  · cases hp : R.plan z.width x.width with
    | none => rfl
    | some p => simp [h p hp]
  · rfl

theorem balanceU_eq {L : PhaseProductLowerer} {R : Rule} :
    ∀ G : Gate, Fits L R G → balanceU R G = balance L R G
  | .seq U V, h => by
      simp only [balanceU, balance]
      rw [balanceU_eq U h.1, balanceU_eq V h.2]
  | .adj U, h => by
      simp only [balanceU, balance]
      rw [balanceU_eq U h]
  | .SignedPhaseProd φ x z, h => siteGateU_eq .none φ h
  | .CSignedPhaseProd q φ x z, h => siteGateU_eq (.ctrl q) φ h
  | .id, _ | .H _, _ | .X _, _ | .CNOT _ _, _ | .Toffoli _ _ _, _ | .QFT _, _
  | .RadixReverse _ _, _ | .CmpGeConst _ _ _ _, _ | .CSubConst _ _ _ _, _ | .ShiftL _ _, _
  | .ShiftR _ _, _ | .Negate _, _ | .AddScaled _ _ _ _, _ | .zeroExtend _ _, _
  | .signExtend _ _, _ | .zeroDealloc _ _, _ | .signDealloc _ _, _
  | .idealCtrlModMul _ _ _ _, _ => rfl

theorem balanceU_ok (L : PhaseProductLowerer) (R : Rule) (G : Gate)
    (hw : L.GateWorkspaceOK G) (hf : Fits L R G) : L.GateWorkspaceOK (balanceU R G) := by
  rw [balanceU_eq G hf]
  exact balance_ok L R G hw

/-- **Lowering the unconditionally balanced circuit through `L` is lowering the guarded one**, where
every site's plan fits. -/
theorem lowerGate_balanceU (L : PhaseProductLowerer) (R : Rule) (G : Gate)
    (hw : L.GateWorkspaceOK G) (hf : Fits L R G) :
    L.lowerGate (balanceU R G) (balanceU_ok L R G hw hf)
      = L.lowerGate (balance L R G) (balance_ok L R G hw) :=
  lowerGate_congr L (balanceU_eq G hf) _ _

/-! ## Well-formed plans fit operands that hold their need -/

/-- A plan with well-formed blocks fits operands that hold its `planNeed`. -/
theorem fitsB_of_planNeed {L : PhaseProductLowerer} :
    ∀ {bs : List Block} {t : ℕ} {x z : ExtReg}, PlanWF bs t x.width z.width →
      (planNeed L bs t x.width z.width).1 ≤ x.capacity →
      (planNeed L bs t x.width z.width).2 ≤ z.capacity → fitsB L bs t x z = true
  | [], t, x, z, hwf, hx, hz => by
      simp only [PlanWF] at hwf
      simp only [planNeed, _root_.Shor.Balanced.planNeedOf] at hx hz
      exact fitsB_nil.mpr ⟨hwf.1, hwf.2, hx, hz⟩
  | b :: bs, t, x, z, hwf, hx, hz => by
      obtain ⟨h1, h2, h3, hrest⟩ := hwf
      simp only [planNeed, _root_.Shor.Balanced.planNeedOf, max_le_iff] at hx hz
      rw [← _root_.Shor.Balanced.highPart_width x b.w] at hrest hx hz
      exact fitsB_cons.mpr ⟨h1, h2, h3, hx.1, hz.1, fitsB_of_planNeed hrest hx.2 hz.2⟩

/-- A site whose operands hold the default rule's `siteNeed` fits. -/
theorem siteFits_of_siteNeed (L : PhaseProductLowerer) {x z : ExtReg}
    (hx : (siteNeed L defaultRule x.width z.width).1 ≤ x.capacity)
    (hz : (siteNeed L defaultRule x.width z.width).2 ≤ z.capacity) :
    SiteFits L defaultRule x z := by
  unfold SiteFits
  unfold siteNeed _root_.Shor.Balanced.siteNeedOf at hx hz
  split_ifs at hx hz ⊢ with h1 h2
  · intro p hp
    simp only [hp] at hx hz
    exact fitsB_of_planNeed (defaultPlan_wf hp) hx hz
  · intro p hp
    simp only [hp] at hx hz
    exact fitsB_of_planNeed (defaultPlan_wf hp) hz hx

theorem siteFits_of_bounds (L : PhaseProductLowerer) {x z : ExtReg} {wx cx wz cz : ℕ}
    (hx : x.width = wx) (hcx : x.capacity = cx) (hz : z.width = wz) (hcz : z.capacity = cz)
    (h1 : (siteNeed L defaultRule wx wz).1 ≤ cx) (h2 : (siteNeed L defaultRule wx wz).2 ≤ cz) :
    SiteFits L defaultRule x z := by
  subst hx hcx hz hcz
  exact siteFits_of_siteNeed L h1 h2

/-! ## `Fits` for the order-finding circuit, from its four sites -/

/-- The four phase-product sites of one controlled modular multiplication fit. -/
structure CoreFits (L : PhaseProductLowerer) (R : Rule) {N : ℕ} {data work scratch : ExtReg}
    {flag : ℕ} (hmod : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) : Prop where
  step1 : SiteFits L R (hmod.step1Workspace.xExt.grow 1) (hmod.step1Workspace.zExt.grow 1)
  step2 : SiteFits L R (hmod.step2Workspace.xExt.grow 1) (hmod.step2Workspace.zExt.grow 1)
  step4 : SiteFits L R (hstep4.mulWorkspace.xExt.grow 1) (hstep4.mulWorkspace.zExt.grow 1)
  step5 : SiteFits L R (hmod.step5Workspace.xExt.grow 1) (hmod.step5Workspace.zExt.grow 1)

lemma fits_H_reg (L : PhaseProductLowerer) (R : Rule) (r : Reg) : Fits L R (H_reg r) := by
  unfold H_reg
  suffices h : ∀ (l : List ℕ) (acc : Gate), Fits L R acc →
      Fits L R (l.foldl (fun acc q => (Gate.H q) ;; acc) acc) from h _ _ trivial
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons q l ih => intro acc h; exact ih _ ⟨trivial, h⟩

lemma fits_initY1 (L : PhaseProductLowerer) (R : Rule) (y : Reg) : Fits L R (initY1 y) := by
  unfold initY1
  split <;> trivial

lemma fits_core (L : PhaseProductLowerer) (R : Rule) (c N ctrl : ℕ) {data work scratch : ExtReg}
    {flag : ℕ} (hmod : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (h : CoreFits L R hmod hstep4) :
    Fits L R (CmodMulInPlaceCore c N ctrl data work scratch flag hmod hstep4) := by
  unfold CmodMulInPlaceCore step1 step2 step3 step4 step5 cmpLtNW fastConstMulInto cmpLtNWDifference
    IQFT Gate.PhaseProdUsing Gate.CPhaseProdUsing
  simp [Fits, fits_H_reg, h.step1, h.step2, h.step4, h.step5]

lemma fits_steps (L : PhaseProductLowerer) (R : Rule) (a N : ℕ) {data work scratch : ExtReg}
    {flag : ℕ} (hmod : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (h : CoreFits L R hmod hstep4) :
    ∀ (e : ℕ) (ctrls : List ℕ),
      Fits L R (modExpApproxStepsValid a N data work scratch flag hmod hstep4 e ctrls)
  | _, [] => trivial
  | e, ctrl :: ctrls => by
      simp only [modExpApproxStepsValid, Fits]
      exact ⟨fits_core L R _ N ctrl hmod hstep4 h, fits_steps L R a N hmod hstep4 h (e + 1) ctrls⟩

/-- `Fits` for the order-finding circuit follows from its four sites. -/
theorem fits_orderFindingApprox (L : PhaseProductLowerer) (R : Rule) (a N : ℕ)
    (x y work scratch : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) (h : CoreFits L R hmod hstep4) :
    Fits L R (orderFindingApprox a N x y work scratch flag hmod hstep4) := by
  unfold orderFindingApprox modExpApproxValid IQFT
  simp [Fits, fits_H_reg, fits_initY1, fits_steps L R a N hmod hstep4 h]

/-- The four sites of one modular multiplication fit the default rule on registers holding the
reserve `referenceSiteReserve` sizes. -/
lemma coreFits_of_reserve (L : PhaseProductLowerer) {N : ℕ} {X D W S : ExtReg} {flag : ℕ}
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (hD : (shorWorkspaceNeedOf (qftWorkspaceNeed L) (Reference.referenceSiteReserve L) X D W S).data
      ≤ D.capacity)
    (hW : (shorWorkspaceNeedOf (qftWorkspaceNeed L) (Reference.referenceSiteReserve L) X D W S).auxiliary
      ≤ W.capacity)
    (hS : (shorWorkspaceNeedOf (qftWorkspaceNeed L) (Reference.referenceSiteReserve L) X D W S).scratch
      ≤ S.capacity) :
    CoreFits L defaultRule hmod hs4 := by
  simp only [shorWorkspaceNeedOf, Reference.referenceSiteReserve, max_le_iff] at hD hW hS
  obtain ⟨hd1, -, hd2, hd5⟩ := hD
  obtain ⟨-, hw1, hw2, hw4, hw5⟩ := hW
  obtain ⟨-, hs4c⟩ := hS
  have hDg : D.CanGrow 1 := hmod.data_canGrow_one
  have le_sub_of_add_max : ∀ {k a b c : ℕ}, k + max a b ≤ c → b ≤ c - k := fun h => by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine siteFits_of_bounds L (wx := D.width + 1) (cx := D.capacity - 2) (wz := W.width + 1)
      (cz := W.capacity - 1) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      exact QubitCount.step1_xcap hmod
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      exact QubitCount.step1_zcap hmod
    · exact le_sub_of_add_max hd1
    · exact le_sub_of_add_max hw1
  · refine siteFits_of_bounds L (wx := W.width + 1) (cx := W.capacity - 1) (wz := D.width + 2)
      (cz := D.capacity - 2) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      exact QubitCount.step2_xcap hmod
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      show (D.grow 1).width + 1 = D.width + 2
      rw [ExtReg.width_grow D 1 hDg]
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      exact QubitCount.step2_zcap hmod
    · exact le_sub_of_add_max hw2
    · exact le_sub_of_add_max hd2
  · refine siteFits_of_bounds L (wx := W.width + 1) (cx := W.capacity - 1) (wz := S.width + 1)
      (cz := S.capacity - 1) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      show regSize hs4.mulWorkspace.xReserve - 1 = _
      rw [hs4.mul_xReserve_eq]
      rfl
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      show regSize hs4.mulWorkspace.zReserve - 1 = _
      rw [hs4.mul_zReserve_eq]
      rfl
    · exact le_sub_of_add_max hw4
    · exact le_sub_of_add_max hs4c
  · refine siteFits_of_bounds L (wx := D.width + 2) (cx := D.capacity - 2) (wz := W.width + 1)
      (cz := W.capacity - 1) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      show (D.grow 1).width + 1 = D.width + 2
      rw [ExtReg.width_grow D 1 hDg]
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.xExt_canGrow _)]
      exact QubitCount.step5_xcap hmod
    · rw [ExtReg.width_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      rfl
    · rw [ExtReg.capacity_grow _ 1 (Gate.PhaseProdWorkspace.zExt_canGrow _)]
      exact QubitCount.step5_zcap hmod
    · exact le_sub_of_add_max hd5
    · exact le_sub_of_add_max hw5

/-! ## The reference layout fits the default rule at every site -/

/-- **Every reference layout over `L` fits the default rule's plan at every site**, through `L`'s
fit check. -/
theorem reference_fitsL (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Fits L defaultRule
      (orderFindingApprox inst.a inst.N
        (Reference.allocateReferenceLayout L inst m).x (Reference.allocateReferenceLayout L inst m).data
        (Reference.allocateReferenceLayout L inst m).work
        (Reference.allocateReferenceLayout L inst m).scratch
        (Reference.allocateReferenceLayout L inst m).flag
        (Reference.reference_modMulCircuitWorkspaceOK L inst m)
        (Reference.reference_step4Workspace L inst m)) := by
  have hneed : shorWorkspaceNeedOf (qftWorkspaceNeed L) (Reference.referenceSiteReserve L)
      (Reference.allocateReferenceLayout L inst m).x (Reference.allocateReferenceLayout L inst m).data
      (Reference.allocateReferenceLayout L inst m).work
      (Reference.allocateReferenceLayout L inst m).scratch
      = Reference.referenceWorkspaceNeed L inst m :=
    Reference.reference_workspaceNeed_eq L inst m
  refine fits_orderFindingApprox _ _ _ _ _ _ _ _ _ _ _
    (coreFits_of_reserve L (X := (Reference.allocateReferenceLayout L inst m).x) _ _ ?_ ?_ ?_)
  · rw [hneed, Reference.allocateReferenceLayout_data_capacity, Reference.referenceDataReserveSize]
    exact le_max_right _ _
  · rw [hneed, Reference.allocateReferenceLayout_work_capacity, Reference.referenceWorkReserveSize]
    exact le_max_right _ _
  · rw [hneed, Reference.allocateReferenceLayout_scratch_capacity,
      Reference.referenceScratchReserveSize]
    exact le_max_right _ _

/-- At the policy instance this is upstream's `Balanced.reference_fits`. -/
theorem reference_fitsL_ofPolicy (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    _root_.Shor.Balanced.Fits P defaultRule
      (orderFindingApprox inst.a inst.N
        (allocateReferenceLayout P inst m).x (allocateReferenceLayout P inst m).data
        (allocateReferenceLayout P inst m).work (allocateReferenceLayout P inst m).scratch
        (allocateReferenceLayout P inst m).flag
        (reference_modMulCircuitWorkspaceOK P inst m) (reference_step4Workspace P inst m)) :=
  (fits_ofPolicy_iff P defaultRule _).mp (reference_fitsL (ofPolicy P) inst m)

end Balanced

end PhaseProductLowerer

end Shor
