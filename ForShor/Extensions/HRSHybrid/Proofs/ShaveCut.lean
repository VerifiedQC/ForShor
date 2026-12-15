import ForShor.Extensions.HRSHybrid.ShaveCut
import ForShor.Extensions.HRSHybrid.Proofs.ShaveFlag

/-!
# The AF hybrid with approximate CT cuts: proofs (by hand)

**Why no new math.** The AF middle is exact on **every** code (P-AF9's `afMiddle_exact`), so the hybrid's own
`approxCTWith_error_on_of_exact` (stated for any middle exact on the pool code) applies to `approxCTWith (afMiddle L) t`
with the empty pools, whose code holds on every basis state: the truncated AF transform is within
`ctBound (regSize r) t` of the exact AF transform, on all states. `leadingBit` / `classic` slots are ApproxQFT's
direct-`CPhase` plans, certified on every code (`aqftSlot_qftErrorOn`, `classicSlot_qftErrorOn`). The stacking theorems
(`coreFor_error_stacked`, `coreForFlag_error_stacked`, `stage3_withCmp_error`, `stage3Flag_withCmp_error`,
`stage4_withCmp_error`) are generic in the exact provider. Every AF transform, cut or not, walks at `+0`
(`approxCTWith_afMiddle_walk` below, the induction of P-AF9's `scaledCT_afMiddle_walk` on `leadingCTWith`), so the
peaks are the uncut ones.

* `afCutSlot_qftErrorOn`, `afMember_error`: the slot judgments;
* `afCutCore_error`: the cut core against the uncut AF core, on all states, grade `cutAllowance ctx a flag`;
* `cutAllowance_eq`: its closed form (odd modulus);
* `afCutCore_peak` / `afCutPeak2048`: 4,399; `afCutCore_walk_frame`: `+0` from every `HybridSpace`;
* `AFCutG.measured` / `AFCutG.coherent`: the whole circuits, each round charged `stepErr 1600 η + A`;
* `AFCutG.peak`: 8,495.
-/

open Shor Hybrid HybridLayout ArithmeticAQFT ArithmeticAQFT.Submission
open Shor.IR.HRSHybrid.ShaveCert
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace Hybrid.AFCut

open Shor.QubitCount Hybrid.AFProvider

/-- The empty pools' code holds on every basis state, so its retained code is everything. -/
theorem mem_retainedCode_emptyPools (ψ : Model.State) : ψ ∈ retainedCode emptyPools.code := by
  have hle : Set.range (Finsupp.basisSingleOne (R := ℂ) (ι := Model.ModelBasis)) ⊆
      { φ | ∃ b, emptyPools.code b ∧ φ = Model.ket b } := by
    rintro _ ⟨b, rfl⟩
    exact ⟨b, fun q hq => by simp [emptyPools, Reg.empty] at hq, by simp [Model.ket]⟩
  have h := Submodule.span_mono (R := ℂ) hle
  rw [(Finsupp.basisSingleOne (R := ℂ) (ι := Model.ModelBasis)).span_eq] at h
  exact h Submodule.mem_top

theorem emptyPools_writeStable (r : Reg) : WriteStable r emptyPools.code :=
  poolCode_writeStable emptyPools fun q hq => by simp [emptyPools, Reg.empty] at hq

theorem emptyPools_disjoint (r : Reg) :
    r.qubits.Disjoint (emptyPools.X.qubits ++ emptyPools.Z.qubits) := by
  intro q _ hq
  simp [emptyPools, Reg.empty] at hq

section Slots
variable (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
include hN hP

/-- **A cut comparator member** is within `memberBound` of the exact AF member, on all states. -/
theorem afMember_error (c : Option ℕ) (r : Reg) :
    GateErrorOn (retainedCode emptyPools.code) (afMemberSlot L c r) (scaledCT (afMiddle L) 1 r)
      (memberBound c (regSize r)) := by
  cases c with
  | none => exact GateErrorOn.refl _ _
  | some t =>
    exact approxCTWith_error_on_of_exact (afMiddle L) (AFP9.afMiddle_exact L hN hP emptyPools.code) t r
      (emptyPools_disjoint r)

/-- **A cut `work`/`data` transform** is within `cutBound` of ForShor's QFT, on all states. -/
theorem afCutSlot_qftErrorOn (c : Option _root_.Shor.HybridCut) (r : Reg) :
    QFTErrorOn emptyPools.code (afCutSlot L c r) r (cutBound c (regSize r)) := by
  have hlaw : ScaledLaw Model.qs emptyPools.code (scaledCT (afMiddle L) 1 r) 1 r :=
    scaledCT_law Model.qs (AFP9.afMiddle_exact L hN hP emptyPools.code) (by decide) (emptyPools_writeStable r)
  match c with
  | none => exact QFTErrorOn.of_law hlaw
  | some (.truncated t) => exact QFTErrorOn.of_gateErrorOn (afMember_error L hN hP (some t) r) hlaw
  | some (.leadingBit t) => exact aqftSlot_qftErrorOn _ t r
  | some (.classic m) => exact classicSlot_qftErrorOn _ m r

end Slots

/-! ## The cut core against the uncut core -/

theorem afCutCore_error (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
    {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    GateErrorOn (retainedCode emptyPools.code)
      (afCutCoreFor L a flag (configContext cfg) (coreStep3Layout cfg profile))
      (afExactCoreFor L flag (configContext cfg) (coreStep3Layout cfg profile))
      (cutAllowance (configContext cfg) a flag) := by
  have hpl := AFP14.sf_afCorePools cfg
  have hS := AFP9.afProvider_exact L hN hP cfg profile iso emptyPools hpl
  have hNlt := coreStep3_fits cfg profile
  have ad := coreLayout_admitted cfg profile
  have e1 := afCutSlot_qftErrorOn L hN hP a.t1 (configContext cfg).work.active
  have e2 := afCutSlot_qftErrorOn L hN hP a.t2 (dataCarry (configContext cfg))
  have e5 := afCutSlot_qftErrorOn L hN hP a.t5 (configContext cfg).work.active
  have h4 := SiteProvider.stage4_withCmp_error hS hpl ad (afMemberSlot L a.wide) (afMemberSlot L a.carry)
    (fz := afMemberSlot L a.accum) (f1 := afMemberSlot L a.low)
    (afMember_error L hN hP a.accum _) (afMember_error L hN hP a.low _)
  cases flag with
  | false =>
    have h3 := SiteProvider.stage3_withCmp_error hS hpl (coreStep3Layout cfg profile) hNlt
      (afMemberSlot L a.accum) (afMemberSlot L a.low) (fw := afMemberSlot L a.wide) (fd := afMemberSlot L a.carry)
      (afMember_error L hN hP a.wide _) (afMember_error L hN hP a.carry _)
    have h := SiteProvider.coreFor_error_stacked hS hpl (coreStep3Layout cfg profile) hNlt ad
      (q1 := afCutSlot L a.t1) (q2 := afCutSlot L a.t2) (q5 := afCutSlot L a.t5) e1 e2 h3 h4 e5
    refine GateErrorOn.le h (le_of_eq ?_)
    simp only [cutAllowance, Bool.false_eq_true, if_false]
  | true =>
    have hF := AFFlag.afProvider_flagSlot L hN hP _ _ hpl
    have h3 := SiteProvider.stage3Flag_withCmp_error hS hF hpl (coreStep3Layout cfg profile)
      (afMemberSlot L a.accum) (afMemberSlot L a.low) (fw := afMemberSlot L a.wide) (fd := afMemberSlot L a.carry)
      (afMember_error L hN hP a.wide _) (afMember_error L hN hP a.carry _)
    have h := SiteProvider.coreForFlag_error_stacked hS hF hpl (coreStep3Layout cfg profile) hNlt ad
      (q1 := afCutSlot L a.t1) (q2 := afCutSlot L a.t2) (q5 := afCutSlot L a.t5) e1 e2 h3 h4 e5
    refine GateErrorOn.le h (le_of_eq ?_)
    simp only [cutAllowance, if_true]

/-- **The allowance in closed form** (odd modulus, `0 < w`). -/
theorem cutAllowance_eq (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (hw : 0 < ctx.work.width) (hodd : ctx.N % 2 = 1) :
    cutAllowance ctx a flag = cutAllowanceW a flag ctx.data.width ctx.work.width := by
  have e1 : regSize ctx.work.active = ctx.work.width := rfl
  unfold cutAllowance cutAllowanceW
  rw [e1, regSize_dataCarry, regSize_wideOf (ctx := ctx) hw, regSize_flagWordOf ctx, regSize_accum, regSize_lowWork,
    valuation_eq_zero_of_odd (ctx := ctx) hodd, Nat.sub_zero]
  cases flag <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring

/-! ## Walks, footprint and peaks -/

section Walk
variable (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
  (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
include hN hP hPW hCW

/-- **The truncated AF transform walks at `0`.** -/
theorem approxCTWith_afMiddle_walk (Ls : Finset ℕ) (t : ℕ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regQubitSet r ⊆ Ls →
      WalkFact (scratchFor L.policy.negation) Ls (approxCTWith (afMiddle L) t r) 0 := by
  have h8 : ∀ (X Z : Reg), Shor.Disjoint X Z → regQubitSet X ⊆ Ls → regQubitSet Z ⊆ Ls →
      ∀ θ, WalkFact (scratchFor L.policy.negation) Ls (afMiddle L X Z θ) 0 :=
    fun X Z hd hX hZ θ => (AFP9.afSites_walk L hN hP hPW hCW Ls X Z hd hX hZ).1 θ
  intro n
  induction n with
  | zero =>
    intro r hr _
    change WalkFact _ Ls (leadingCTWith (afMiddle L) t r) 0
    rw [leadingCTWith_of_zero _ _ (by omega)]
    exact WalkFact.id
  | succ n ih =>
    intro r hr hL
    change WalkFact _ Ls (leadingCTWith (afMiddle L) t r) 0
    by_cases h0 : regSize r = 0
    · rw [leadingCTWith_of_zero _ _ h0]
      exact WalkFact.id
    by_cases h1 : regSize r = 1
    · rw [leadingCTWith_of_one _ _ h1]
      apply WalkFact.H
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    rw [leadingCTWith_of_two _ _ h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) ((regQubitSet_rightReg r).trans hL)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) ((regQubitSet_leftReg r).trans hL)
    have hdis : Shor.Disjoint (highReg (leftReg r) t) (highReg (rightReg r) t) := by
      apply List.disjoint_of_subset_left (fun _ h => List.mem_of_mem_drop h)
      apply List.disjoint_of_subset_right (fun _ h => List.mem_of_mem_drop h)
      exact AF7aH.leftRight_disj r
    have fM := h8 _ _ hdis (((regQubitSet_highReg _ t).trans (regQubitSet_leftReg r)).trans hL)
      (((regQubitSet_highReg _ t).trans (regQubitSet_rightReg r)).trans hL)
      (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t)))
    have fX := WalkFact.RadixReverse L.policy.negation (regSize r / 2) hL
    refine (fR.seq (fM.seq (fL.seq fX))).congr ?_
    simp

theorem afCutSlot_walk (Ls : Finset ℕ) (c : Option _root_.Shor.HybridCut) {r : Reg} (hr : regQubitSet r ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (afCutSlot L c r) 0 :=
  match c with
  | none => AFP9.scaledCT_afMiddle_walk L hN hP hPW hCW Ls 1 _ r le_rfl hr
  | some (.truncated t) => approxCTWith_afMiddle_walk L hN hP hPW hCW Ls t _ r le_rfl hr
  | some (.leadingBit t) => aqftSlot_fact _ t hr
  | some (.classic m) => classicSlot_fact _ m hr

theorem afMemberSlot_walk (Ls : Finset ℕ) (c : Option ℕ) {r : Reg} (hr : regQubitSet r ⊆ Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (afMemberSlot L c r) 0 :=
  match c with
  | none => AFP9.scaledCT_afMiddle_walk L hN hP hPW hCW Ls 1 _ r le_rfl hr
  | some t => approxCTWith_afMiddle_walk L hN hP hPW hCW Ls t _ r le_rfl hr

theorem afCutProvider_walks {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) (a : _root_.Shor.HybridApproxCT) :
    (afCutProvider L (configContext cfg) a).Walks (configContext cfg) L.policy.negation afTerms :=
  have hW := AFProvider.afProvider_walks L hN hPW hCW hP cfg profile iso
  { hW with
    qft1 := afCutSlot_walk L hN hP hPW hCW _ a.t1 work_sub_hybridBase
    qft2 := afCutSlot_walk L hN hP hPW hCW _ a.t2 dataCarry_sub_hybridBase
    qft5 := afCutSlot_walk L hN hP hPW hCW _ a.t5 work_sub_hybridBase
    cmpWide := afMemberSlot_walk L hN hP hPW hCW _ a.wide (wideOf_sub_hybridBase (configContext_work_pos cfg profile))
    cmpCarry := afMemberSlot_walk L hN hP hPW hCW _ a.carry dataCarry_sub_hybridBase
    cmpAccum := afMemberSlot_walk L hN hP hPW hCW _ a.accum accum_sub_hybridBase
    cmpLow := afMemberSlot_walk L hN hP hPW hCW _ a.low lowWork_sub_hybridBase }

theorem afCutProvider_flagWalk (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) :
    (afCutProvider L ctx a).FlagWalk ctx L.policy.negation afTerms :=
  ⟨afMemberSlot_walk L hN hP hPW hCW _ a.wide flagWordOf_sub_hybridBase⟩

end Walk

section Foot
variable (L : PhaseProductLowerer) (hmid : MiddleOwnedFootIn emptyPools.wires (afMiddle L))
include hmid

theorem afCutSlot_foot (c : Option _root_.Shor.HybridCut) (r : Reg) :
    (afCutSlot L c r).ownedFoot ⊆ r.qubits.toFinset ∪ emptyPools.wires :=
  match c with
  | none => scaledCT_ownedFoot_in _ hmid 1 r
  | some (.truncated t) => leadingCTWith_ownedFoot_in _ hmid t _ r le_rfl
  | some (.leadingBit _) => (lowerPlan_ownedFoot _).trans Finset.subset_union_left
  | some (.classic m) => classicSlot_ownedFoot _ m r

theorem afMemberSlot_foot (c : Option ℕ) (r : Reg) :
    (afMemberSlot L c r).ownedFoot ⊆ r.qubits.toFinset ∪ emptyPools.wires :=
  match c with
  | none => scaledCT_ownedFoot_in _ hmid 1 r
  | some t => leadingCTWith_ownedFoot_in _ hmid t _ r le_rfl

theorem afCutProvider_foot (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT)
    (hF : (afProvider L ctx).Foot ctx emptyPools.wires) :
    (afCutProvider L ctx a).Foot ctx emptyPools.wires :=
  { hF with
    qft1 := afCutSlot_foot L hmid a.t1 _
    qft2 := afCutSlot_foot L hmid a.t2 _
    qft5 := afCutSlot_foot L hmid a.t5 _
    cmpWide := afMemberSlot_foot L hmid a.wide _
    cmpCarry := afMemberSlot_foot L hmid a.carry _
    cmpAccum := afMemberSlot_foot L hmid a.accum _
    cmpLow := afMemberSlot_foot L hmid a.low _ }

theorem afCutProvider_flagFoot (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) :
    (afCutProvider L ctx a).FlagFoot ctx emptyPools.wires :=
  ⟨afMemberSlot_foot L hmid a.wide _⟩

end Foot

section Peak
variable (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
  (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
  {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg))
include hN hP hPW hCW iso

/-- **The cut core peaks at its base**, `data + work + 4`, whatever the cuts and the Step 3. -/
theorem afCutCore_peak (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    (afCutCoreFor L a flag (configContext cfg) (coreStep3Layout cfg profile)).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 := by
  have hW := afCutProvider_walks L hN hP hPW hCW cfg profile iso a
  cases flag with
  | false =>
    change ((afCutProvider L (configContext cfg) a).core cfg profile).peakQubitsFor _ _ = _
    rw [SiteProvider.core_peak_card cfg profile hW iso, afTerms_total]
  | true =>
    change ((afCutProvider L (configContext cfg) a).coreFlag cfg profile).peakQubitsFor _ _ = _
    rw [SiteProvider.coreFlag_peak cfg profile hW (afCutProvider_flagWalk L hN hP hPW hCW _ a),
      hybridBase_card iso, afTerms_total]

/-- **The frame for the cut core**: from every `HybridSpace` live set it returns and peaks `+0`. -/
theorem afCutCore_walk_frame (hmid : MiddleOwnedFootIn emptyPools.wires (afMiddle L))
    (hF : (afProvider L (configContext cfg)).Foot (configContext cfg) emptyPools.wires)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls
      (afCutCoreFor L a flag (configContext cfg) (coreStep3Layout cfg profile)) 0 := by
  have hW := afCutProvider_walks L hN hP hPW hCW cfg profile iso a
  have hFc := afCutProvider_foot L hmid _ a hF
  have hpl := AFP14.sf_afCorePools cfg
  cases flag with
  | false =>
    have h := SiteProvider.core_walk_frame cfg profile hW hFc hpl hL
    rw [afTerms_total] at h
    exact h
  | true =>
    have h := (SiteProvider.coreFlag_walk cfg profile hW (afCutProvider_flagWalk L hN hP hPW hCW _ a)).of_superset_of_reach
      hL.base_sub (SiteProvider.coreFlag_reach cfg profile hFc (afCutProvider_flagFoot L hmid _ a) hpl)
      fun q hq ho => hL.owned_live q hq (List.mem_toFinset.mp ho)
    rw [afTerms_total] at h
    exact h

end Peak

theorem afCutPeak2048 (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : AFCutPeak2048Stmt L a flag := by
  intro η cfg profile hd hw iso
  rw [afCutCore_peak L hN hP hPW hCW cfg profile iso a flag, hd, hw]

end Hybrid.AFCut

/-! ## The whole circuits, generic in the lowerer -/

namespace Hybrid.AFCutG
open Hybrid.AFCut Hybrid.AFFlagG
variable (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)

theorem cutCoreAt_eq (a : _root_.Shor.HybridApproxCT) (flag : Bool) (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ControlOutside inst.N m (RR Lw inst m) ctrl) :
    afCutCoreAtL Lw a flag inst m c ctrl =
      afCutCoreFor Lw a flag (configContext (cfgAt Lw inst m c hc ctrl hctrl))
        (coreStep3Layout (cfgAt Lw inst m c hc ctrl hctrl) factoringProfile) := by
  have hs := coreStep3Layout (cfgAt Lw inst m c hc ctrl hctrl) factoringProfile
  unfold afCutCoreAtL
  rw [dif_pos ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩]
  rfl

set_option maxRecDepth 8192 in
/-- One round: the cut core against the round's ideal multiplier on the scratch-free code, `stepErr + A`. -/
theorem cutCoreAt_error (hN : Lw.need = AF.zeroNeed) (hP : Lw.policy.Admissible) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) (hodd : inst.N % 2 = 1) (c ctrl : ℕ)
    (hc : Nat.Coprime c inst.N) (hctrl : ControlOutside inst.N m (RR Lw inst m) ctrl) {φ : Model.State}
    (hφ : φ ∈ (sfRef Lw inst m).inputCode) :
    ‖evalLowCLM (afCutCoreAtL Lw a flag inst m c ctrl) φ -
      evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef Lw inst m).data.active ctrl) φ‖ ≤
      (stepErr 1600 (Reference.referencePrecision m) + (cutAllowanceRef Lw a flag inst m : ℝ)) * ‖φ‖ := by
  let cfg := cfgAt Lw inst m c hc ctrl hctrl
  have hcap : (ScratchFreeConfig.ofModMul cfg).LeafCapacity :=
    ScratchFreeConfig.leafCapacity_of _ (p₀Capacity (referenceReserves_ready _ inst m))
  have hin : φ ∈ (ScratchFreeConfig.ofModMul cfg).inputCode := hφ
  have iso : FullControlIsolated (configContext cfg) := HybridLayout.fullControlIsolated
  have hex : evalLowCLM (afExactCoreFor Lw flag (configContext cfg) (coreStep3Layout cfg factoringProfile)) φ =
      (ScratchFreeConfig.ofModMul cfg).approxSpec φ := by
    rw [evalLowCLM_apply]
    cases flag with
    | false => exact Hybrid.sf_af_core_eval_sf Lw hN hP cfg factoringProfile hcap hin
    | true => exact AFFlag.coreFlag_eval_sf Lw hN hP cfg factoringProfile hcap hin
  have h2 : ‖(ScratchFreeConfig.ofModMul cfg).approxSpec φ -
      evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef Lw inst m).data.active ctrl) φ‖ ≤
      stepErr 1600 (Reference.referencePrecision m) * ‖φ‖ := by
    rw [evalHighCLM_apply]
    exact (ScratchFreeConfig.ofModMul cfg).approxSpec_error_of arithConst_1600 hcap hin
  have h1 := afCutCore_error Lw hN hP cfg factoringProfile iso a flag φ (mem_retainedCode_emptyPools φ)
  have hA : (cutAllowance (configContext cfg) a flag : ℝ) = (cutAllowanceRef Lw a flag inst m : ℝ) := by
    rw [cutAllowance_eq _ a flag (configContext_work_pos cfg factoringProfile) hodd]
    rfl
  rw [hA, hex] at h1
  rw [cutCoreAt_eq Lw inst m a flag c ctrl hc hctrl]
  calc _ = ‖(evalLowCLM (afCutCoreFor Lw a flag (configContext cfg) (coreStep3Layout cfg factoringProfile)) φ -
          (ScratchFreeConfig.ofModMul cfg).approxSpec φ) + ((ScratchFreeConfig.ofModMul cfg).approxSpec φ -
          evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef Lw inst m).data.active ctrl) φ)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (cutAllowanceRef Lw a flag inst m : ℝ) * ‖φ‖ + stepErr 1600 (Reference.referencePrecision m) * ‖φ‖ :=
        add_le_add h1 h2
    _ = _ := by ring

theorem measured (hN : Lw.need = AF.zeroNeed) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridMeasuredStmtL Lw a flag := by
  intro hP m T hT inst hodd
  let sf := sfRef Lw inst m
  have h := sf.measuredCircuit_success T hT inst rfl
    (fun j => afCutCoreAtL Lw a flag inst m (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N)
      (PhaseProductLowerer.Reference.referenceControl Lw inst m))
    (fun _ => stepErr 1600 (Reference.referencePrecision m) + (cutAllowanceRef Lw a flag inst m : ℝ)) ?_
    (measuredStart_zero Lw inst m)
  · have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)),
        (stepErr 1600 (Reference.referencePrecision m) + (cutAllowanceRef Lw a flag inst m : ℝ)) =
        (Nat.log2 (2 * inst.N ^ 2) : ℝ) * (Real.sqrt (2 * (1600 * Reference.referencePrecision m)) +
          (cutAllowanceRef Lw a flag inst m : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
    rw [hsum] at h
    exact h
  · intro j hj φ hφ
    have := cutCoreAt_error Lw inst m hN hP a flag hodd
      (inst.a ^ (2 ^ (Nat.log2 (2 * inst.N ^ 2) - 1 - j)) % inst.N)
      (firstControl inst.N (RR Lw inst m) (AFP13.hN1' inst))
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (firstControl_outside (ℓ := m) (R := RR Lw inst m) (AFP13.hN1' inst)) (sf.validSpan_le_inputCode hφ)
    rw [evalHighCLM_apply] at this
    exact this

theorem coherent (hN : Lw.need = AF.zeroNeed) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentStmtL Lw a flag := by
  intro hP m T hT inst hodd hq
  let sf := sfRef Lw inst m
  have hx : sf.CoherentLayout (HybridLayout.x inst.N (RR Lw inst m)) :=
    ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩
  have ha : Nat.Coprime inst.a sf.N := inst.coprime
  have hm' : regSize (HybridLayout.x inst.N (RR Lw inst m)).active = Nat.log2 (2 * inst.N ^ 2) :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_x_width _ inst m
  have h := sf.coherentCircuit_success T hT inst rfl hx Lw hP hq
    (fun e q => afCutCoreAtL Lw a flag inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun _ => stepErr 1600 (Reference.referencePrecision m) + (cutAllowanceRef Lw a flag inst m : ℝ)) ha ?_
    hm' (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ inst m)
    (coherentStart_zero Lw inst m)
  · have hlen : (HybridLayout.x inst.N (RR Lw inst m)).active.qubits.length = Nat.log2 (2 * inst.N ^ 2) := hm'
    have hsum : ∑ i ∈ Finset.range (HybridLayout.x inst.N (RR Lw inst m)).active.qubits.length,
        (stepErr 1600 (Reference.referencePrecision m) + (cutAllowanceRef Lw a flag inst m : ℝ)) =
        (Nat.log2 (2 * inst.N ^ 2) : ℝ) * (Real.sqrt (2 * (1600 * Reference.referencePrecision m)) +
          (cutAllowanceRef Lw a flag inst m : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hlen]
      rfl
    rw [hsum] at h
    exact h
  · intro i φ hφ
    exact cutCoreAt_error Lw inst m hN hP a flag hodd _ _
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active (List.get_mem _ _)))
      (sf.coherentCode_le_inputCode hφ)

theorem peak (F : PhaseProductLowerer.Facts Lw) (hneed : F.peak.need = fun _ _ => 0)
    (hNd : Lw.need = AF.zeroNeed)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentPeak2048StmtL Lw a flag := by
  intro hP inst hN hodd hq
  have hx := hx' Lw inst Reference.m2048
  have hcard := card Lw inst hN
  have hw := qft2 Lw inst F hneed hN
  have hstep : ∀ i : Fin (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active.qubits.length,
      WalkFact (QubitCount.scratchFor Lw.policy.negation)
        ((sfRef Lw inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR Lw inst Reference.m2048)))
        (afCutCoreAtL Lw a flag inst Reference.m2048 (inst.a ^ (2 ^ i.1) % inst.N)
          ((HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active.qubits.get i)) 0 := by
    intro i
    have hq' := List.get_mem (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active.qubits i
    have hc : Nat.Coprime (inst.a ^ (2 ^ i.1) % inst.N) inst.N :=
      Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _
    have hctrl : ControlOutside inst.N Reference.m2048 (RR Lw inst Reference.m2048)
        ((HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active.qubits.get i) :=
      controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active hq')
    rw [cutCoreAt_eq Lw inst Reference.m2048 a flag _ _ hc hctrl]
    exact afCutCore_walk_frame Lw hNd hP hPW hCW _ factoringProfile HybridLayout.fullControlIsolated hmid
      (hFoot _) a flag (space Lw inst Reference.m2048 inst.a inst.coprime i.1 _ hq' hc hctrl)
  have h := Hybrid.coherentCircuit_walk (L := Lw) hP F
    (x := HybridLayout.x inst.N (RR Lw inst Reference.m2048))
    (y := (HybridLayout.data inst.N (RR Lw inst Reference.m2048)).active)
    (fun e q => afCutCoreAtL Lw a flag inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q) (hq : _)
    (Ls := (sfRef Lw inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR Lw inst Reference.m2048)))
    (T := 0)
    ScratchFreeConfig.active_sub_coherentLive (fun _ h => ScratchFreeConfig.data_mem_coherentLive h)
    (ScratchFreeConfig.coherentLive_reserve hx) hstep true
  obtain ⟨h1, h2, -⟩ := h
  have hX : 0 < (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width := by
    have hb := QubitCount.log2_two_mul_sq_bounds hN
    have hw0 : (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width = xWidth inst.N := x_width _ _
    rw [hw0]; unfold xWidth; omega
  simp only [hX, ↓reduceIte, hw] at h1 h2
  have e : afCutCoherentHybridL Lw a flag inst Reference.m2048 hq =
      coherentCircuit (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active
        (HybridLayout.data inst.N (RR Lw inst Reference.m2048)).active
        (fun e q => afCutCoreAtL Lw a flag inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q)
        (Lw.lowerGate (IQFT (HybridLayout.x inst.N (RR Lw inst Reference.m2048))) (hq : _)) := rfl
  have hl := live_eq Lw inst
  refine ⟨hcard, ?_, ?_⟩
  · rw [e, hl]; exact h1
  · rw [e, hl]
    rw [hl] at hcard
    unfold LowGate.peakQubitsFor
    rw [h2]
    omega

theorem measured_round_walk (hNd : Lw.need = AF.zeroNeed) (hP : Lw.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (QubitCount.scratchFor Lw.policy.negation) (measuredBaseAtL Lw inst m)
      (afCutCoreAtL Lw a flag inst m c (PhaseProductLowerer.Reference.referenceControl Lw inst m)) 0 := by
  have hctrl := firstControl_outside (ℓ := m) (R := RR Lw inst m) (AFP13.hN1' inst)
  have e : PhaseProductLowerer.Reference.referenceControl Lw inst m =
      firstControl inst.N (RR Lw inst m) (AFP13.hN1' inst) := rfl
  rw [e, cutCoreAt_eq Lw inst m a flag c _ hc hctrl]
  exact afCutCore_walk_frame Lw hNd hP hPW hCW _ factoringProfile HybridLayout.fullControlIsolated hmid (hFoot _) a flag
    (hybridSpace_base _)

theorem measuredPeak (hNd : Lw.need = AF.zeroNeed)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : AFCutHybridMeasuredPeak2048StmtL Lw a flag := by
  intro hP inst hN
  have h : Shor.Readout.MFact Lw.policy (afCutMeasuredHybridL Lw a flag inst Reference.m2048)
      (measuredBaseAtL Lw inst Reference.m2048) (measuredBaseAtL Lw inst Reference.m2048)
      ((measuredBaseAtL Lw inst Reference.m2048).card + if Reference.referenceXWidth inst = 0 then 0 else 0) :=
    measuredCircuit_fact _ _ (fun _ hq => mem_hybridBase.mpr (Or.inr (Or.inr (Or.inl hq)))) ctrl_mem_hybridBase _
      fun j _ => Hybrid.MFact.of_walk (measured_round_walk Lw inst Reference.m2048 hNd hP hPW hCW hmid hFoot a flag _
        (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _))
  have hc := AFFlagG.measured_base_card Lw inst hN
  simp only [ite_self, Nat.add_zero] at h
  exact ⟨hc, h.1, h.2.trans hc⟩

end Hybrid.AFCutG

/-! ## Named certificates (policy and tree lowerers) -/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid

theorem afCutPeak2048_shaved (P : ShorLoweringPolicy) (hP : P.Admissible) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutPeak2048Stmt (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AFCut.afCutPeak2048 _ rfl hP (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk a flag

theorem afCutHybrid_measured (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridMeasuredStmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AFCutG.measured _ rfl a flag

theorem afCutHybrid_coherent (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentStmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AFCutG.coherent _ rfl a flag

theorem afCutHybrid_coherent_peak2048 (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentPeak2048StmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AFCutG.peak _ (PhaseProductLowerer.ofPolicyShavedFacts P) rfl rfl
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk
    (AFP14.sf_afMiddle_footIn P) (fun cfg => AFP14.sf_afFoot P cfg) a flag

theorem afTreeCutPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : AFCutPeak2048Stmt (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AFCut.afCutPeak2048 _ rfl hP (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk a flag

theorem afTreeCutHybrid_measured (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : AFCutHybridMeasuredStmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AFCutG.measured _ rfl a flag

theorem afTreeCutHybrid_coherent (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : AFCutHybridCoherentStmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AFCutG.coherent _ rfl a flag

theorem afTreeCutHybrid_coherent_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : AFCutHybridCoherentPeak2048StmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AFCutG.peak _ (PhaseProductLowerer.ofTreeShavedFacts P t) rfl rfl
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk
    (AFP14T.sf_afMiddle_footIn P t) (fun cfg => AFP14T.sf_afFoot P t cfg) a flag

theorem afCutHybrid_coherent_printed (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentPrintedStmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  fun hP m T hT inst hodd => afCutHybrid_coherent P a flag hP m T hT inst hodd _

theorem afCutHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentPeak2048PrintedStmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  fun hP inst hN hodd => afCutHybrid_coherent_peak2048 P a flag hP inst hN hodd _

theorem afCutHybrid_measured_peak2048 (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridMeasuredPeak2048StmtL (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AFCutG.measuredPeak _ rfl (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk (AFP14.sf_afMiddle_footIn P) (fun cfg => AFP14.sf_afFoot P cfg)
    a flag

theorem afTreeCutHybrid_coherent_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : AFCutHybridCoherentPrintedStmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  fun hP m T hT inst hodd => afTreeCutHybrid_coherent P t a flag hP m T hT inst hodd _

theorem afTreeCutHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    AFCutHybridCoherentPeak2048PrintedStmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  fun hP inst hN hodd => afTreeCutHybrid_coherent_peak2048 P t a flag hP inst hN hodd _

theorem afTreeCutHybrid_measured_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : AFCutHybridMeasuredPeak2048StmtL (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AFCutG.measuredPeak _ rfl (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk (AFP14T.sf_afMiddle_footIn P t)
    (fun cfg => AFP14T.sf_afFoot P t cfg) a flag

end ShaveCert
end HRSHybrid
end IR
end Shor
