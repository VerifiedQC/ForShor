import ForShor.Extensions.HRSHybrid.ShaveFlag
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import MeasuredHybrid

/-!
# The AF flag-carry hybrid: proofs (ports of P-AF9 / P-AF13 / P-AF14, by hand)

`coreForFlag` (`hybrid/integration/ProviderStep3Flag.lean`) is generic in the `SiteProvider`. Its theorems need, beside
what the core needs (`Exact`, `Walks`, `Foot`), one obligation per kind on the `cmpWide` slot at `flagWordOf ctx`:
`FlagSlot` (law), `FlagWalk` (walk) and `FlagFoot` (footprint). For the AF provider every `cmpWide` call is
`scaledCT (afMiddle L) 1`, so the three are P-AF9's own facts at a different register of the same width-class:

* `afProvider_flagSlot`: `scaledCT_law` with P-AF9's `afMiddle_exact` and `flagWordOf`'s write stability;
* `afProvider_flagWalk`: P-AF9's `scaledCT_afMiddle_walk` at `flagWordOf ⊆ hybridBase`, term `0`;
* `afProvider_flagFoot`: `scaledCT_ownedFoot_in` with the middle's footprint (P-AF14's `sf_afMiddle_footIn`).

Then (generic in the lowerer `Lw`, need `0`, admissible):

* `afCoreFlag_eval`: the flag core is `cfg.approxGate` on the core input code (`coreFlag_eval`);
* `afFlagPeak_of_walks` / `afFlagPeak2048`: the flag core peaks at the core's base, `data + work + 4` (4,399);
* `AFFlagG.measured` / `AFFlagG.coherent`: P-AF13's two certificates with the flag cores (the proof of
  `Proofs/ShaveCertificate.lean` with `core` → `coreFlag`; P-AF13's ghost-scratch frame argument is generic in the
  gate);
* `AFFlagG.peak`: P-AF14's 8,495 with the flag cores (`coreFlag_walk` lifted to the coherent live set by the frame
  `of_superset_of_reach`, exactly as `core_walk_frame` lifts `core_walk`).

The last section instantiates all of them at `ofPolicyShaved P` and `ofTreeShaved P t`.
-/

open Shor Hybrid HybridLayout ArithmeticAQFT
open Shor.IR.HRSHybrid.ShaveCert
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace Hybrid.AFFlag

open Shor.QubitCount Hybrid.AFProvider

/-! ## The three flag obligations of the AF provider -/

section Slot
variable (L : PhaseProductLowerer)

theorem afProvider_flagSlot (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
    (ctx : ArithmeticContext) (pl : PolicyPools) (hpl : CorePools ctx pl) :
    (afProvider L ctx).FlagSlot ctx pl :=
  ⟨scaledCT_law Model.qs (AFP9.afMiddle_exact L hN hP pl.code) (by decide) hpl.flagWordOf_writeStable⟩

theorem afProvider_flagWalk (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (ctx : ArithmeticContext) :
    (afProvider L ctx).FlagWalk ctx L.policy.negation afTerms :=
  ⟨AFP9.scaledCT_afMiddle_walk L hN hP hPW hCW (hybridBase ctx) 1 (regSize (flagWordOf ctx)) (flagWordOf ctx)
    le_rfl flagWordOf_sub_hybridBase⟩

theorem afProvider_flagFoot (hmid : MiddleOwnedFootIn emptyPools.wires (afMiddle L)) (ctx : ArithmeticContext) :
    (afProvider L ctx).FlagFoot ctx emptyPools.wires :=
  ⟨scaledCT_ownedFoot_in _ hmid 1 _⟩

end Slot

/-! ## The flag core at a configuration: eval and peak -/

section Config
variable (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
  {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))

include hN hP in
/-- **The AF flag core is the configuration's `approxGate`** on the core input code. -/
theorem afCoreFlag_eval (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) ((afProvider L (configContext cfg)).coreFlag cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  have hpl : CorePools (configContext cfg) emptyPools := AFP14.sf_afCorePools cfg
  exact SiteProvider.coreFlag_eval cfg profile emptyPools hpl
    (AFP9.afProvider_exact L hN hP cfg profile iso emptyPools hpl)
    (afProvider_flagSlot L hN hP _ _ hpl) iso hcap hψ

include hN hP in
/-- **The AF flag core peaks at its base** (`coreFlag_peak_eq_core_peak`, then P-AF9's count). -/
theorem afFlagPeak_of_walks (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk) (iso : FullControlIsolated (configContext cfg)) :
    ((afProvider L (configContext cfg)).coreFlag cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 := by
  have hW := AFProvider.afProvider_walks L hN hPW hCW hP cfg profile iso
  rw [SiteProvider.coreFlag_peak_eq_core_peak cfg profile hW (afProvider_flagWalk L hN hP hPW hCW _)]
  exact afPeak_of_walks cfg profile hW iso

include hN hP in
/-- **The frame for the AF flag core**: from every `HybridSpace` live set it returns and peaks `+0`. -/
theorem afCoreFlag_walk_frame (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk) (iso : FullControlIsolated (configContext cfg))
    (hF : (afProvider L (configContext cfg)).Foot (configContext cfg) emptyPools.wires)
    (hmid : MiddleOwnedFootIn emptyPools.wires (afMiddle L))
    {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls ((afProvider L (configContext cfg)).coreFlag cfg profile) 0 := by
  have hW := AFProvider.afProvider_walks L hN hPW hCW hP cfg profile iso
  have h := (SiteProvider.coreFlag_walk cfg profile hW (afProvider_flagWalk L hN hP hPW hCW _)).of_superset_of_reach
    hL.base_sub (SiteProvider.coreFlag_reach cfg profile hF (afProvider_flagFoot L hmid _) (AFP14.sf_afCorePools cfg))
    fun q hq ho => hL.owned_live q hq (List.mem_toFinset.mp ho)
  rwa [afTerms_total] at h

end Config

theorem afFlagPeak2048 (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk) :
    AFFlagPeak2048Stmt L := by
  intro η cfg profile hd hw iso
  rw [afFlagPeak_of_walks L hN hP cfg profile hPW hCW iso, hd, hw]

/-! ## P-AF13's ghost-scratch step, for the flag core -/

set_option maxRecDepth 8192 in
theorem sfCoreFlag_eval (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (sf : ScratchFreeConfig η) (profile : sf.Profile)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs)
      ((AFProvider.afProvider L (sf.ghostCtx (sf.ghostAbove ∅))).coreFlag
        (sf.withGhost (sf.ghostAbove ∅)) profile) ψ = sf.approxSpec ψ := by
  let S := AFProvider.afProvider L (sf.ghostCtx (sf.ghostAbove ∅))
  let C := S.coreFlag (sf.withGhost (sf.ghostAbove ∅)) profile
  let A := Frame.lfoot C ∪ sf.specFoot
  let g := sf.ghostAbove A
  have hfr : ∀ q ∈ g.scratch.ownedQubits, q ∉ A ∧ q ∉ sf.named := fun _ h => sf.ghostAbove_fresh h
  refine Frame.eq_of_clean g.scratch.ownedQubits sf.BasisInput
    (Model.evalLG C).toLinearMap sf.approxSpec
    (fun q hq b hb => sf.basisInput_flipBit (hfr q hq).2 hb)
    (fun q hq ψ => Frame.evalLG_comm _ (fun h => (hfr q hq).1 (Finset.mem_union_left _ h)) ψ)
    (fun q hq ψ => sf.approxSpec_comm (fun h => (hfr q hq).1 (Finset.mem_union_right _ h))
      (hfr q hq).2 ψ)
    (fun b hb hcl => ?_) ψ hψ
  have hk := coreInput_ket ((sf.coreBasisInput_iff g b).mpr ⟨hb, hcl⟩)
  have hiso := sf.ghostAbove_iso A
  have hcapg := sf.ghostAbove_P₀Capacity hcap A
  rw [sf.approxSpec_eq_approxGate g hcapg hiso hk]
  exact afCoreFlag_eval L hN hP (sf.withGhost g) profile hiso hcapg hk

theorem coreFlag_eval_sf (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg))
    (hcap : (ScratchFreeConfig.ofModMul cfg).LeafCapacity) {ψ : Model.State}
    (hψ : ψ ∈ (ScratchFreeConfig.ofModMul cfg).inputCode) :
    LowerGateClass.evalL (qs := Model.qs)
      ((AFProvider.afProvider L (configContext cfg)).coreFlag cfg profile) ψ =
      (ScratchFreeConfig.ofModMul cfg).approxSpec ψ := by
  have h := sfCoreFlag_eval L hN hP (ScratchFreeConfig.ofModMul cfg) profile hcap hψ
  have e : (AFProvider.afProvider L (configContext cfg)).coreFlag cfg profile =
      (AFProvider.afProvider L ((ScratchFreeConfig.ofModMul cfg).ghostCtx
        ((ScratchFreeConfig.ofModMul cfg).ghostAbove ∅))).coreFlag
        ((ScratchFreeConfig.ofModMul cfg).withGhost ((ScratchFreeConfig.ofModMul cfg).ghostAbove ∅)) profile := rfl
  rw [e]; exact h

end Hybrid.AFFlag

/-! ## P-AF13 and P-AF14 for the flag circuits, generic in the lowerer -/

namespace Hybrid.AFFlagG
open Hybrid.AFFlag
variable (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)

abbrev RR := referenceReserves Lw inst m

noncomputable abbrev cfgAt (c : ℕ) (hc : Nat.Coprime c inst.N) (ctrl : ℕ)
    (hctrl : ControlOutside inst.N m (RR Lw inst m) ctrl) : ModMulConfig (Reference.referencePrecision m) :=
  config inst.N m (RR Lw inst m) (AFP13.hN1' inst) (referenceReserves_ready _ inst m).fits c hc ctrl hctrl

noncomputable abbrev sfRef : ScratchFreeConfig (Reference.referencePrecision m) :=
  ScratchFreeConfig.ofModMul (cfgAt Lw inst m 1 (Nat.coprime_one_left _) _
    (firstControl_outside (ℓ := m) (R := RR Lw inst m) (AFP13.hN1' inst)))

theorem flagCoreAt_eq_coreFlag (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ControlOutside inst.N m (RR Lw inst m) ctrl) :
    afFlagCoreAtL Lw inst m c ctrl =
      (AFProvider.afProvider Lw (configContext (cfgAt Lw inst m c hc ctrl hctrl))).coreFlag
        (cfgAt Lw inst m c hc ctrl hctrl) factoringProfile := by
  have hs := coreStep3Layout (cfgAt Lw inst m c hc ctrl hctrl) factoringProfile
  unfold afFlagCoreAtL
  rw [dif_pos ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩]
  rfl

set_option maxRecDepth 8192 in
theorem flagCoreAt_error (hN : Lw.need = AF.zeroNeed) (hP : Lw.policy.Admissible) (c ctrl : ℕ)
    (hc : Nat.Coprime c inst.N) (hctrl : ControlOutside inst.N m (RR Lw inst m) ctrl) {φ : Model.State}
    (hφ : φ ∈ (sfRef Lw inst m).inputCode) :
    ‖evalLowCLM (afFlagCoreAtL Lw inst m c ctrl) φ -
      evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef Lw inst m).data.active ctrl) φ‖ ≤
      stepErr 1600 (Reference.referencePrecision m) * ‖φ‖ := by
  have hcap : (ScratchFreeConfig.ofModMul (cfgAt Lw inst m c hc ctrl hctrl)).LeafCapacity :=
    ScratchFreeConfig.leafCapacity_of _ (p₀Capacity (referenceReserves_ready _ inst m))
  have hin : φ ∈ (ScratchFreeConfig.ofModMul (cfgAt Lw inst m c hc ctrl hctrl)).inputCode := hφ
  have he : evalLowCLM (afFlagCoreAtL Lw inst m c ctrl) φ =
      (ScratchFreeConfig.ofModMul (cfgAt Lw inst m c hc ctrl hctrl)).approxSpec φ := by
    rw [flagCoreAt_eq_coreFlag Lw inst m c ctrl hc hctrl, evalLowCLM_apply]
    exact coreFlag_eval_sf Lw hN hP (cfgAt Lw inst m c hc ctrl hctrl) factoringProfile hcap hin
  rw [he, evalHighCLM_apply]
  exact (ScratchFreeConfig.ofModMul (cfgAt Lw inst m c hc ctrl hctrl)).approxSpec_error_of arithConst_1600 hcap hin

theorem coherentStart_zero : (sfRef Lw inst m).CoherentStart (HybridLayout.x inst.N (RR Lw inst m))
    (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨AFP13.toNat_zero' _, AFP13.toNat_zero' _, fun q _ => RegEncoding.bit_zero q, fun q _ => RegEncoding.bit_zero q⟩

theorem coherent (hN : Lw.need = AF.zeroNeed) : AFFlagHybridCoherentCorrectStmtL Lw := by
  intro hP m T hT inst hodd hq
  let sf := sfRef Lw inst m
  have hx : sf.CoherentLayout (HybridLayout.x inst.N (RR Lw inst m)) :=
    ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩
  have ha : Nat.Coprime inst.a sf.N := inst.coprime
  have hm' : regSize (HybridLayout.x inst.N (RR Lw inst m)).active = Nat.log2 (2 * inst.N ^ 2) :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_x_width _ inst m
  have h := sf.coherentCircuit_success T hT inst rfl hx Lw hP hq
    (fun e q => afFlagCoreAtL Lw inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ha ?_
    hm'
    (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ inst m)
    (coherentStart_zero Lw inst m)
  · have hsum : ∑ i ∈ Finset.range (HybridLayout.x inst.N (RR Lw inst m)).active.qubits.length,
        stepErr 1600 (Reference.referencePrecision m) =
        (regSize (HybridLayout.x inst.N (RR Lw inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m)) := by
      unfold stepErr
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
    rw [hsum] at h
    have hnn : 0 ≤ probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR Lw inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR Lw inst m)).active)
            (C := afFlagCoherentHybridL Lw inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
      unfold probability_of_success
      apply Finset.sum_nonneg
      intro o _
      by_cases h : OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (HybridLayout.x inst.N (RR Lw inst m)).active) = ord inst.a inst.N inst.coprime
      · simp [r_found, h, MeasureClass.probMeas]
      · simp [r_found, h]
    show Reference.referenceSuccessProbabilityAt m inst.N ≤ _
    rw [Reference.referenceSuccessProbabilityAt]
    refine max_le hnn ((min_le_right _ _).trans ?_)
    unfold Reference.referenceRawSuccessProbabilityAt Reference.referenceApproximationErrorAt Reference.referenceK
    have e : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) =
        regSize (HybridLayout.x inst.N (RR Lw inst m)).active := by
      rw [hm']; simp [regSize, Reg.interval, Reg.width]
    have h' : probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR Lw inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR Lw inst m)).active)
            (C := afFlagCoherentHybridL Lw inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) ≥ _ := h
    calc _ = κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * ((regSize (HybridLayout.x inst.N (RR Lw inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m))) := by rw [e]; ring
      _ ≤ _ := h'
  · intro i φ hφ
    exact flagCoreAt_error Lw inst m hN hP _ _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active (List.get_mem _ _)))
      (sf.coherentCode_le_inputCode hφ)

theorem measuredStart_zero : (sfRef Lw inst m).CleanStart (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨AFP13.toNat_zero' _, fun q _ => RegEncoding.bit_zero q, RegEncoding.bit_zero _⟩

theorem measured (hN : Lw.need = AF.zeroNeed) : AFFlagHybridMeasuredCorrectStmtL Lw := by
  intro hP m T hT inst hodd
  let sf := sfRef Lw inst m
  have h := sf.measuredCircuit_success T hT inst rfl
    (fun j => afFlagCoreAtL Lw inst m (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N)
      (PhaseProductLowerer.Reference.referenceControl Lw inst m))
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ?_ (measuredStart_zero Lw inst m)
  · have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)),
        stepErr 1600 (Reference.referencePrecision m) =
        (Nat.log2 (2 * inst.N ^ 2) : ℝ) * Real.sqrt (2 * (1600 * Reference.referencePrecision m)) := by
      unfold stepErr
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum] at h
    show Reference.referenceSuccessProbabilityAt m inst.N ≤ _
    rw [Reference.referenceSuccessProbabilityAt]
    refine max_le (PhaseProductLowerer.Reference.probability_of_success_M_nonneg _ _ _ _ _ _)
      ((min_le_right _ _).trans ?_)
    unfold Reference.referenceRawSuccessProbabilityAt Reference.referenceApproximationErrorAt Reference.referenceK
    have e : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) = Nat.log2 (2 * inst.N ^ 2) := by
      simp [regSize, Reg.interval, Reg.width]
    calc _ = κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * ((Nat.log2 (2 * inst.N ^ 2) : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m))) := by rw [e]; ring
      _ ≤ _ := h
  · intro j hj φ hφ
    have := flagCoreAt_error Lw inst m hN hP
      (inst.a ^ (2 ^ (Nat.log2 (2 * inst.N ^ 2) - 1 - j)) % inst.N)
      (firstControl inst.N (RR Lw inst m) (AFP13.hN1' inst))
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (firstControl_outside (ℓ := m) (R := RR Lw inst m) (AFP13.hN1' inst)) (sf.validSpan_le_inputCode hφ)
    rw [evalHighCLM_apply] at this
    exact this

/-! P-AF14 for the flag circuit. -/

theorem live_eq : coherentLiveAtL Lw inst Reference.m2048 =
    (sfRef Lw inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR Lw inst Reference.m2048)) := by
  unfold coherentLiveAtL ScratchFreeConfig.coherentLive
  ext q
  simp [ScratchFreeConfig.baseNoCtrl]
  exact Iff.rfl

theorem hx' (m : ℕ) : (sfRef Lw inst m).CoherentLayout (HybridLayout.x inst.N (RR Lw inst m)) :=
  ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩

theorem card (hN : Is2048Bit inst.N) :
    (coherentLiveAtL Lw inst Reference.m2048).card = Reference.referenceXWidth inst + 4398 := by
  rw [live_eq, ScratchFreeConfig.coherentLive_card (hx' Lw inst _)]
  have h1 : (sfRef Lw inst Reference.m2048).data.width = 2048 := by
    exact (data_width _ _).trans (dataWidth_2048 hN)
  have h2 : (sfRef Lw inst Reference.m2048).work.width = 2347 := by
    exact (work_width _ _ _).trans (workWidth_m2048 hN)
  have h3 : (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width = Reference.referenceXWidth inst := by
    exact (x_width _ _).trans rfl
  rw [h1, h2, h3]

theorem space (m : ℕ) (a : ℕ) (ha : Nat.Coprime a inst.N) (e q : ℕ)
    (hq : q ∈ (HybridLayout.x inst.N (RR Lw inst m)).active.qubits)
    (hc : Nat.Coprime (a ^ (2 ^ e) % inst.N) inst.N)
    (hctrl : ControlOutside inst.N m (RR Lw inst m) q) :
    HybridSpace (ArithmeticAQFT.configContext (cfgAt Lw inst m (a ^ (2 ^ e) % inst.N) hc q hctrl))
      ((sfRef Lw inst m).coherentLive (HybridLayout.x inst.N (RR Lw inst m))) := by
  have hx := hx' Lw inst m
  refine ⟨ScratchFreeConfig.stepCfg_base_sub (a := a) (ha := ha) (e := e) hx hq, fun r hr ho => ?_⟩
  refine ScratchFreeConfig.stepCfg_owned_live (a := a) (ha := ha) (e := e) hx hq r hr ?_
  simp only [Hybrid.coreOwned, List.mem_cons, List.mem_append] at ho
  simp only [ScratchFreeConfig.owned, List.mem_toFinset, List.mem_cons, List.mem_append]
  exact ho

theorem qft2 (F : PhaseProductLowerer.Facts Lw) (hneed : F.peak.need = fun _ _ => 0) (hN : Is2048Bit inst.N) :
    QubitCount.Rec.qftPeakOf F.peak.need (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width = 2 := by
  rw [hneed]
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  have hw : (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width = xWidth inst.N := x_width _ _
  have h2 : 2 ≤ (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width := by
    rw [hw]; unfold xWidth; omega
  refine le_antisymm (PhaseProductLowerer.ReferenceAF.qftPeakOf_zeroWalk_le _) ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
  rw [hk, QubitCount.Rec.qftPeakOf]
  exact le_max_of_le_left (by omega)

theorem step_walk (hNd : Lw.need = AF.zeroNeed) (hP : Lw.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires)
    (m : ℕ) (a : ℕ) (ha : Nat.Coprime a inst.N) (e q : ℕ)
    (hq : q ∈ (HybridLayout.x inst.N (RR Lw inst m)).active.qubits) :
    WalkFact (QubitCount.scratchFor Lw.policy.negation)
      ((sfRef Lw inst m).coherentLive (HybridLayout.x inst.N (RR Lw inst m)))
      (afFlagCoreAtL Lw inst m (a ^ (2 ^ e) % inst.N) q) 0 := by
  have hc : Nat.Coprime (a ^ (2 ^ e) % inst.N) inst.N := Shor.Readout.coprime_pow_mod a inst.N ha _
  have hctrl : ControlOutside inst.N m (RR Lw inst m) q :=
    controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active hq)
  rw [flagCoreAt_eq_coreFlag Lw inst m _ q hc hctrl]
  have hiso : FullControlIsolated (configContext (cfgAt Lw inst m (a ^ (2 ^ e) % inst.N) hc q hctrl)) :=
    HybridLayout.fullControlIsolated
  exact afCoreFlag_walk_frame Lw hNd hP _ factoringProfile hPW hCW hiso (hFoot _) hmid
    (space Lw inst m a ha e q hq hc hctrl)

theorem peak (F : PhaseProductLowerer.Facts Lw) (hneed : F.peak.need = fun _ _ => 0)
    (hNd : Lw.need = AF.zeroNeed)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires) :
    AFFlagHybridCoherentPeak2048StmtL Lw := by
  intro hP inst hN hodd hq
  have hx := hx' Lw inst Reference.m2048
  have hcard := card Lw inst hN
  have hw := qft2 Lw inst F hneed hN
  have h := Hybrid.coherentCircuit_walk (L := Lw) hP F
    (x := HybridLayout.x inst.N (RR Lw inst Reference.m2048))
    (y := (HybridLayout.data inst.N (RR Lw inst Reference.m2048)).active)
    (fun e q => afFlagCoreAtL Lw inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q) (hq : _)
    (Ls := (sfRef Lw inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR Lw inst Reference.m2048)))
    (T := 0)
    ScratchFreeConfig.active_sub_coherentLive (fun _ h => ScratchFreeConfig.data_mem_coherentLive h)
    (ScratchFreeConfig.coherentLive_reserve hx)
    (fun i => step_walk Lw inst hNd hP hPW hCW hmid hFoot Reference.m2048 inst.a inst.coprime i.1 _
      (List.get_mem _ _)) true
  obtain ⟨h1, h2, -⟩ := h
  have hX : 0 < (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width := by
    have hb := QubitCount.log2_two_mul_sq_bounds hN
    have hw0 : (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).width = xWidth inst.N := x_width _ _
    rw [hw0]; unfold xWidth; omega
  simp only [hX, ↓reduceIte, hw] at h1 h2
  have e : afFlagCoherentHybridL Lw inst Reference.m2048 hq =
      coherentCircuit (HybridLayout.x inst.N (RR Lw inst Reference.m2048)).active
        (HybridLayout.data inst.N (RR Lw inst Reference.m2048)).active
        (fun e q => afFlagCoreAtL Lw inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q)
        (Lw.lowerGate (IQFT (HybridLayout.x inst.N (RR Lw inst Reference.m2048))) (hq : _)) := rfl
  have hl := live_eq Lw inst
  refine ⟨hcard, ?_, ?_⟩
  · rw [e, hl]; exact h1
  · rw [e, hl]
    rw [hl] at hcard
    unfold LowGate.peakQubitsFor
    rw [h2]
    omega

/-! The printed measured circuit's peak (round 18's `AFP15` with the flag cores), generic in the lowerer. -/

theorem measured_round_walk (hNd : Lw.need = AF.zeroNeed) (hP : Lw.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires)
    (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (QubitCount.scratchFor Lw.policy.negation) (measuredBaseAtL Lw inst m)
      (afFlagCoreAtL Lw inst m c (PhaseProductLowerer.Reference.referenceControl Lw inst m)) 0 := by
  have hctrl := firstControl_outside (ℓ := m) (R := RR Lw inst m) (AFP13.hN1' inst)
  have e : PhaseProductLowerer.Reference.referenceControl Lw inst m =
      firstControl inst.N (RR Lw inst m) (AFP13.hN1' inst) := rfl
  rw [e, flagCoreAt_eq_coreFlag Lw inst m c _ hc hctrl]
  exact afCoreFlag_walk_frame Lw hNd hP _ factoringProfile hPW hCW HybridLayout.fullControlIsolated (hFoot _) hmid
    (hybridSpace_base _)

theorem measured_base_card (hN : Is2048Bit inst.N) : (measuredBaseAtL Lw inst Reference.m2048).card = 4399 := by
  have h := hybridBase_card (ctx := configContext (cfgAt Lw inst Reference.m2048 1 (Nat.coprime_one_left _) _
    (firstControl_outside (ℓ := Reference.m2048) (R := RR Lw inst Reference.m2048) (AFP13.hN1' inst))))
    HybridLayout.fullControlIsolated
  have h1 : (sfRef Lw inst Reference.m2048).data.width = 2048 := (data_width _ _).trans (dataWidth_2048 hN)
  have h2 : (sfRef Lw inst Reference.m2048).work.width = 2347 := (work_width _ _ _).trans (workWidth_m2048 hN)
  exact h.trans (congrArg (· + 4) (congrArg₂ (· + ·) h1 h2))

theorem measuredPeak (hNd : Lw.need = AF.zeroNeed)
    (hPW : PhaseProductLowerer.PlanWalk Lw AF.zeroWalk) (hCW : PhaseProductLowerer.CPlanWalk Lw AF.zeroWalk)
    (hmid : MiddleOwnedFootIn AFProvider.emptyPools.wires (AFProvider.afMiddle Lw))
    (hFoot : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (AFProvider.afProvider Lw (configContext cfg)).Foot (configContext cfg) AFProvider.emptyPools.wires) :
    AFFlagHybridMeasuredPeak2048StmtL Lw := by
  intro hP inst hN
  have h : Shor.Readout.MFact Lw.policy (afFlagMeasuredHybridL Lw inst Reference.m2048)
      (measuredBaseAtL Lw inst Reference.m2048) (measuredBaseAtL Lw inst Reference.m2048)
      ((measuredBaseAtL Lw inst Reference.m2048).card + if Reference.referenceXWidth inst = 0 then 0 else 0) :=
    measuredCircuit_fact _ _ (fun _ hq => mem_hybridBase.mpr (Or.inr (Or.inr (Or.inl hq)))) ctrl_mem_hybridBase _
      fun j _ => Hybrid.MFact.of_walk (measured_round_walk Lw inst Reference.m2048 hNd hP hPW hCW hmid hFoot _
        (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _))
  have hc := measured_base_card Lw inst hN
  simp only [ite_self, Nat.add_zero] at h
  exact ⟨hc, h.1, h.2.trans hc⟩

end Hybrid.AFFlagG

/-! ## The certificates at the policy and tree lowerers (the names the documents print) -/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid

/-- The measured flag core peaks at 4,399 at 2048 (policy lowerer). -/
theorem afFlagPeak2048_shaved (P : ShorLoweringPolicy) (hP : P.Admissible) :
    AFFlagPeak2048Stmt (PhaseProductLowerer.ofPolicyShaved P) :=
  AFFlag.afFlagPeak2048 _ rfl hP (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk

theorem afFlagHybrid_measured_correct (P : ShorLoweringPolicy) : AFFlagHybridMeasuredCorrectStmt P :=
  AFFlagG.measured _ rfl

theorem afFlagHybrid_coherent_correct (P : ShorLoweringPolicy) : AFFlagHybridCoherentCorrectStmt P :=
  AFFlagG.coherent _ rfl

theorem afFlagHybrid_coherent_peak2048 (P : ShorLoweringPolicy) : AFFlagHybridCoherentPeak2048Stmt P :=
  AFFlagG.peak _ (PhaseProductLowerer.ofPolicyShavedFacts P) rfl rfl
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk
    (AFP14.sf_afMiddle_footIn P) (fun cfg => AFP14.sf_afFoot P cfg)

/-- The measured flag core peaks at 4,399 at 2048 (tree lowerer). -/
theorem afTreeFlagPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible) :
    AFFlagPeak2048Stmt (PhaseProductLowerer.ofTreeShaved P t) :=
  AFFlag.afFlagPeak2048 _ rfl hP (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk

theorem afTreeFlagHybrid_measured_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridMeasuredCorrectStmt P t :=
  AFFlagG.measured _ rfl

theorem afTreeFlagHybrid_coherent_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridCoherentCorrectStmt P t :=
  AFFlagG.coherent _ rfl

theorem afTreeFlagHybrid_coherent_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridCoherentPeak2048Stmt P t :=
  AFFlagG.peak _ (PhaseProductLowerer.ofTreeShavedFacts P t) rfl rfl
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk
    (AFP14T.sf_afMiddle_footIn P t) (fun cfg => AFP14T.sf_afFoot P t cfg)

theorem afFlagHybrid_coherent_correct_printed (P : ShorLoweringPolicy) : AFFlagHybridCoherentCorrectPrintedStmt P :=
  fun hP m T hT inst hodd => afFlagHybrid_coherent_correct P hP m T hT inst hodd _

theorem afFlagHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) : AFFlagHybridCoherentPeak2048PrintedStmt P :=
  fun hP inst hN hodd => afFlagHybrid_coherent_peak2048 P hP inst hN hodd _

theorem afTreeFlagHybrid_coherent_correct_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridCoherentCorrectPrintedStmt P t :=
  fun hP m T hT inst hodd => afTreeFlagHybrid_coherent_correct P t hP m T hT inst hodd _

theorem afTreeFlagHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridCoherentPeak2048PrintedStmt P t :=
  fun hP inst hN hodd => afTreeFlagHybrid_coherent_peak2048 P t hP inst hN hodd _

/-- The printed measured flag hybrid peaks at 4,399 (policy lowerer). -/
theorem afFlagHybrid_measured_peak2048 (P : ShorLoweringPolicy) : AFFlagHybridMeasuredPeak2048Stmt P :=
  AFFlagG.measuredPeak _ rfl (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk (AFP14.sf_afMiddle_footIn P) (fun cfg => AFP14.sf_afFoot P cfg)

/-- The printed measured flag hybrid peaks at 4,399 (tree lowerer). -/
theorem afTreeFlagHybrid_measured_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeFlagHybridMeasuredPeak2048Stmt P t :=
  AFFlagG.measuredPeak _ rfl (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk (AFP14T.sf_afMiddle_footIn P t)
    (fun cfg => AFP14T.sf_afFoot P t cfg)

/-- Non-vacuity: the hypotheses are met by the 2048 reference policy, and the flag core differs from the core as a
circuit (`ShaveFlagTests`). -/
theorem afFlagHybrid_nonvacuous : PolicySubmission.Policies.AfPp2048.policy.policy.Admissible :=
  PolicySubmission.Policies.AfPp2048.admissible

end ShaveCert
end HRSHybrid
end IR
end Shor
