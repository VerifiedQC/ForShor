import ForShor.Extensions.HRSHybrid.ShaveCertificate
import ForShor.ShorVerification.Implementation.AF.Proofs.Hybrid
import ScratchFreeConfig
import MeasuredHybrid
import CoherentHybrid
import ForShor.Emit.Tests.Common

/-!
# The AF HRS-PP-hybrid full circuits are correct: proofs (package P-AF13)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF13/run1` (`lean/Final.lean`; check-final 4/4,
sf-judge and reference judges faithful). Run declarations verbatim, except the run's namespace `sf_AFCert` and its two
root-level non-vacuity lemmas, which are in `Hybrid.AFP13` (`Hybrid.sf_af_*` keep their names). The last section adds
the reference names of `build_scope/packages/P-AF13/_judge/Reference.lean` in `Shor.IR.HRSHybrid.ShaveCert`.

Results: `AFHybridMeasuredCorrectStmt P` and `AFHybridCoherentCorrectStmt P` for every policy `P` (the statements of
`ShaveCertificate.lean`, which the printed hybrid documents name as their `certificate`).
-/


open Shor Hybrid HybridLayout ArithmeticAQFT
open Shor.IR.HRSHybrid.ShaveCert
set_option linter.deprecated false

namespace Hybrid

set_option maxRecDepth 8192 in
theorem sf_af_sfCore_eval (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (sf : ScratchFreeConfig η) (profile : sf.Profile)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs)
      ((AFProvider.afProvider L (sf.ghostCtx (sf.ghostAbove ∅))).core
        (sf.withGhost (sf.ghostAbove ∅)) profile) ψ = sf.approxSpec ψ := by
  let S := AFProvider.afProvider L (sf.ghostCtx (sf.ghostAbove ∅))
  let C := S.core (sf.withGhost (sf.ghostAbove ∅)) profile
  let A := Frame.lfoot C ∪ sf.specFoot
  let g := sf.ghostAbove A
  have hCg : C = (AFProvider.afProvider L (sf.ghostCtx g)).core (sf.withGhost g) profile := rfl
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
  exact AFProvider.afCore_eval L hN hP (sf.withGhost g) profile hiso hcapg hk

theorem sf_af_core_eval_sf (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg))
    (hcap : (ScratchFreeConfig.ofModMul cfg).LeafCapacity) {ψ : Model.State}
    (hψ : ψ ∈ (ScratchFreeConfig.ofModMul cfg).inputCode) :
    LowerGateClass.evalL (qs := Model.qs)
      ((AFProvider.afProvider L (configContext cfg)).core cfg profile) ψ =
      (ScratchFreeConfig.ofModMul cfg).approxSpec ψ := by
  have h := sf_af_sfCore_eval L hN hP (ScratchFreeConfig.ofModMul cfg) profile hcap hψ
  have e : (AFProvider.afProvider L (configContext cfg)).core cfg profile =
      (AFProvider.afProvider L ((ScratchFreeConfig.ofModMul cfg).ghostCtx
        ((ScratchFreeConfig.ofModMul cfg).ghostAbove ∅))).core
        ((ScratchFreeConfig.ofModMul cfg).withGhost ((ScratchFreeConfig.ofModMul cfg).ghostAbove ∅)) profile := rfl
  rw [e]; exact h

end Hybrid

namespace Hybrid.AFP13
variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)

theorem hN1' : 1 < inst.N := by have := inst.range; omega

abbrev Lw := PhaseProductLowerer.ofPolicyShaved P
abbrev RR := referenceReserves (PhaseProductLowerer.ofPolicyShaved P) inst m

noncomputable abbrev cfgAt (c : ℕ) (hc : Nat.Coprime c inst.N) (ctrl : ℕ) (hctrl : ControlOutside inst.N m (RR P inst m) ctrl) :
    ModMulConfig (Reference.referencePrecision m) :=
  config inst.N m (RR P inst m) (hN1' inst) (referenceReserves_ready _ inst m).fits c hc ctrl hctrl

noncomputable abbrev sfRef : ScratchFreeConfig (Reference.referencePrecision m) :=
  ScratchFreeConfig.ofModMul (cfgAt P inst m 1 (Nat.coprime_one_left _) _ (firstControl_outside (ℓ := m) (R := RR P inst m) (hN1' inst)))

theorem afCoreAt_eq_core (c ctrl : ℕ) (hc : Nat.Coprime c inst.N) (hctrl : ControlOutside inst.N m (RR P inst m) ctrl) :
    afCoreAt P inst m c ctrl =
      (AFProvider.afProvider (Lw P) (configContext (cfgAt P inst m c hc ctrl hctrl))).core
        (cfgAt P inst m c hc ctrl hctrl) factoringProfile := by
  have hs := coreStep3Layout (cfgAt P inst m c hc ctrl hctrl) factoringProfile
  unfold afCoreAt
  rw [dif_pos ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩]
  rfl

set_option maxRecDepth 8192 in
theorem afCoreAt_error (hP : P.Admissible) (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ControlOutside inst.N m (RR P inst m) ctrl) {φ : Model.State}
    (hφ : φ ∈ (sfRef P inst m).inputCode) :
    ‖evalLowCLM (afCoreAt P inst m c ctrl) φ -
      evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef P inst m).data.active ctrl) φ‖ ≤
      stepErr 1600 (Reference.referencePrecision m) * ‖φ‖ := by
  have hcap : (ScratchFreeConfig.ofModMul (cfgAt P inst m c hc ctrl hctrl)).LeafCapacity :=
    ScratchFreeConfig.leafCapacity_of _ (p₀Capacity (referenceReserves_ready _ inst m))
  have hin : φ ∈ (ScratchFreeConfig.ofModMul (cfgAt P inst m c hc ctrl hctrl)).inputCode := hφ
  have he : evalLowCLM (afCoreAt P inst m c ctrl) φ =
      (ScratchFreeConfig.ofModMul (cfgAt P inst m c hc ctrl hctrl)).approxSpec φ := by
    rw [afCoreAt_eq_core P inst m c ctrl hc hctrl, evalLowCLM_apply]
    exact Hybrid.sf_af_core_eval_sf (Lw P) (PhaseProductLowerer.ofPolicyShaved_need P) hP
      (cfgAt P inst m c hc ctrl hctrl) factoringProfile hcap hin
  rw [he, evalHighCLM_apply]
  exact (ScratchFreeConfig.ofModMul (cfgAt P inst m c hc ctrl hctrl)).approxSpec_error_of arithConst_1600 hcap hin


theorem toNat_zero' (r : Reg) : RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis)) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < regSize r
  · let j : Fin (regSize r) := ⟨i, hi⟩
    have hbit :=
      RegEncoding.bit_eq_testBit_toNat (r := r) (b := RegEncoding.zero (Basis := Model.qs.Basis)) j
    calc
      Nat.testBit (RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis))) i
          = RegEncoding.bit (r.get j) (RegEncoding.zero (Basis := Model.qs.Basis)) := by
            simpa [j] using hbit.symm
      _ = false := RegEncoding.bit_zero _
  · have hwidth : regSize r ≤ i := Nat.le_of_not_gt hi
    have hlt : RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis)) < 2 ^ regSize r := by
      simpa [ASize] using
        (RegEncoding.toNat_lt_ASize (r := r) (b := RegEncoding.zero (Basis := Model.qs.Basis)))
    have hpow : 2 ^ regSize r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hwidth
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow)

theorem coherentStart_zero : (sfRef P inst m).CoherentStart (HybridLayout.x inst.N (RR P inst m))
    (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨toNat_zero' _, toNat_zero' _, fun q _ => RegEncoding.bit_zero q, fun q _ => RegEncoding.bit_zero q⟩

theorem coherent (P : ShorLoweringPolicy) : AFHybridCoherentCorrectStmt P := by
  intro hP m T hT inst hodd hq
  let sf := sfRef P inst m
  have hx : sf.CoherentLayout (HybridLayout.x inst.N (RR P inst m)) :=
    ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩
  have ha : Nat.Coprime inst.a sf.N := inst.coprime
  have hm' : regSize (HybridLayout.x inst.N (RR P inst m)).active = Nat.log2 (2 * inst.N ^ 2) :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_x_width _ inst m
  have h := sf.coherentCircuit_success T hT inst rfl hx (Lw P) hP hq
    (fun e q => afCoreAt P inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ha ?_
    hm'
    (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ inst m)
    (coherentStart_zero P inst m)
  · have hsum : ∑ i ∈ Finset.range (HybridLayout.x inst.N (RR P inst m)).active.qubits.length,
        stepErr 1600 (Reference.referencePrecision m) =
        (regSize (HybridLayout.x inst.N (RR P inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m)) := by
      unfold stepErr
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
    rw [hsum] at h
    have hnn : 0 ≤ probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR P inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR P inst m)).active)
            (C := afCoherentHybrid P inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
      unfold probability_of_success
      apply Finset.sum_nonneg
      intro o _
      by_cases h : OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (HybridLayout.x inst.N (RR P inst m)).active) = ord inst.a inst.N inst.coprime
      · simp [r_found, h, MeasureClass.probMeas]
      · simp [r_found, h]
    show Reference.referenceSuccessProbabilityAt m inst.N ≤ _
    rw [Reference.referenceSuccessProbabilityAt]
    refine max_le hnn ((min_le_right _ _).trans ?_)
    unfold Reference.referenceRawSuccessProbabilityAt Reference.referenceApproximationErrorAt Reference.referenceK
    have e : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) =
        regSize (HybridLayout.x inst.N (RR P inst m)).active := by
      rw [hm']; simp [regSize, Reg.interval, Reg.width]
    have h' : probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR P inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR P inst m)).active)
            (C := afCoherentHybrid P inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) ≥ _ := h
    calc _ = κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * ((regSize (HybridLayout.x inst.N (RR P inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m))) := by rw [e]; ring
      _ ≤ _ := h'
  · intro i φ hφ
    exact afCoreAt_error P inst m hP _ _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active (List.get_mem _ _)))
      (sf.coherentCode_le_inputCode hφ)

theorem measuredStart_zero : (sfRef P inst m).CleanStart (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨toNat_zero' _, fun q _ => RegEncoding.bit_zero q, RegEncoding.bit_zero _⟩

theorem measured (P : ShorLoweringPolicy) : AFHybridMeasuredCorrectStmt P := by
  intro hP m T hT inst hodd
  let sf := sfRef P inst m
  have h := sf.measuredCircuit_success T hT inst rfl
    (fun j => afCoreAt P inst m (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N)
      (PhaseProductLowerer.Reference.referenceControl (Lw P) inst m))
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ?_ (measuredStart_zero P inst m)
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
    have := afCoreAt_error P inst m hP
      (inst.a ^ (2 ^ (Nat.log2 (2 * inst.N ^ 2) - 1 - j)) % inst.N)
      (firstControl inst.N (RR P inst m) (hN1' inst))
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (firstControl_outside (ℓ := m) (R := RR P inst m) (hN1' inst)) (sf.validSpan_le_inputCode hφ)
    rw [evalHighCLM_apply] at this
    exact this

end Hybrid.AFP13


namespace Hybrid.AFP13

theorem sf_nv_admissible :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible :=
  PolicySubmission.Policies.AfPp2048.admissible

theorem sf_nv_smallInst : Shor.Emit.Tests.smallInst.N % 2 = 1 := by decide

end Hybrid.AFP13

/-! ## Reference-name aliases (P-AF13 `_judge/Reference.lean`) -/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

theorem afHybrid_measured_correct (P : ShorLoweringPolicy) : AFHybridMeasuredCorrectStmt P :=
  Hybrid.AFP13.measured P

theorem afHybrid_coherent_correct (P : ShorLoweringPolicy) : AFHybridCoherentCorrectStmt P :=
  Hybrid.AFP13.coherent P

theorem afHybrid_nonvacuous :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧ Shor.Emit.Tests.smallInst.N % 2 = 1 :=
  ⟨Hybrid.AFP13.sf_nv_admissible, Hybrid.AFP13.sf_nv_smallInst⟩

end ShaveCert
end HRSHybrid
end IR
end Shor
