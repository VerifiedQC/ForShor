import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCertificate

/-!
# The AF hybrid of a tree is correct (P-AF13 ported to `ofTreeShaved P t`)

P-AF13's run declarations (`Proofs/ShaveCertificate.lean`, `Hybrid.AFP13`) with `ofPolicyShaved P` replaced by
`ofTreeShaved P t` and the circuits by their tree versions (`ShaveTreeHybrid.lean`), in `Hybrid.AFP13T`. The
lowerer-generic lemmas (`Hybrid.sf_af_*`, P-AF9's `AFProvider` facts) are P-AF13's and P-AF9's own. Mechanical port.
-/

open Shor Hybrid HybridLayout ArithmeticAQFT
open Shor.IR.HRSHybrid.ShaveCert
set_option linter.deprecated false


namespace Hybrid.AFP13T
variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ)

theorem hN1' : 1 < inst.N := by have := inst.range; omega

abbrev Lw := PhaseProductLowerer.ofTreeShaved P t
abbrev RR := referenceReserves (PhaseProductLowerer.ofTreeShaved P t) inst m

noncomputable abbrev cfgAt (c : ℕ) (hc : Nat.Coprime c inst.N) (ctrl : ℕ) (hctrl : ControlOutside inst.N m (RR P t inst m) ctrl) :
    ModMulConfig (Reference.referencePrecision m) :=
  config inst.N m (RR P t inst m) (hN1' inst) (referenceReserves_ready _ inst m).fits c hc ctrl hctrl

noncomputable abbrev sfRef : ScratchFreeConfig (Reference.referencePrecision m) :=
  ScratchFreeConfig.ofModMul (cfgAt P t inst m 1 (Nat.coprime_one_left _) _ (firstControl_outside (ℓ := m) (R := RR P t inst m) (hN1' inst)))

theorem afCoreAt_eq_core (c ctrl : ℕ) (hc : Nat.Coprime c inst.N) (hctrl : ControlOutside inst.N m (RR P t inst m) ctrl) :
    afTreeCoreAt P t inst m c ctrl =
      (AFProvider.afProvider (Lw P t) (configContext (cfgAt P t inst m c hc ctrl hctrl))).core
        (cfgAt P t inst m c hc ctrl hctrl) factoringProfile := by
  have hs := coreStep3Layout (cfgAt P t inst m c hc ctrl hctrl) factoringProfile
  unfold afTreeCoreAt
  rw [dif_pos ⟨hs.helperOutside, hs.flagOutside, hs.distinct⟩]
  rfl

set_option maxRecDepth 8192 in
theorem afCoreAt_error (hP : P.Admissible) (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ControlOutside inst.N m (RR P t inst m) ctrl) {φ : Model.State}
    (hφ : φ ∈ (sfRef P t inst m).inputCode) :
    ‖evalLowCLM (afTreeCoreAt P t inst m c ctrl) φ -
      evalHighCLM (Gate.idealCtrlModMul c inst.N (sfRef P t inst m).data.active ctrl) φ‖ ≤
      stepErr 1600 (Reference.referencePrecision m) * ‖φ‖ := by
  have hcap : (ScratchFreeConfig.ofModMul (cfgAt P t inst m c hc ctrl hctrl)).LeafCapacity :=
    ScratchFreeConfig.leafCapacity_of _ (p₀Capacity (referenceReserves_ready _ inst m))
  have hin : φ ∈ (ScratchFreeConfig.ofModMul (cfgAt P t inst m c hc ctrl hctrl)).inputCode := hφ
  have he : evalLowCLM (afTreeCoreAt P t inst m c ctrl) φ =
      (ScratchFreeConfig.ofModMul (cfgAt P t inst m c hc ctrl hctrl)).approxSpec φ := by
    rw [afCoreAt_eq_core P t inst m c ctrl hc hctrl, evalLowCLM_apply]
    exact Hybrid.sf_af_core_eval_sf (Lw P t) ((rfl : (PhaseProductLowerer.ofTreeShaved P t).need = AF.zeroNeed)) hP
      (cfgAt P t inst m c hc ctrl hctrl) factoringProfile hcap hin
  rw [he, evalHighCLM_apply]
  exact (ScratchFreeConfig.ofModMul (cfgAt P t inst m c hc ctrl hctrl)).approxSpec_error_of arithConst_1600 hcap hin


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

theorem coherentStart_zero : (sfRef P t inst m).CoherentStart (HybridLayout.x inst.N (RR P t inst m))
    (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨toNat_zero' _, toNat_zero' _, fun q _ => RegEncoding.bit_zero q, fun q _ => RegEncoding.bit_zero q⟩

theorem coherent (P : ShorLoweringPolicy) (t : ShorLoweringTree) : AFTreeHybridCoherentCorrectStmt P t := by
  intro hP m T hT inst hodd hq
  let sf := sfRef P t inst m
  have hx : sf.CoherentLayout (HybridLayout.x inst.N (RR P t inst m)) :=
    ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩
  have ha : Nat.Coprime inst.a sf.N := inst.coprime
  have hm' : regSize (HybridLayout.x inst.N (RR P t inst m)).active = Nat.log2 (2 * inst.N ^ 2) :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_x_width _ inst m
  have h := sf.coherentCircuit_success T hT inst rfl hx (Lw P t) hP hq
    (fun e q => afTreeCoreAt P t inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ha ?_
    hm'
    (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ inst m)
    (coherentStart_zero P t inst m)
  · have hsum : ∑ i ∈ Finset.range (HybridLayout.x inst.N (RR P t inst m)).active.qubits.length,
        stepErr 1600 (Reference.referencePrecision m) =
        (regSize (HybridLayout.x inst.N (RR P t inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m)) := by
      unfold stepErr
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
    rw [hsum] at h
    have hnn : 0 ≤ probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR P t inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR P t inst m)).active)
            (C := afTreeCoherentHybrid P t inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
      unfold probability_of_success
      apply Finset.sum_nonneg
      intro o _
      by_cases h : OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (HybridLayout.x inst.N (RR P t inst m)).active) = ord inst.a inst.N inst.coprime
      · simp [r_found, h, MeasureClass.probMeas]
      · simp [r_found, h]
    show Reference.referenceSuccessProbabilityAt m inst.N ≤ _
    rw [Reference.referenceSuccessProbabilityAt]
    refine max_le hnn ((min_le_right _ _).trans ?_)
    unfold Reference.referenceRawSuccessProbabilityAt Reference.referenceApproximationErrorAt Reference.referenceK
    have e : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) =
        regSize (HybridLayout.x inst.N (RR P t inst m)).active := by
      rw [hm']; simp [regSize, Reg.interval, Reg.width]
    have h' : probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (HybridLayout.x inst.N (RR P t inst m)).active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (HybridLayout.x inst.N (RR P t inst m)).active)
            (C := afTreeCoherentHybrid P t inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) ≥ _ := h
    calc _ = κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * ((regSize (HybridLayout.x inst.N (RR P t inst m)).active : ℝ) *
          Real.sqrt (2 * (1600 * Reference.referencePrecision m))) := by rw [e]; ring
      _ ≤ _ := h'
  · intro i φ hφ
    exact afCoreAt_error P t inst m hP _ _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active (List.get_mem _ _)))
      (sf.coherentCode_le_inputCode hφ)

theorem measuredStart_zero : (sfRef P t inst m).CleanStart (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨toNat_zero' _, fun q _ => RegEncoding.bit_zero q, RegEncoding.bit_zero _⟩

theorem measured (P : ShorLoweringPolicy) (t : ShorLoweringTree) : AFTreeHybridMeasuredCorrectStmt P t := by
  intro hP m T hT inst hodd
  let sf := sfRef P t inst m
  have h := sf.measuredCircuit_success T hT inst rfl
    (fun j => afTreeCoreAt P t inst m (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N)
      (PhaseProductLowerer.Reference.referenceControl (Lw P t) inst m))
    (fun _ => stepErr 1600 (Reference.referencePrecision m)) ?_ (measuredStart_zero P t inst m)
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
    have := afCoreAt_error P t inst m hP
      (inst.a ^ (2 ^ (Nat.log2 (2 * inst.N ^ 2) - 1 - j)) % inst.N)
      (firstControl inst.N (RR P t inst m) (hN1' inst))
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
      (firstControl_outside (ℓ := m) (R := RR P t inst m) (hN1' inst)) (sf.validSpan_le_inputCode hφ)
    rw [evalHighCLM_apply] at this
    exact this

end Hybrid.AFP13T

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

theorem afTreeHybrid_measured_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeHybridMeasuredCorrectStmt P t :=
  Hybrid.AFP13T.measured P t

theorem afTreeHybrid_coherent_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeHybridCoherentCorrectStmt P t :=
  Hybrid.AFP13T.coherent P t

end ShaveCert
end HRSHybrid
end IR
end Shor
