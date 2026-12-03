import ForShor.ShorVerification.Implementation.Lowerer.Readout.Lowering
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Readout.Proofs.ShorSetup
import ForShor.ShorVerification.Implementation.Readout.Shor

/-!
# The semiclassical reference program over an abstract phase-product lowerer

`Readout/Proofs/ReferenceLayout.lean` and the plain-lowering part of
`Submission/CorrectSemiclassical.lean`, with `L : PhaseProductLowerer` in place of the policy:
the semiclassical circuit on the coherent reference layout of `L`
(`PhaseProductLowerer.Reference.allocateReferenceLayout L inst m`), control its first exponent
qubit, lowered through `L` (`lowerM`), meets the coherent reference's declared bound
`referenceSuccessProbabilityAt m N` from the all-zero ket (`referenceSemiclassicalLow_success`).
`Submission/TreeCorrectSemiclassical.lean` packages it as a `SemiclassicalProgram` and states it at a
tree submission.

The high-level success theorem (`Shor_correct_semiclassical_of_modMul_bound`) and the
setup conversion (`ShorApproxSetup.toSemiclassicalShorSetup`) do not mention a policy and are used as
they are; the reference setup and its clean start are the lowerer's (`Lowerer/Reference/`).
As in `CorrectSemiclassical.lean`, the semantics is in universe `0`.
-/

namespace Shor

namespace PhaseProductLowerer

namespace Reference

open _root_.Shor.Reference

-- `RL` abbreviates the reference layout of `L` at level `m`.
set_option hygiene false in
local notation "RL" => allocateReferenceLayout L inst m

/-! ## The reference layout (no semantics) -/

/-- The reference exponent register is nonempty (`N ≥ 2`). -/
theorem referenceX_pos (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    0 < regSize (RL).x.active := by
  rw [allocateReferenceLayout_x_width, Nat.log2_eq_log_two]
  have := inst.range
  exact Nat.log_pos Nat.one_lt_two (by nlinarith)

/-- The control qubit: the reference layout's first exponent qubit. -/
def referenceControl (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  (RL).x.active.get ⟨0, referenceX_pos L inst m⟩

theorem referenceX_qubits_eq (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (RL).x.active.qubits = referenceControl L inst m :: (RL).x.active.qubits.tail := by
  have key : ∀ (r : Reg) (h : 0 < regSize r), r.qubits = r.get ⟨0, h⟩ :: r.qubits.tail := by
    rintro ⟨l, hnd⟩ h
    cases l with
    | nil => simp [regSize, Reg.width] at h
    | cons q rest => rfl
  exact key _ (referenceX_pos L inst m)

theorem referenceOrderFindingSpaceLayout (L : PhaseProductLowerer)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    OrderFindingSpaceLayout (RL).x (RL).data (RL).work (RL).scratch (RL).flag :=
  ⟨reference_exponent_data_disjoint L inst m, reference_exponent_work_disjoint L inst m,
   reference_exponent_scratch_disjoint L inst m, reference_flag_outside_exponent L inst m⟩

theorem referenceCircuitWorkspace (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : ModMulCircuitWorkspaceOK (RL).data (RL).work :=
  reference_modMulCircuitWorkspaceOK L inst m

def referenceStep4Workspace (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    CmpLtNWWorkspace inst.N ((RL).data.grow 1) (RL).work (RL).scratch (RL).flag :=
  reference_step4Workspace L inst m

/-- The lowering workspace through `L` at the reference layout, for every number of rounds. -/
theorem referenceSemiclassicalWorkspaceOK (L : PhaseProductLowerer)
    (inst : ShorOrderFindingInstance) (m rounds : ℕ) :
    MWorkspaceOK L (orderFindingSemiclassical inst.a inst.N (referenceControl L inst m) rounds
      (RL).data (RL).work (RL).scratch (RL).flag
      (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m)) :=
  (semiclassical_hyps_of_coherent (referenceX_qubits_eq L inst m)
    (reference_gateWorkspaceOK L inst m) (referenceOrderFindingSpaceLayout L inst m)).1 rounds

/-- The semiclassical layout at the reference layout. -/
theorem referenceSemiclassicalLayout (L : PhaseProductLowerer)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    SemiclassicalLayout (referenceControl L inst m) (RL).data (RL).work (RL).scratch (RL).flag :=
  (semiclassical_hyps_of_coherent (referenceX_qubits_eq L inst m)
    (reference_gateWorkspaceOK L inst m) (referenceOrderFindingSpaceLayout L inst m)).2

/-! ## The lowered circuit -/

/-- The semiclassical reference circuit at level `m` through `L`: `lowerM L` of
`orderFindingSemiclassical` on `L`'s reference layout, control its first exponent qubit,
`regSize x.active = log₂(2N²)` rounds. -/
def referenceSemiclassicalLow (L : PhaseProductLowerer) (m : ℕ) (inst : ShorOrderFindingInstance) :
    MLowGate :=
  orderFindingSemiclassicalLow L inst.a inst.N (referenceControl L inst m)
    (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
    (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m)
    (referenceSemiclassicalWorkspaceOK L inst m _)

/-! ## The success bound -/

section Success

variable {qs : QSemantics.{0}}
variable [RegEncoding qs.Basis]
variable [MeasureClass qs]
variable [GateSemanticsFacts qs]
variable [LowerGateClass qs]

/-- The high-level semiclassical circuit at `L`'s reference layout, run from the all-zero ket,
meets the unclamped declared bound. -/
theorem referenceSemiclassical_raw_success (L : PhaseProductLowerer) (m : ℕ) (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance) :
    referenceRawSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (RL).x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize (RL).x.active)
        ((orderFindingSemiclassical inst.a inst.N (referenceControl L inst m)
            (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
            (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m)).eval
          (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
  let hsetup := (referenceApproxSetup (qs := qs) L inst m).toSemiclassicalShorSetup
    (referenceX_pos L inst m)
  have hb := Shor_correct_semiclassical_of_modMul_bound 1600 (modMul_approx_valid_dist_1600 qs)
    T hT inst (referenceControl L inst m) (RL).x (RL).data (RL).work (RL).scratch (RL).flag _
    (allocateReferenceLayout_x_width L inst m) (allocateReferenceLayout_data_width L inst m) _
    hsetup
  have herr : 2 * (regSize (RL).x.active : ℝ) * Real.sqrt (2 * (1600 * referencePrecision m))
      = referenceApproximationErrorAt m inst.N := by
    rw [allocateReferenceLayout_x_width]
    simp [referenceApproximationErrorAt, referenceK]
  unfold referenceRawSuccessProbabilityAt
  rw [← herr]
  exact hb

omit [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- The semiclassical success functional is nonnegative. -/
theorem probability_of_success_M_nonneg (T : ℕ → ℕ) (verify : ℕ → Bool) (m r Q : ℕ)
    (ψ : MState qs) : 0 ≤ probability_of_success_M T verify m r Q ψ := by
  unfold probability_of_success_M
  refine Finset.sum_nonneg fun o _ => mul_nonneg ?_ ?_
  · unfold r_found
    split_ifs <;> norm_num
  · unfold recordOutcomeProb
    refine tsum_nonneg fun rec => ?_
    split_ifs
    · unfold recordProb
      positivity
    · exact le_rfl

/-- **The semiclassical reference circuit through `L` meets the coherent reference's declared
bound** `referenceSuccessProbabilityAt m N`, run from the all-zero ket with `log₂(2N²)` rounds, for
every lowerer whose policy is admissible, every level, complete continued-fraction search and
order-finding instance. -/
theorem referenceSemiclassicalLow_success (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (regSize (RL).x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize (RL).x.active)
          ((referenceSemiclassicalLow L m inst).eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
  intro T hT inst
  let hsetup := (referenceApproxSetup (qs := qs) L inst m).toSemiclassicalShorSetup
    (referenceX_pos L inst m)
  have heval := semiclassical_lowerM_eval (qs := qs) hP inst.a inst.N (referenceControl L inst m)
    (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
    (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m)
    (referenceSemiclassicalWorkspaceOK L inst m _) (referenceSemiclassicalLayout L inst m) _
    (Readout.SemiclassicalWorkspaceCleanInput.of_shor
      (allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m))
    hsetup.clean_input.2.2.2.2.2.1
  show referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (RL).x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize (RL).x.active)
        ((lowerM L (orderFindingSemiclassical inst.a inst.N (referenceControl L inst m)
            (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
            (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m))
          (referenceSemiclassicalWorkspaceOK L inst m _)).eval
          (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))
  rw [heval, referenceSuccessProbabilityAt]
  exact max_le (probability_of_success_M_nonneg _ _ _ _ _ _)
    ((min_le_right _ _).trans (referenceSemiclassical_raw_success L m T hT inst))

end Success

end Reference

end PhaseProductLowerer

end Shor
