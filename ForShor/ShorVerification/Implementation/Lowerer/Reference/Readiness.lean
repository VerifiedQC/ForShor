import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Layout
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Workspace
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Dynamic

/-!
# `Reference.Standard.Proofs.Readiness` over an abstract phase-product lowerer

The policy-parameterized declarations of `Reference/Standard/Proofs/Readiness.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
namespace Reference

open _root_.Shor.Reference

universe u

@[simp] private theorem toNat_ground_zero {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < regSize r
  · let j : Fin (regSize r) := ⟨i, hi⟩
    have hbit :=
      RegEncoding.bit_eq_testBit_toNat (r := r) (b := RegEncoding.zero (Basis := Basis)) j
    calc
      Nat.testBit (RegEncoding.toNat r (RegEncoding.zero (Basis := Basis))) i
          = RegEncoding.bit (r.get j) (RegEncoding.zero (Basis := Basis)) := by
            simpa [j] using hbit.symm
      _ = false := RegEncoding.bit_zero _
  · have hwidth : regSize r ≤ i := Nat.le_of_not_gt hi
    have hlt : RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) < 2 ^ regSize r := by
      simpa [ASize] using
        (RegEncoding.toNat_lt_ASize (r := r) (b := RegEncoding.zero (Basis := Basis)))
    have hpow : 2 ^ regSize r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hwidth
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow)

@[simp] private theorem freshZero_ground_zero {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    FreshZero r (RegEncoding.zero (Basis := Basis)) := by
  unfold FreshZero
  exact toNat_ground_zero r

variable {qs : QSemantics} [RegEncoding qs.Basis]
variable (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)

/-- The layout satisfies `ShorApproxSetupMinimal` in the all-zero state. -/
def referenceApproxSetupMinimal :
    ShorApproxSetupMinimal qs (referencePrecision m) inst.N (referenceX L inst m)
      (referenceData L inst m) (referenceWork L inst m) (referenceScratch L inst m)
      (referenceFlag L inst m) (RegEncoding.zero (Basis := qs.Basis)) where
  step4_workspace := reference_step4Workspace L inst m
  exponent_data_disjoint := reference_exponent_data_disjoint L inst m
  algorithm1_precision := reference_algorithm1Precision L inst m
  exponent_zero := toNat_ground_zero (referenceX L inst m).active
  data_zero := toNat_ground_zero (referenceData L inst m).active
  work_zero := toNat_ground_zero (referenceWork L inst m).active
  scratch_zero := toNat_ground_zero (referenceScratch L inst m).active
  flag_zero := toNat_ground_zero (qubitReg (referenceFlag L inst m))

/-- `referenceApproxSetupMinimal` through `allocateReferenceLayout`. -/
def allocatedReferenceApproxSetupMinimal :
    ShorApproxSetupMinimal qs (referencePrecision m) inst.N
      (allocateReferenceLayout L inst m).x (allocateReferenceLayout L inst m).data
      (allocateReferenceLayout L inst m).work (allocateReferenceLayout L inst m).scratch
      (allocateReferenceLayout L inst m).flag (RegEncoding.zero (Basis := qs.Basis)) := by
  simpa [allocateReferenceLayout] using referenceApproxSetupMinimal (qs := qs) L inst m

theorem referenceWorkspaceCleanInput :
    ShorWorkspaceCleanInput (referenceX L inst m) (referenceData L inst m) (referenceWork L inst m)
      (referenceScratch L inst m) (RegEncoding.zero (Basis := qs.Basis)) := by
  unfold ShorWorkspaceCleanInput
  exact ⟨freshZero_ground_zero (referenceX L inst m).reserve,
    freshZero_ground_zero (referenceData L inst m).reserve,
    freshZero_ground_zero (referenceWork L inst m).reserve,
    freshZero_ground_zero (referenceScratch L inst m).reserve⟩

theorem allocatedReferenceWorkspaceCleanInput :
    ShorWorkspaceCleanInput (allocateReferenceLayout L inst m).x
      (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
      (allocateReferenceLayout L inst m).scratch (RegEncoding.zero (Basis := qs.Basis)) := by
  simpa [allocateReferenceLayout] using referenceWorkspaceCleanInput (qs := qs) L inst m

theorem allocatedReferenceWorkspaceLargeEnough :
    ShorWorkspaceLargeEnough L (allocateReferenceLayout L inst m).x
      (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
      (allocateReferenceLayout L inst m).scratch := by
  simpa [allocateReferenceLayout] using reference_shorWorkspaceLargeEnough L inst m

theorem allocatedReferenceWorkspaceIsolation :
    ShorWorkspaceIsolation (allocateReferenceLayout L inst m).x
      (allocateReferenceLayout L inst m).work (allocateReferenceLayout L inst m).scratch
      (allocateReferenceLayout L inst m).flag := by
  simpa [allocateReferenceLayout] using reference_shorWorkspaceIsolation L inst m

/-- Every precondition of the lowered Shor correctness theorem holds of the layout
in the all-zero state: no caller supplies a reserve-size, disjointness, layout or
cleanliness hypothesis. -/
def referenceLayout_ready :
    LoweredShorReady qs L (referencePrecision m) inst.a inst.N
      (allocateReferenceLayout L inst m).x (allocateReferenceLayout L inst m).data
      (allocateReferenceLayout L inst m).work (allocateReferenceLayout L inst m).scratch
      (allocateReferenceLayout L inst m).flag (RegEncoding.zero (Basis := qs.Basis)) where
  approx := allocatedReferenceApproxSetupMinimal (qs := qs) L inst m
  workspace_large_enough := allocatedReferenceWorkspaceLargeEnough L inst m
  workspace_isolated := allocatedReferenceWorkspaceIsolation L inst m
  workspace_initially_zero := allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m

/-- The full approximate-Shor setup, from the readiness package. -/
noncomputable def referenceApproxSetup :
    ShorApproxSetup qs (referencePrecision m) inst.N
      (allocateReferenceLayout L inst m).x (allocateReferenceLayout L inst m).data
      (allocateReferenceLayout L inst m).work (allocateReferenceLayout L inst m).scratch
      (allocateReferenceLayout L inst m).flag (RegEncoding.zero (Basis := qs.Basis)) :=
  (referenceLayout_ready (qs := qs) L inst m).toShorApproxSetup

/-- The lowering's workspace, through the setup. -/
theorem referenceLowerWorkspace :
    GateWorkspaceOK L
      (orderFindingApprox inst.a inst.N (allocateReferenceLayout L inst m).x
        (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
        (allocateReferenceLayout L inst m).scratch (allocateReferenceLayout L inst m).flag
        (referenceApproxSetup (qs := qs) L inst m).circuit_workspace
        (referenceApproxSetup (qs := qs) L inst m).step4_workspace) :=
  gateWorkspaceOK_orderFindingApprox (L := L) (η := referencePrecision m) (a := inst.a)
    (N := inst.N) (x := (allocateReferenceLayout L inst m).x)
    (data := (allocateReferenceLayout L inst m).data)
    (work := (allocateReferenceLayout L inst m).work)
    (scratch := (allocateReferenceLayout L inst m).scratch)
    (flag := (allocateReferenceLayout L inst m).flag)
    (b0 := RegEncoding.zero (Basis := qs.Basis))
    (referenceApproxSetup (qs := qs) L inst m)
    (allocatedReferenceWorkspaceLargeEnough L inst m)

/-- The lowering's workspace, from the static layout facts alone: no semantics. -/
theorem reference_gateWorkspaceOK :
    GateWorkspaceOK L
      (orderFindingApprox inst.a inst.N (allocateReferenceLayout L inst m).x
        (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
        (allocateReferenceLayout L inst m).scratch (allocateReferenceLayout L inst m).flag
        (reference_modMulCircuitWorkspaceOK L inst m) (reference_step4Workspace L inst m)) := by
  have hlayout :
      ModExpLayout (allocateReferenceLayout L inst m).x.active
        (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
        (allocateReferenceLayout L inst m).flag := by
    simpa [allocateReferenceLayout] using
      modExpLayout_of_disjoint
        (reference_exponent_data_disjoint L inst m)
        (reference_data_work_disjoint L inst m)
        (reference_flag_outside_data L inst m)
        (reference_flag_outside_work L inst m)
        (reference_controls_outside_work L inst m)
        (reference_flag_outside_controls L inst m)
  exact gateWorkspaceOK_orderFindingApprox_of_static L inst.a inst.N
    (allocateReferenceLayout L inst m).x (allocateReferenceLayout L inst m).data
    (allocateReferenceLayout L inst m).work (allocateReferenceLayout L inst m).scratch
    (allocateReferenceLayout L inst m).flag
    (reference_modMulCircuitWorkspaceOK L inst m) (reference_step4Workspace L inst m)
    hlayout (allocatedReferenceWorkspaceLargeEnough L inst m)

/-- The layout is ready: the circuit can be built on it. -/
theorem reference_ready : Ready L inst m where
  layout := reference_layoutOK L inst m
  lowering := reference_gateWorkspaceOK L inst m

end Reference
end PhaseProductLowerer

end Shor
