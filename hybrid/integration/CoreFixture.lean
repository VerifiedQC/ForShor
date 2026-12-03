import ReducedCore
import ApproxQFT.Submission.FixtureLayout

namespace Hybrid.CoreFixture

open Shor ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem profile : FactoringProfile (configContext cfg) := by
  change 2 ≤ 2 ∧ 3 < 2^2
  decide

def emitted : LowGate := hybridCoreFor ctx (coreStep3Layout cfg profile)
  (largestSquareResolver "Core/CT").middle (CorePhases.largestSquare ctx iso)

theorem emitted_eq : emitted = largestSquareCore cfg profile iso := rfl

theorem kept_width : (coreOwned (configContext cfg)).toFinset.card = 15 := by
  change (coreOwned ctx).toFinset.card = 15
  rw [coreOwned_register_count iso]
  rfl

theorem removed_width : (configContext cfg).scratch.ownedQubits.length = 13 := rfl

theorem full_width :
    (coreOwned (configContext cfg) ++ (configContext cfg).scratch.ownedQubits).toFinset.card = 28 := by
  change (coreOwned ctx ++ ctx.scratch.ownedQubits).toFinset.card = 28
  have hk : (coreOwned ctx).toFinset.card = 15 := kept_width
  have hr : ctx.scratch.ownedQubits.length = 13 := removed_width
  rw [old_register_delta iso, hk, hr]

theorem emitted_support :
    emitted.usedQubits ⊆ (coreOwned (configContext cfg)).toFinset :=
  largestSquareCore_support cfg profile iso

theorem emitted_excludes_scratch :
    Disjoint emitted.usedQubits (configContext cfg).scratch.ownedQubits.toFinset :=
  hybridCore_excludes_scratch cfg profile _
    (largestSquareResolver "Core/CT").middle_footprint _ iso

def zeroBasis : Model.ModelBasis := fun _ => false

theorem zeroBasis_ready : CoreBasisInput (configContext cfg) zeroBasis := by
  refine ⟨?_, fun _ _ => rfl⟩
  have hz := (read_zero_iff (configContext cfg).data.active.qubits zeroBasis).mpr (fun _ _ => rfl)
  change Model.mToNat (configContext cfg).data.active zeroBasis = 0 at hz
  rw [hz]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem emitted_nonempty : ∃ q, q ∈ emitted.usedQubits := by
  refine ⟨5, ?_⟩
  decide +kernel

theorem emitted_zero_eval :
    LowerGateClass.evalL (qs := Model.qs) emitted (Model.ket zeroBasis) =
      Model.qs.eval cfg.approxGate (Model.ket zeroBasis) := by
  rw [emitted_eq]
  exact largestSquareCore_eval cfg profile lowerer hP iso capacity (coreInput_ket zeroBasis_ready)

#print axioms emitted_eq
#print axioms kept_width
#print axioms removed_width
#print axioms full_width
#print axioms emitted_support
#print axioms emitted_excludes_scratch
#print axioms zeroBasis_ready
#print axioms emitted_nonempty
#print axioms emitted_zero_eval


/-- The same pinned configuration and empty-band baseline workspace witness. -/
def baseline : LowGate := lowerer.lowerGate ctx.coreGate capacity

/-- All three legal residue labels and both control values use the same
comparison theorem for these two actual compiled programs. -/
theorem emitted_matches_baseline (x : Nat) (hx : x < 3) (ctrl : Bool) :
    let ψ := Model.ket (initializedBasis (configContext cfg) x ctrl)
    LowerGateClass.evalL (qs := Model.qs) emitted ψ =
      LowerGateClass.evalL (qs := Model.qs) baseline ψ := by
  let ψ := Model.ket (initializedBasis (configContext cfg) x ctrl)
  have hψ : ψ ∈ coreInputCode (configContext cfg) := initialized_mem cfg iso hx ctrl
  dsimp only
  rw [emitted_eq, largestSquareCore_eval cfg profile lowerer hP iso capacity hψ]
  have hready : lowerer.GateWorkspaceCleanState Model.qs ctx.coreGate capacity ψ :=
    coreInput_compilerReady cfg lowerer hP iso capacity hψ
  exact (PhaseProductLowerer.lowerGate_correctness Model.qs lowerer hP ctx.coreGate capacity ψ hready).symm

theorem emitted_wire_count : emitted.usedQubits.card = 12 := by
  decide +kernel

theorem physical_labels :
    ctx.ctrl = 26 ∧ ctx.flag = 27 ∧ dataTop ctx = 2 ∧ step3Helper ctx = 5 ∧
      step4Helper ctx = 11 ∧ ctx.scratch.ownedQubits = List.range' 13 13 := by
  decide +kernel

#print axioms emitted_wire_count
#print axioms physical_labels
#eval emitted.usedQubits.card
#print axioms emitted_matches_baseline

end Hybrid.CoreFixture
