import ApproxHybridCore
import CoreFixture

namespace Hybrid.ApproxCoreFixture
open Shor ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

/-- The actual retained transforms use cutoff two; sensitive arithmetic
continues to use the exact resolver. -/
def emitted : LowGate := approxHybridCoreFor ctx (coreStep3Layout cfg CoreFixture.profile)
  (largestSquareResolver "Core/CT") 2 2 2 (CorePhases.largestSquare ctx iso)

theorem emitted_eq : emitted = approxHybridCore cfg CoreFixture.profile
    (largestSquareResolver "Core/CT") 2 2 2 (CorePhases.largestSquare ctx iso) := rfl

theorem emitted_excludes_scratch :
    Disjoint emitted.usedQubits (configContext cfg).scratch.ownedQubits.toFinset := by
  rw [emitted_eq]
  exact approxHybridCore_excludes_scratch cfg CoreFixture.profile _ 2 2 2 _ iso

theorem emitted_preserves_helper :
    Preserves (evalLowCLM emitted) (fun b => b (step4Helper (configContext cfg)) = false) := by
  rw [emitted_eq]
  exact approxHybridCore_preserves_helper cfg CoreFixture.profile _ 2 2 2 _

theorem emitted_error_exact : GateError emitted (CoreFixture.emitted)
    (ctBound (regSize ctx.work.active) 2 +
     2 * ctBound (regSize (ctx.data.grow 1).active) 2 + ctBound (regSize ctx.work.active) 2) := by
  rw [emitted_eq, CoreFixture.emitted_eq]
  exact approxHybridCore_error_exact cfg CoreFixture.profile _ 2 2 2 _

/-- One actual top-level work CT cross pair is omitted and has positive angle. -/
theorem work_ct_omits_nonzero :
    ∃ p : CrossPair ctx.work.active, p ∈ CrossPair.all ctx.work.active ∧
      p ∉ leadingPairs ctx.work.active 2 ∧ 0 < p.angle := by
  let p : CrossPair ctx.work.active := (⟨0, by decide⟩, ⟨0, by decide⟩)
  refine ⟨p, CrossPair.mem_all p, ?_, CrossPair.angle_pos p⟩
  decide +kernel

/-- The certified local work-QFT norm bound is strictly below the trivial cap. -/
theorem work_ct_bound_nontrivial : ctBound (regSize ctx.work.active) 2 < 2 := by
  decide +kernel

#print axioms emitted_eq
#print axioms emitted_excludes_scratch
#print axioms emitted_preserves_helper
#print axioms emitted_error_exact
#print axioms work_ct_omits_nonzero
#print axioms work_ct_bound_nontrivial
end Hybrid.ApproxCoreFixture
