import ApproxCoreFixture
import CoreExport

namespace Hybrid.SharpApproxCoreFixture

open Shor Lean ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

def emitted : LowGate := approxHybridCoreFor ctx (coreStep3Layout cfg CoreFixture.profile)
  (largestSquareResolver "Core/CT") 2 2 3 (CorePhases.largestSquare ctx iso)

theorem emitted_eq : emitted = approxHybridCore cfg CoreFixture.profile
    (largestSquareResolver "Core/CT") 2 2 3 (CorePhases.largestSquare ctx iso) := rfl

def emittedBound : ℚ := 143/112

theorem emitted_bound : GateError emitted CoreFixture.emitted emittedBound := by
  rw [emitted_eq, CoreFixture.emitted_eq]
  have h := approxHybridCore_error_exact cfg CoreFixture.profile
    (largestSquareResolver "Core/CT") 2 2 3 (CorePhases.largestSquare ctx iso)
  have he : ctBound (regSize ctx.work.active) 2 +
      2 * ctBound (regSize (ctx.data.grow 1).active) 2 +
      ctBound (regSize ctx.work.active) 3 = emittedBound := by decide +kernel
  rw [← he]
  exact h

theorem bound_nontrivial : emittedBound < 2 := by decide +kernel

theorem emitted_excludes_scratch :
    Disjoint emitted.usedQubits (configContext cfg).scratch.ownedQubits.toFinset := by
  rw [emitted_eq]
  exact approxHybridCore_excludes_scratch cfg CoreFixture.profile _ 2 2 3 _ iso

theorem emitted_preserves_helper :
    Preserves (evalLowCLM emitted) (fun b => b (step4Helper (configContext cfg)) = false) := by
  rw [emitted_eq]
  exact approxHybridCore_preserves_helper cfg CoreFixture.profile _ 2 2 3 _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem approximation_encodes : (CircuitIR.encode emitted).isSome = true := by
  decide +kernel

def exportSharpApproxCore : IO Unit := do
  match CircuitIR.encode emitted with
  | none => throw (IO.userError "sharp approximate core fixture is not encodable")
  | some candidate =>
    IO.println ("HYBRID_APPROX_CORE_EXPORT " ++ (Json.mkObj [
      ("fixture", CoreExport.fixtureMeta), ("approximate", candidate.document),
      ("cutoff", toJson ([2, 2, 3] : List Nat)), ("differential_bound", ratJson emittedBound)
    ]).compress)

#print axioms approximation_encodes
#print axioms emitted_bound
#print axioms bound_nontrivial
#print axioms emitted_preserves_helper
#print axioms emitted_excludes_scratch
#print axioms ApproxCoreFixture.work_ct_omits_nonzero
#eval exportSharpApproxCore

end Hybrid.SharpApproxCoreFixture
