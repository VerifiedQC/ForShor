import ApproxCoreFixture
import CoreExport

namespace Hybrid.ApproxCoreExport

open Shor Lean ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

def emittedCutoff : Nat := 2

def emittedBound : ℚ :=
  ctBound (regSize ctx.work.active) emittedCutoff +
  2 * ctBound (regSize (ctx.data.grow 1).active) emittedCutoff +
  ctBound (regSize ctx.work.active) emittedCutoff

theorem emitted_bound :
    GateError ApproxCoreFixture.emitted CoreFixture.emitted emittedBound :=
  ApproxCoreFixture.emitted_error_exact

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem approximation_encodes : (CircuitIR.encode ApproxCoreFixture.emitted).isSome = true := by
  decide +kernel

def exportApproxCore : IO Unit := do
  match CircuitIR.encode ApproxCoreFixture.emitted with
  | none => throw (IO.userError "approximate core fixture is not encodable")
  | some candidate =>
    IO.println ("HYBRID_APPROX_CORE_EXPORT " ++ (Json.mkObj [
      ("fixture", CoreExport.fixtureMeta), ("approximate", candidate.document),
      ("cutoff", toJson emittedCutoff), ("differential_bound", ratJson emittedBound)
    ]).compress)

#print axioms approximation_encodes
#print axioms emitted_bound
#print axioms ApproxCoreFixture.emitted_preserves_helper
#print axioms ApproxCoreFixture.emitted_excludes_scratch
#print axioms ApproxCoreFixture.work_ct_omits_nonzero
#eval exportApproxCore

end Hybrid.ApproxCoreExport
