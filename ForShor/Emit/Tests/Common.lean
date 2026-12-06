import ForShor.ShorVerification.Implementation.Reference.Standard.Main
import ForShor.Emit.Json.LowGateJson
import ForShor.Emit.Symbolic.Bundle
import ForShor.ShorVerification.Submission.Decide
import ForShor.Emit.Lower.PhaseProduct
import ForShor.Emit.Lower.Qft
import ForShor.Emit.Reflect.Driver
import ForShor.Emit.IR.Instantiate
import ForShor.Emit.IR.WellFormed

/-!
# Emitter acceptance tests: shared definitions

The tiny instances (`smallLowering`, `smallPolicy`, `smallInst`, `k3Lowering`) and the reference layout of the `shor_gate` / `shor`
checks (`r2_6g_ops`, `r2_6g_pol`, `r2_6g_layout`) that more than one test module reads. Split out of
`Emit/Tests.lean` (audit item I-07); the definitions are copied unchanged. This module also carries the imports of the
original file, so every test module sees the same environment as before.
-/

namespace Shor.Emit.Tests

/-- A tiny concrete instance: `a = 2`, `N = 3` (`gcd 2 3 = 1`, `0 < 2 < 3`). -/
def smallLowering : ShorLoweringSetup := standardLoweringSetup 2 (by decide)

/-- The same table as a one-band policy, which is what the Reference layer
takes since the policy migration. -/
def smallPolicy : ShorLoweringPolicy := standardPolicy 2 (by decide)

theorem smallPolicy_admissible : smallPolicy.Admissible :=
  standardPolicy_admissible 2 (by decide)

def smallInst : ShorOrderFindingInstance := ⟨2, 15, by decide, by decide⟩

/-- 4. Exercise the `k = 3` (`q k = 5`) interpolation-coefficient path. -/
def k3Lowering : ShorLoweringSetup := standardLoweringSetup 3 (by decide)

def r2_6g_ops := smallLowering.ops

/-- The same table as a policy, for the Reference allocators. -/
def r2_6g_pol : ShorLoweringPolicy := smallPolicy

def r2_6g_layout : Reference.ReferenceShorLayout :=
  Reference.allocateReferenceLayout r2_6g_pol smallInst 0

end Shor.Emit.Tests
