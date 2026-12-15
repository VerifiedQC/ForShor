import ForShor.Extensions.HRSHybrid.ShaveCutTests
import ForShor.ShorVerification.Framework.AqftDriver

/-!
# The approximate-QFT driver on the AF hybrid: its roles are the AF cut hybrid's cuts

On the hybrid, `.grow` realises the driver's `work` / `dataCarry` roles in the hybrid's slots
(`AqftDriver.mergeInto`: `work` → `t1 = t5`, `dataCarry` → `t2`; `classic m` → `classic m`, `directCT t` →
`leadingBit t`, `arithmeticCT t` → `truncated t`). `.shave` does the same, so the printed circuit is the AF cut hybrid
of the merged declaration and its certificates are `ShaveCert.afCutHybrid_{measured,coherent}` (B2). The cells check
the merge, and that the merged document's core is the AF cut core of the merged declaration gate by gate, for every
role choice.
-/

namespace Shor.IR.HRSHybrid.ShaveAqftTests

open Hybrid Shor.Emit.Tests ShaveCutTests

def dAll : AqftDriver := { work := .directCT 2, dataCarry := .arithmeticCT 1 }
def dClassic : AqftDriver := { work := .classic 3, dataCarry := .directCT 1 }
def dArith : AqftDriver := { work := .arithmeticCT 1 }

-- the merge, as `.grow` reads it
#guard AqftDriver.mergeInto (some dAll) none ==
  some { t1 := some (.leadingBit 2), t2 := some (.truncated 1), t5 := some (.leadingBit 2) }
#guard AqftDriver.mergeInto (some dClassic) none ==
  some { t1 := some (.classic 3), t2 := some (.leadingBit 1), t5 := some (.classic 3) }
#guard AqftDriver.mergeInto (some dArith) (some { wide := some 1 }) ==
  some { t1 := some (.truncated 1), t5 := some (.truncated 1), wide := some 1 }
#guard AqftDriver.mergeInto none none == none
#guard AqftDriver.mergeInto (some {}) none == none

/-- The merged declaration of a driver (and optional cuts). -/
def merged (d : AqftDriver) (ct : Option HybridApproxCT := none) : HybridApproxCT :=
  (AqftDriver.mergeInto (some d) ct).getD {}

-- the printed core of the merged document is the AF cut core of the merged declaration
#guard [dAll, dClassic, dArith].all fun d => [false, true].all fun fl => [2, 7].all fun c =>
  coreAgrees smallPolicy (merged d) fl c (Shave.docCut smallPolicy (merged d) fl false)
#guard coherentAgrees (afL smallPolicy) smallPolicy (merged dAll) false
  (Shave.docCut smallPolicy (merged dAll) false false)
#guard measuredAgrees (afL smallPolicy) smallPolicy (merged dClassic) true
  (Shave.docCut smallPolicy (merged dClassic) true true)
#guard treeCoreAgrees smallPolicy ShaveTreeTests.tK2 (merged dArith (some { low := some 2 })) false 2
  (Shave.treeDocCut smallPolicy ShaveTreeTests.tK2 (merged dArith (some { low := some 2 })) false false)
-- negative: the driver is not ignored
#guard !coreAgrees smallPolicy (merged dAll) false 2 (Shave.doc smallPolicy false)
-- the printed document attests the driver
#guard ((AqftDriver.attest (some dAll) (Shave.cutDocumentJson smallPolicy 6 (merged dAll) false true .rossSelinger)).getObjVal?
  "submitted_aqft_driver").toOption.isSome

end Shor.IR.HRSHybrid.ShaveAqftTests
