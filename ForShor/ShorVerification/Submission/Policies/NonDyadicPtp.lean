import ForShor.ShorVerification.Submission.Policies.Common
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Table.Contract

/-!
# A PhaseTripleProduct policy on a non-dyadic point (upstream #99; COMPAT #36)

`PTP.PTPTable.contract` names no point (#99), so a PTP table on any `3 k - 2` pairwise distinct points that its
program consumes in order is admitted. This is `BoardCheckTests`' `ptpK2` / `ptpNonDyadic` (`k = 2` on `0, ∞, 1, 3`;
each point's row is built in one register, consumed by `phaseProduct` and undone), as a policy file, so the `.shave`
cells (`Emit/Tests/ShavePTPSym.lean`) and the menu pilot (PTP-15, PTP-15g) can use it.
-/

namespace PolicySubmission.Policies.NonDyadicPtp

open Shor Operations

def table : PTP.PTPTable where
  k := 2
  pts := [Point.int 0, Point.frac 0, Point.int 1, Point.int 3]
  ops :=
    [ valid_ops.phaseProduct 0
    , valid_ops.phaseProduct 1
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 1 false 1
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 1 true 0
    ]

def policy : PTP.PTPPolicy where
  bands := [⟨80, table⟩]

example : table.pts.all PTP.validPoint? = false := by decide +kernel
example : table.contract = true := by decide +kernel
example : policy.allDyadic = false := by decide +kernel
example : policy.check = true := by decide +kernel

end PolicySubmission.Policies.NonDyadicPtp
