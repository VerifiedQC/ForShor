import ForShor.Lowering.Tree.NonVacuity.MultiplierProviders
import ForShor.Lowering.Tree.NonVacuity.Pebble
import ForShor.Lowering.Tree.NonVacuity.MbQft
import ForShor.Lowering.Tree.NonVacuity.ShaveGidney
import ForShor.Lowering.Tree.NonVacuity.PTPCtrl
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform
import ForShor.Lowering.Tree.NonVacuity.Skeletons

/-!
# The concrete witnesses of the per-subroutine validators

A second root of the library: these modules import the standard model through
`ForShor.Lowering.Tree.NonVacuity`, so they stay outside the closure of the
statements themselves.
-/
