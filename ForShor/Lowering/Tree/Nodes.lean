import ForShor.Lowering.Tree.Node.MultiplierProviders
import ForShor.Lowering.Tree.Pebble
import ForShor.Lowering.Tree.Node.MbQft
import ForShor.Lowering.Tree.ShaveGidney
import ForShor.Lowering.Tree.PTPCtrl
import ForShor.Lowering.Tree.PTPLeafUniform
import ForShor.Lowering.Tree.PPShaveTree
import ForShor.Lowering.Tree.PTPTree
import ForShor.Lowering.Tree.PTPSignedLeaf
import ForShor.Lowering.Tree.PTPCmaLeaf
import ForShor.Lowering.Tree.SlicedScratchPeak
import ForShor.Lowering.Tree.RectToomCook
import ForShor.Lowering.Tree.PTPHwpLeaf
import ForShor.Lowering.Tree.TapMerge

/-!
# The per-subroutine validators

One module per subroutine, each stating its `node_sound_*` lemma in three
parts: the exact construction it lowers to, its exact cost against the cost row
the binary prints for it, and its compatibility with the connector lemmas it
plugs into. No subroutine is ranked without one.

The main theorems are stated here and proved elsewhere; the concrete witnesses
that keep them from being vacuous are under `NonVacuity/`.
-/
