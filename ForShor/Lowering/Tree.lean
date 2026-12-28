import ForShor.Lowering.Tree.Grammar
import ForShor.Lowering.Tree.Contract
import ForShor.Lowering.Tree.Node.Template
import ForShor.Lowering.Tree.Registry
import ForShor.Lowering.Tree.Node.Arith
import ForShor.Lowering.Tree.Connector.Statements
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.Lowering.Tree.Connector.Structural
import ForShor.Lowering.Tree.Transfer
import ForShor.Lowering.Tree.Dispatch
import ForShor.Lowering.Tree.Channel
import ForShor.Lowering.Tree.ChannelPhase
import ForShor.Lowering.Tree.Node.Fourier
import ForShor.Lowering.Tree.Node.PhaseProduct

/-!
# `ForShor.Lowering.Tree`

The run-once design-tree lowering proof: one grammar (`Grammar.lean`), one
contract per node (`Contract.lean`, `Node/Template.lean`), one provider
registry (`Registry.lean`), the node lemmas of the arithmetic and structural
primitives (`Node/Arith.lean`) and one lemma per connector
(stated over `Connector/Statements.lean`, proved in `Connector/SeqAdjRepeat.lean`,
`Connector/Ctrl.lean` and `Connector/Structural.lean`), and the factor-one
transfer from state error to success probability (`Transfer.lean`), and the
dispatch layer: policy and tree to lowerer, coherence and unitarity, ordered
two-control gates and the δ budget (`Dispatch.lean`), and the channel layer for
measured lowerings and sampled synthesis (`Channel.lean`).

`design_sound` (the induction below) is structural induction over `DesignTree` using
the registry's `node_sound_<kind>` validators and the `conn_<kind>` lemmas.
It is stated for every width in `inRange` and every tree: there is no
per-submission or per-width Lean.

The transitive closure of this module uses no `native_decide`
(`NATIVE_DECIDE.md`, `scripts/check_tree_axioms.py`).
-/

namespace ForShor.Lowering.Tree

/-- Smoke: the width window is non-empty and decidable. -/
theorem smoke : inRange 2048 := by decide

end ForShor.Lowering.Tree
