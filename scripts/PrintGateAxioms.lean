import ForShor.Lowering.Tree

/-!
Axiom gate for `ForShor.Lowering.Tree`.

`scripts/check_tree_axioms.py` builds the `LoweringTree` library, runs this file
and fails if any printed axiom is outside {propext, Classical.choice,
Quot.sound}, if `Lean.ofReduceBool` (the `native_decide` axiom) or `sorryAx`
appears for a gate theorem, or if any module in the transitive closure of
`ForShor.Lowering.Tree` contains `native_decide`.

Every later proof adds its main theorems to this list.
-/

open ForShor.Lowering.Tree

#print axioms ForShor.Lowering.Tree.smoke
#print axioms ForShor.Lowering.Tree.inRange_min
#print axioms ForShor.Lowering.Tree.inRange_max
#print axioms ForShor.Lowering.Tree.not_inRange_below
#print axioms ForShor.Lowering.Tree.not_inRange_above
#print axioms ForShor.Lowering.Tree.honours_idContract
#print axioms ForShor.Lowering.Tree.honours_idContract_ctrl
#print axioms ForShor.Lowering.Tree.Registry.exampleRegistry_covers
#print axioms ForShor.Lowering.Tree.conn_seq
#print axioms ForShor.Lowering.Tree.conn_seq_texact_add
#print axioms ForShor.Lowering.Tree.conn_seq_toffoli_add
#print axioms ForShor.Lowering.Tree.conn_adj
#print axioms ForShor.Lowering.Tree.toffoliCount_adj
#print axioms ForShor.Lowering.Tree.rotationAnglesM_adj
#print axioms ForShor.Lowering.Tree.rotationPrice_adj
#print axioms ForShor.Lowering.Tree.adjM_eq_none_of_not_coherent
#print axioms ForShor.Lowering.Tree.toffoliCount_rep
#print axioms ForShor.Lowering.Tree.rotationAnglesM_rep
#print axioms ForShor.Lowering.Tree.peak_seq
#print axioms ForShor.Lowering.Tree.peak_ge_card
#print axioms ForShor.Lowering.Tree.wfM_reverse
#print axioms ForShor.Lowering.Tree.peak_adj
#print axioms ForShor.Lowering.Tree.after_adj
#print axioms ForShor.Lowering.Tree.wfM_adj
#print axioms ForShor.Lowering.Tree.conn_adj_full
#print axioms ForShor.Lowering.Tree.peak_repeat_clean
#print axioms ForShor.Lowering.Tree.conn_repeat
#print axioms ForShor.Lowering.Tree.wfM_repM
#print axioms ForShor.Lowering.Tree.sat_id
#print axioms ForShor.Lowering.Tree.conn_seq_list
#print axioms ForShor.Lowering.Tree.conn_seq_list_nonempty
#print axioms ForShor.Lowering.Tree.Refuted.wA_not_wf
#print axioms ForShor.Lowering.Tree.Refuted.peak_adj_unconditional
#print axioms ForShor.Lowering.Tree.Refuted.after_adj_unconditional
#print axioms ForShor.Lowering.Tree.Refuted.conn_seq_list_empty_base
#print axioms ForShor.Lowering.Tree.Refuted.conn_adj_full_unconditional
