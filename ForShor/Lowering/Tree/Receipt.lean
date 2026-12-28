import ForShor.Lowering.Tree

/-!
# Receipts and the compatibility predicates the connectors require

A **receipt** is the cost row the binary prints for one node: exact `tExact`, the
Toffoli and AND counts, the peak qubits and the error-item list. `MatchesReceipt`
says a `CoreContract` claims exactly those numbers; `Honours` (`Contract.lean`)
then says the claimed numbers are the real cost of the claimed construction.
Together they are parts (i) and (ii) of the per-subroutine validator obligation.

`TreeNodeReady` and `CtrlReady` are part (iii): the `NodeContract` fields the
connector lemmas of `Connector/Statements.lean` require of a node that plugs into
`conn_tree_node` (and `conn_seq`, which needs the same chaining) or `conn_ctrl`.

Nothing here prices anything: every field is an equality against a receipt or a
library walk.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- One cost row of the binary's receipt for a node. -/
structure Receipt where
  tExact : ℚ := 0
  toffoli : ℕ := 0
  andCount : ℕ := 0
  peakQubits : ℕ := 0
  errorItems : List ErrorItem := []
  deriving DecidableEq, Repr, Inhabited

/-- **Part (ii), the shape.** The contract's cost fields are exactly the receipt's
row. With `Honours` beside it, the receipt's numbers are the exact cost of the
exact construction. -/
structure MatchesReceipt (c : CoreContract) (R : Receipt) : Prop where
  tExact_eq : c.tExact = R.tExact
  toffoli_eq : c.toffoli = R.toffoli
  and_eq : c.andCount = R.andCount
  peak_eq : c.peak c.inLive = R.peakQubits
  err_eq : c.err = R.errorItems

/-- **Part (iii) for `conn_tree_node` and `conn_seq`.** A node that chains with its
siblings: it honours its own contract, returns its workspace clean, and leaves the
live set it was entered with (so the chaining hypothesis
`c.outLive = d.inLive` of `conn_tree_node` is met by the children in any order the
walk builds them). -/
structure TreeNodeReady (E : CostEnv) (c : CoreContract) : Prop where
  honours : Honours E c
  clean : c.clean = true
  returns : c.outLive = c.inLive

/-- **Part (iii) for `conn_ctrl`.** The node offers a controlled form that meets
`CtrlSpec` at some control qubit — the hypothesis `conn_ctrl` consumes. -/
def CtrlReady (E : CostEnv) (c : NodeContract) : Prop :=
  ∃ cc, c.ctrl? = some cc ∧ ∃ q, CtrlSpec E q c.toCoreContract cc

/-- A `TreeNodeReady` node satisfies the chaining relation `conn_tree_node` takes. -/
theorem TreeNodeReady.chain {E : CostEnv} {c : CoreContract} (h : TreeNodeReady E c) :
    c.outLive = c.inLive := h.returns

/-- `CtrlReady` is what `conn_ctrl_refuses_measured` is stated against. -/
theorem CtrlReady.spec {E : CostEnv} {c : NodeContract} (h : CtrlReady E c) :
    ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc := by
  obtain ⟨cc, hcc, q, hq⟩ := h
  intro d hd
  rw [hcc] at hd
  simp only [Option.mem_def, Option.some.injEq] at hd
  exact ⟨q, hd ▸ hq⟩

/-- Non-vacuity of the shapes at the worked identity node of `Node/Template.lean`:
the identity contract is `TreeNodeReady`, and its receipt row is all zeros. -/
theorem treeNodeReady_idContract (E : CostEnv) (ctx : Ctx) :
    TreeNodeReady E (idContract E ctx).toCoreContract :=
  { honours := honours_idContract E ctx
    clean := rfl
    returns := rfl }

end ForShor.Lowering.Tree
