import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.Structural
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The PhaseTripleProduct lowering tree (`node_sound_ptp_tree`)

The PhaseTripleProduct counterpart of `Shor.ShorLoweringTree`
(`Framework/Policy.lean:423`): a tree that chooses a band per call, whose nodes
have one child per checkpoint of the band's table — `Shor.PTP.pointCount k = 3k - 2`
of them (`Implementation/PhaseTripleProduct/Statement.lean:160`), against
`2k - 1` on the PhaseProduct side.

`node_sound_ptp_tree` is an **instance**, not a second tree law: the children are
`node_sound_ptp` leaves and the fold is `conn_tree_node`, whose peak law is
`max (children) (own) + (dx + dz)` and whose ledger is the children's items then
the node's (`Connector/Structural.lean:625`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The PhaseTripleProduct lowering tree. `bands` continues as the policy says;
a `node` names a band and carries one child per checkpoint of its table. -/
inductive PTPLoweringTree where
  | leaf : PTPLoweringTree
  | bands : PTPLoweringTree
  | node (band arity : ℕ) (children : Fin arity → PTPLoweringTree) : PTPLoweringTree

namespace PTPLoweringTree

/-- The band's table, if the policy has that band. -/
def tableAt (P : Shor.PTP.PTPPolicy) (i : ℕ) : Option Shor.PTP.PTPTable :=
  (P.bands[i]?).map Shor.PTP.PTPBand.table

/-- **Well-formedness**: every node names an existing band and has
`pointCount k = 3k - 2` children for a table of arity `k`. -/
def wellFormed (P : Shor.PTP.PTPPolicy) : PTPLoweringTree → Bool
  | leaf => true
  | bands => true
  | node band arity children =>
      (match tableAt P band with
        | some T => decide (arity = Shor.PTP.pointCount T.k)
        | none => false) &&
      (List.finRange arity).all fun i => (children i).wellFormed P

/-- Number of `node`s. -/
def nodes : PTPLoweringTree → ℕ
  | leaf => 0
  | bands => 0
  | node _ arity children => 1 + ((List.finRange arity).map fun i => (children i).nodes).sum

/-- A well-formed node has `3k - 2` children. -/
theorem arity_of_wellFormed {P : Shor.PTP.PTPPolicy} {band arity : ℕ}
    {children : Fin arity → PTPLoweringTree} {T : Shor.PTP.PTPTable}
    (hT : tableAt P band = some T)
    (h : wellFormed P (node band arity children) = true) :
    arity = 3 * T.k - 2 := by
  simp only [wellFormed, hT, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end PTPLoweringTree

set_option linter.unusedVariables false in
/-- **`node_sound_ptp_tree`.** For every width in range and every well-formed tree,
the tree's contract is the `conn_tree_node` fold of its children's and its own: the
construction is the children then the node's own block, the peak is
`max (children) (own) + (dx + dz)`, the ledger is the children's items then the
node's, and the counts add. It is proved directly from `conn_tree_node`. -/
theorem node_sound_ptp_tree
    (E : CostEnv) (Pt : Shor.PTP.PTPPolicy) (n : ℕ) (hn : inRange n)
    (tr : PTPLoweringTree) (hwf : PTPLoweringTree.wellFormed Pt tr = true)
    (own : CoreContract) (cs : List CoreContract) (B : Finset ℕ) (dx dz : ℕ)
    (hB : B.card = dx + dz)
    (hchain : List.IsChain (fun a b : CoreContract => a.outLive = b.inLive) (cs ++ [own]))
    (hdis : Disjoint B (nodeEntry cs own ∪
      MLowGate.reach (.seq (denOfChildren cs) own.den)))
    (hown : Honours E own) (hcs : ∀ d ∈ cs, Honours E d)
    (c : CoreContract) (R : Receipt)
    (hc : Honours E c)
    (hclean : c.clean = true)
    (hden : c.den = .seq (denOfChildren cs) own.den)
    (hlive : c.inLive = nodeEntry cs own ∪ B)
    (herr : c.err = (cs.map (·.err)).flatten ++ own.err)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = own.toffoli + (cs.map (·.toffoli)).sum ∧
      R.tExact = own.tExact + (cs.map (·.tExact)).sum ∧
      R.peakQubits =
        max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) ∧
      R.errorItems = (cs.map (·.err)).flatten ++ own.err := by
  have htree := conn_tree_node own cs B dx dz hB c.inLive hlive hchain hdis hown hcs
  have hcsat : Sat E c.inLive c.cost (.seq (denOfChildren cs) own.den) := hden ▸ hc.cost_exact
  have htof : c.toffoli = own.toffoli + (cs.map (·.toffoli)).sum := by
    have h1 := hcsat.toffoli_eq
    have h2 := htree.toffoli_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  have htex : c.tExact = own.tExact + (cs.map (·.tExact)).sum := by
    have h1 := hcsat.texact_eq
    have h2 := htree.texact_eq
    simp only [CoreContract.cost] at h1 h2
    rw [htof] at h1
    exact h1.trans h2.symm
  have hpk : c.peak c.inLive =
      max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) := by
    have h1 := hcsat.peak_eq
    have h2 := htree.peak_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  exact ⟨hc, ⟨hc, hclean, hc.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans htof,
    hR.tExact_eq.symm.trans htex,
    hR.peak_eq.symm.trans hpk,
    hR.err_eq.symm.trans herr⟩

end ForShor.Lowering.Tree
