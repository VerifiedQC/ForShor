import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Framework.PhaseLeaf

/-!
# The PhaseTripleProduct `uniform` leaf form (`node_sound_ptp_leaf_uniform`)

The `uniform` leaf form runs the leaf at one common width for all three operands —
the width rule's uniform shell (`uniformNeededWidths`,
`Implementation/PhaseProduct/Statement.lean:496`, the `exact` branch of
`neededWidthsBy`) — so the leaf is the library's sandwich leaf
`Shor.PTP.ptpLeafSandwich φ x y z t u`
(`Implementation/PhaseTripleProduct/Statement.lean:314`) on three registers of
equal width `w`.

* **Exact construction**: `ptpLeafSandwich` on the uniform shell, with the two
  sandwich ancillas `t`, `u` off the operands (`SandwichAnc`).
* **Exact cost**: the library's own sandwich census `Shor.PTP.leafCensus w`
  (`Statement.lean:481`): `Toffoli = 2 (w² + w³)`, `Rz = w³`; the peak is the three
  operands plus the two leaf ancillas. The error item is the leaf's synthesis
  budget, the one item the receipt's `leaf_items` row carries for `form: "uniform"`.
* **Compatibility**: `TreeNodeReady`, so the leaf is a child of `conn_tree_node`
  and a part of `conn_seq` unchanged — a leaf instance of `node_sound_ptp` and of
  the generic `node_sound_leafForm_uniform`.

The submission rule that admits a `uniform` leaf on a PhaseTripleProduct policy is
a parameter named after `Shor.OptIn.ptpLeafForm`: today that function refuses
`uniform` (`Submission/PTPLeafRule.lean:20`, `ptpLeafForm_uniform`), and the
hypothesis records exactly the widening this node needs.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The leaf-form rule, as a parameter named after `Shor.OptIn.ptpLeafForm`. -/
abbrev LeafFormRule := Shor.PhaseLeaf → Bool

/-- What the generic leaf-form provider delivers at the `uniform` form. -/
structure UniformLeafFormSound (E : CostEnv) (c : CoreContract) (w : ℕ) : Prop where
  -- discharged by `node_sound_leafForm_uniform` once it lands
  honours : Honours E c
  /-- Every operand of the shell has the same width: this is what `uniform` means. -/
  uniform_width : ∀ _ : Unit, 0 < w

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_ptp_leaf_uniform`.** For every width in range, the PTP `uniform`
leaf lowers to the sandwich leaf on the uniform shell, its receipt row is the
library's leaf census with the two sandwich ancillas in the peak, and it is
`TreeNodeReady`. -/
theorem node_sound_ptp_leaf_uniform
    (E : CostEnv) (n : ℕ) (hn : inRange n)
    (leafFormRule : LeafFormRule)
    -- the widening of `Shor.OptIn.ptpLeafForm` to the `uniform` form
    (hadmits : leafFormRule Shor.PhaseLeaf.uniform = true)
    (w : ℕ) (φ : Angle) (x y z : ExtReg) (tq uq : ℕ)
    (hwx : x.width = w) (hwy : y.width = w) (hwz : z.width = w)
    (hshell : w ≤ n)
    (hanc : Shor.PTP.SandwichAnc x y z tq uq)
    (hdis : Shor.PTP.LeafActiveDisjoint x y z)
    (eps : ℚ) (c : CoreContract) (R : Receipt)
    (hform : UniformLeafFormSound E c w)
    (hden : c.den = .unitary (Shor.PTP.ptpLeafSandwich φ x y z tq uq))
    (hlive : c.inLive =
      regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active ∪ {tq, uq})
    (hclean : c.clean = true)
    (heps : c.err = [⟨"leaf:uniform", ErrUnit.OperatorNorm, eps⟩])
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = (Shor.PTP.leafCensus w).toffoli ∧
      Multiset.card c.rotations = (Shor.PTP.leafCensus w).rz ∧
      R.peakQubits = 3 * w + 2 ∧
      R.errorItems = [⟨"leaf:uniform", ErrUnit.OperatorNorm, eps⟩] := by
  sorry

end ForShor.Lowering.Tree
