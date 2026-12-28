import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The three-operand `cma` leaf (`node_sound_ptp_cma_leaf`)

The catalytic (`cma`) leaf form at three operands. The catalyst is restored on all
inputs, which is the overlay's interface obligation `OverlaySpec`
(`Connector/Statements.lean:243`): the contract keeps the body's live sets and adds
exactly one ledger item, the per-shape error of the catalytic step.

The three-operand row cost is not yet fixed by the Rust side: it is a
**parameter** named after the Rust function `cma_rows`, with the laws the lift
must satisfy, never an axiom.

Compatibility: an instance of the generic `node_sound_leafForm_cma` at three
operands (no second cma law), plugged in through `conn_tree_node` and `conn_seq`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The catalytic row law, as a parameter named after the Rust function
`cma_rows`. -/
structure CmaRows where
  cmaRows : ℕ → ℕ → ℕ → ℕ
  /-- A row is charged per operand bit, so the law is monotone. -/
  mono : ∀ x y z x' y' z', x ≤ x' → y ≤ y' → z ≤ z' →
    cmaRows x y z ≤ cmaRows x' y' z'

/-- What the generic leaf-form provider delivers at the `cma` form. -/
structure CmaLeafFormSound (E : CostEnv) (σ : KScope) (f : Form)
    (body c : CoreContract) : Prop where
  -- discharged by `node_sound_leafForm_cma` once it lands
  overlay : OverlaySpec E σ f body c
  /-- The catalyst is restored: the step returns the live set it was entered with. -/
  restored : c.outLive = c.inLive

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_ptp_cma_leaf`.** For every width in range, the three-operand
`cma` leaf lowers to the catalytic step over the PTP leaf, the catalyst is
restored, its row cost is `cma_rows` at the three operand widths, and the receipt
carries exactly the one error item of the step (`form: "cma"`). -/
theorem node_sound_ptp_cma_leaf
    (E : CostEnv) (C : CmaRows) (σ : KScope) (f : Form)
    (n : ℕ) (hn : inRange n)
    (x y z : ExtReg) (wx wy wz : ℕ)
    (hwx : x.width = wx) (hwy : y.width = wy) (hwz : z.width = wz)
    (hfit : wx ≤ n ∧ wy ≤ n ∧ wz ≤ n)
    (body c : CoreContract) (R : Receipt)
    (hbody : Honours E body)
    (hform : CmaLeafFormSound E σ f body c)
    (hlive : c.inLive =
      regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active)
    (hclean : c.clean = true)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      c.outLive = c.inLive ∧
      R.toffoli = body.toffoli + C.cmaRows wx wy wz ∧
      (∃ item : ErrorItem, R.errorItems = body.err ++ [item]) := by
  sorry

end ForShor.Lowering.Tree
