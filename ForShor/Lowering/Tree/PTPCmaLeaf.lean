import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The three-operand `cma` leaf (`node_sound_ptp_cma_leaf`)

The catalytic (`cma`) leaf form at three operands. The catalyst is restored on all
inputs, which is the overlay's interface obligation `OverlaySpec`
(`Connector/Statements.lean:243`): the contract keeps the body's live sets and adds
exactly one ledger item, the per-shape error of the catalytic step.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The catalytic row and workspace laws, as parameters named after the Rust
functions `cma_rows` and `cma_leaf_need`. -/
structure CmaRows where
  cmaRows : ℕ → ℕ → ℕ → ℕ
  cmaLeafNeed : ℕ → ℕ → ℕ → ℕ := fun x y z => 3 * max x (max y z) + 1186
  mono : ∀ x y z x' y' z', x ≤ x' → y ≤ y' → z ≤ z' →
    cmaRows x y z ≤ cmaRows x' y' z'

/-- What the generic leaf-form provider delivers at the three-operand `cma` form. -/
structure CmaLeafFormSound (E : CostEnv) (C : CmaRows) (σ : KScope) (f : Form)
    (wx wy wz : ℕ) (body c : CoreContract) : Prop where
  overlay : OverlaySpec E σ f body c
  restored : c.outLive = c.inLive
  toffoli_eq : c.toffoli = body.toffoli + C.cmaRows wx wy wz
  peak_eq : c.peak c.inLive = C.cmaLeafNeed wx wy wz

set_option linter.unusedVariables false in
/-- **`node_sound_ptp_cma_leaf`.** For every width in range, the three-operand
`cma` leaf lowers to the catalytic step over the PTP leaf, the catalyst is
restored, its row cost is `cma_rows` at the three operand widths, its peak is
`cma_leaf_need`, and the receipt carries the one error item of the step. -/
theorem node_sound_ptp_cma_leaf
    (E : CostEnv) (C : CmaRows) (σ : KScope) (f : Form)
    (n : ℕ) (hn : inRange n)
    (x y z : ExtReg) (wx wy wz : ℕ)
    (hwx : x.width = wx) (hwy : y.width = wy) (hwz : z.width = wz)
    (hfit : wx ≤ n ∧ wy ≤ n ∧ wz ≤ n)
    (body c : CoreContract) (R : Receipt)
    (hbody : Honours E body)
    (hform : CmaLeafFormSound E C σ f wx wy wz body c)
    (hlive : c.inLive =
      regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active)
    (hclean : c.clean = true)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      c.outLive = c.inLive ∧
      R.toffoli = body.toffoli + C.cmaRows wx wy wz ∧
      R.peakQubits = C.cmaLeafNeed wx wy wz ∧
      (∃ item : ErrorItem, R.errorItems = body.err ++ [item]) := by
  refine ⟨hform.overlay.honours,
    ⟨hform.overlay.honours, hclean, hform.restored⟩,
    hform.restored,
    hR.toffoli_eq.symm.trans hform.toffoli_eq,
    hR.peak_eq.symm.trans hform.peak_eq, ?_⟩
  obtain ⟨item, hitem⟩ := hform.overlay.one_item
  exact ⟨item, hR.err_eq.symm.trans hitem⟩

end ForShor.Lowering.Tree
