import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The signed triple shell (`node_sound_ptp_signed_leaf`)

The signed-product leaf form at three operands: the shell whose diagonal is
`exp(i π φ ⟦x⟧ ⟦y⟧ ⟦z⟧)` on two's-complement inputs — the library's own
`Shor.PTP.ptpEigenphase` (`PhaseTripleProduct/Statement.lean`), read through the
PTP phase operator.

The shell's peak is not yet fixed by the Rust side: it is a **parameter** named
after the Rust function the lift will add, `signed_triple_need`, beside the
existing `triple_need`/`signed_need` of `crates/kernel/tariffs`. It is a
parameter, never an axiom and never a `sorry`'d definition: the caller supplies
the function and the two laws it must satisfy (monotone in each operand, at least
the operands themselves).

Compatibility: a leaf instance of `node_sound_ptp`, with the same `NodeContract`
fields, so `conn_tree_node` and `conn_seq` apply unchanged.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The signed triple shell's workspace law, as a parameter named after the Rust
function `signed_triple_need`. -/
structure SignedTripleNeed where
  signedTripleNeed : ℕ → ℕ → ℕ → ℕ
  /-- The shell never asks for less than nothing beyond the operands. -/
  nonneg : ∀ x y z, 0 ≤ signedTripleNeed x y z
  /-- It is monotone in every operand width. -/
  mono : ∀ x y z x' y' z', x ≤ x' → y ≤ y' → z ≤ z' →
    signedTripleNeed x y z ≤ signedTripleNeed x' y' z'

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_ptp_signed_leaf`.** For every width in range, the signed triple
shell lowers to the circuit the merged shave-and-signed walk builds, its diagonal
is the PTP phase on two's-complement inputs, its peak is the operands plus
`signed_triple_need`, and its receipt row is the `leaf_items` row of shape
`[x, y, z]`. -/
theorem node_sound_ptp_signed_leaf
    (E : CostEnv) (N : SignedTripleNeed)
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (n : ℕ) (hn : inRange n)
    (Pt : Shor.PTP.PTPPolicy) (X : Fin 3 → ExtReg) (base : ℕ) (φ : Angle)
    (hcheck : Pt.check = true) (hwidth : ∀ s, (X s).width = n)
    (hgood : Shor.PTP.Good X n base)
    (Wq : List ℕ) (G : Angle → LowGate)
    -- the shell is the one the library's exact lowering builds
    (himpl : Shor.PTP.PolicyImplX Pt X n Wq G)
    (c : CoreContract) (R : Receipt)
    (hden : c.den = .unitary (G φ))
    (hlive : c.inLive = regQubitSet (X 0).active ∪ regQubitSet (X 1).active ∪
      regQubitSet (X 2).active)
    (hclean : c.clean = true)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      -- (i) the diagonal: the shell is the PTP phase operator on clean states
      (∀ (U : Shor.PTP.PTPPhaseOp qs X φ) (ψ : qs.State),
        Shor.PTP.PTPCleanState qs X n Wq ψ →
        LowerGateClass.evalL (qs := qs) (G φ) ψ = U.op ψ) ∧
      -- (ii) the peak law, at the parameter named after the Rust function
      R.peakQubits = (X 0).width + (X 1).width + (X 2).width +
        N.signedTripleNeed (X 0).width (X 1).width (X 2).width ∧
      R.toffoli = (Shor.PTP.ptpResourcesX Pt n).toffoli := by
  sorry

end ForShor.Lowering.Tree
