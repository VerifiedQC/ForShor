import Lean.Data.Json

/-! # The overflow mode of the phase products

One declaration, `submittedOverflow : Shor.OverflowMode`, chooses how the recursive phase products
handle the overflow of their Toom-Cook evaluations:

* `grow`: today's lowering. Every recursive level grows its limb slots into clean reserve qubits
  (`PhaseProductLowerer.ofPolicy`, `ofTree`). It is the default and the same submission as omitting
  the declaration.
* `shave`: the ancilla-free lowering (`Implementation/AF`). Every overflow bit is consumed in place
  by taps against the other operand, with a borrowed carry, so a phase product touches only its
  operands' own qubits (`PhaseProductLowerer.ofPolicyShaved`, `ofTreeShaved`, `ofForestShaved`).

The same selector serves the PhaseProduct, full order-finding and PhaseTripleProduct boards. Like
`submittedPhaseLeaf`, the mode is a typed declaration, not a field of the submission structure (a
field would break the positional constructors that `Submission/PolicyTests.lean` pins). Which
combinations are admitted, and the certificates of the `shave` lowering, are separate
(`Submission/PolicyCheck.lean`, milestone M5). -/

namespace Shor

/-- How the recursive phase products handle their evaluations' overflow. -/
inductive OverflowMode where
  | grow
  | shave
  deriving BEq, DecidableEq, Repr

namespace OverflowMode

/-- The declaration's name inside a submission's namespace. The one place it is spelled. -/
def declaration : Lean.Name := `submittedOverflow

/-- The document key the mode is printed under. -/
def jsonKey : String := "submitted_overflow"

/-- The default mode, which omitting the declaration chooses. -/
def defaultMode : OverflowMode := .grow

/-- The printed label, `none` for the default. -/
def label? : OverflowMode → Option String
  | .grow => none
  | .shave => some "shave"

/-- The document, with the mode declared unless it is the default, so a submission that omits the
declaration or declares `.grow` prints exactly the document it printed before. -/
def attest (mode : OverflowMode) (out : Lean.Json) : Lean.Json :=
  match mode.label? with
  | none => out
  | some label => out.mergeObj (Lean.Json.mkObj [(jsonKey, Lean.Json.str label)])

theorem attest_grow (out : Lean.Json) : attest .grow out = out := rfl

end OverflowMode

end Shor
