import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.ShorVerification.Submission.OptIn
import ForShor.ShorVerification.Submission.BoardCheck
import ForShor.ShorVerification.Implementation.AF.Plan
import ForShor.ShorVerification.Submission.Audit

/-!
# The overflow mode's rules (`submittedOverflow := .shave`)

The declaration rules are in `ShaveRuleCore.lean` (imported here; split out in round 7 so the
PhaseTripleProduct check can use them without the board). The opt-in rules of the ancilla-free (shaved) lowering, as plain `Bool`s with the tactics that decide
each in the kernel and refuse with its message (BUILD_SCOPE §3.7, C §1.3–1.4). They are in their own
module, as `PTPLeafRule.lean` is, so that the rules of the other selectors (`OptIn.lean`) and their
closure stay as they were. Every rule holds at the default `.grow` (`*_default`, `*_of_legacy`), so a
submission that declares no overflow mode is decided exactly as before.

| Rule | Refusal | Status |
|---|---|---|
| `shaveSelectiveKick` | `R:shave-selective-kick` | refused by name: `selectiveKick` re-implements the arithmetic shell the shaved lowering rewrites |
| `shavePrimitive` | `R:shave-primitive` | PP, tree, full boards: every primitive (lane K); PTP: `shavePrimitivePTP` (Ross–Selinger and `catalyticB2` in kick form, lane B; `adaptiveB3` refused by name) |
| `shaveLeaf` | `R:shave-leaf` | the offered leaf forms (`rotations`, `uniform`, `cma`); any other (upstream's `signedProduct`) refused |

`negation := .scratch` and `slicedAdd` are admitted beside `.shave` and canonicalised to the default in
the printed document (BUILD_SCOPE §3.7 H4/H5); they need no rule here.

**The board clause** (C §4.4). `Shor.Board.shaveTableCheck T`: every point row of `T` is in the form
the shaved node lowers (a `±1` destination entry, `AF.planRow`). `Shor.Board.shaveObligation P`: every
band's table passes it, and at two `boardWidth`-bit operands the root of `P`'s ancilla-free plan is a
shaved node (`AF.shavedAt`; not the naive leaf). It is decided by the kernel beside `board_check`, as a
cross-check of the policy's shaveability; the grow obligations still apply.
-/

namespace Shor.ShaveRule

/-- `R:leaf-design` on the two full boards. W1 takes AF-B2r on exactly the five declared
quotient profiles. Test the declaration before applying the leaf: a step override is part of
the profile, including the fallback on Step 2. The independent leaf and readout rules still apply. -/
def leafAttestableOn : OverflowMode → FullRunDesign → PhaseLeaf → Bool
  | .grow => OptIn.leafAttestable
  | .shave => fun d l => OptIn.leafAttestable d l ||
      (l.isCma && OptIn.leafMaxLeafBits l && shaveQuotient d)

theorem leafAttestableOn_grow : leafAttestableOn .grow = OptIn.leafAttestable := rfl

#assert_axioms _root_.Shor.ShaveRule.leafAttestableOn_grow

open Lean Elab Term in
/-- Keep the exact upstream theorem type for grow templates, not just a definitionally equal
one. For a variable mode (the generated menu) and for shave, use the full rule. -/
elab "leaf_attestable_for% " mode:term:max : term => do
  let m ← elabTermEnsuringType mode (Lean.mkConst ``Shor.OverflowMode)
  let rule := mkApp (Lean.mkConst ``Shor.ShaveRule.leafAttestableOn) m
  let legacy := Lean.mkConst ``Shor.OptIn.leafAttestable
  return if ← Meta.isDefEq rule legacy then legacy else rule

end Shor.ShaveRule

namespace Shor.Board

/-- Every point row of `T` is one the shaved node lowers: it has a `±1` destination entry. -/
def shaveTableCheck (T : ToomCookTable) : Bool :=
  T.pts.all fun pt => (_root_.Shor.AF.planRow (_root_.Shor.AF.row T.k pt) (_root_.Shor.AF.limbFlags T.k true)).isSome

/-- **The board's AF clause.** Every band's table passes `shaveTableCheck`, and at two
`boardWidth`-bit operands the root of the ancilla-free plan is a shaved node. -/
def shaveObligation (P : ShorLoweringPolicy) : Bool :=
  P.bands.all (fun b => shaveTableCheck b.table) && _root_.Shor.AF.shavedAt P boardWidth boardWidth

end Shor.Board

open Lean Elab Tactic in
elab "shave_board_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave needs every band's table to have a ±1 entry in every point row and the policy's ancilla-free plan to shave at the board width (R:shave-table, Shor.Board.shaveObligation). Check the points of every band and that a band covers the board width."
