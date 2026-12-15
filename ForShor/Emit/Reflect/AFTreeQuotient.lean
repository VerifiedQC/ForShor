import ForShor.Emit.Reflect.AFQuotient
import ForShor.Emit.Reflect.AFTreeShorDoc

/-!
# The quotient-stream `.shave` document of a tree submission (lane Q)

`.grow` admits the quotient-stream profiles on the tree board. The Lean tree checks apply the same `OptIn` rules, and
`TreePolicyMainShared.attestTreeFullRun` prints the profile. `.shave` therefore takes them on the tree board too: this
is the tree's `full_board` for a quotient-stream profile.

`treeQuotientDoc P t` is `quotientDoc P` routed through the tree, as `treeFullDoc` routes J5's document. Every phase
product of the round (Steps 1, 2, 5, the QFT twiddles, the square+strip sites' children) calls `shave_tree` /
`shave_ctree`, and the W1 templates make no phase product. The tree's quotient round is therefore J5's tree round
(`treeFullDoc`'s `shave_readout_round`) with Steps 3–4 the W1 templates.

Cells: `Emit/Tests/ShaveTreeQuotient.lean`.
-/

namespace Shor
namespace AFSym
namespace Quotient

open IR

/-- **The tree's quotient-stream `shave_ir`** (entry `shave_quotient_readout_round`; no `shave_shor`). -/
def treeQuotientDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Doc :=
  { templates := ((treeDoc P t).templates ++ roundT?.toList ++ templates).map fun tm =>
      if treeKeeps P tm.name then tm else { tm with body := renameCalls treeTarget tm.body }
    opaqueFns := (fullDoc P).opaqueFns
    entry := "shave_quotient_readout_round" }

open Lean (Json toJson) in
/-- The tree's `full_board` key for a quotient-stream profile (semiclassical readout only). -/
def treeQuotientFullBoardJson (s : ShorTreeSubmission) (rm : RotationBackend) (scopedM : Bool := false)
    (d? : Option Doc := none) : Json :=
  let cert := ("Shor.AF.Quotient.quotientTreeSemiclassicalCorrect",
    "certified: Shor.AF.Quotient.quotientTreeSemiclassicalCorrect : QuotientTreeSemiclassicalCorrectStmt P t (P-Q4, through ofTreeShaved P t; Steps 3 and 4 by P-Q2, their support by P-Q3), every policy and tree, odd N, every QSemantics")
  Json.mkObj [
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
    ("circuit", Json.str "the quotient-stream multiplier (W1) through the tree lowerer: J5's Steps 1, 2, 5 (ofTreeShaved P t) with Steps 3-4 = AF.Quotient.step3 / step4, semiclassical readout"),
    ("entry", Json.str "shave_quotient_readout_round"),
    ("certificate", Json.str cert.1),
    ("certificate_status", Json.str cert.2),
    ("qubit_label", (fullBoardLabel s.policy.negation false true rm scopedM true).mergeObj (Json.mkObj [
      ("design", Json.str "quotient-stream multiplier (W1: dirty-borrowed Steps 3 and 4, no scratch register), square+strip sites, tree lowerer (ofTreeShaved), semiclassical readout"),
      ("lean_qubits_status", Json.str "Lean-certified: Shor.AF.Quotient.quotientTreePeak2048 : QuotientTreePeak2048Stmt P t (P-Q4), every policy and tree, every 2048-bit odd N"),
      ("theorem", Json.str "Shor.AF.Quotient.quotientTreePeak2048")])),
    ("shave_ir", IR.docJson (d?.getD (treeQuotientDoc s.policy s.tree)))]

end Quotient
end AFSym
end Shor
