import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.AFRecords
import ForShor.Emit.Reflect.AFFullDoc
import ForShor.ShorVerification.Implementation.AF.Proofs.Tree
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The `bands` key and the tree record: agreement cells

* Points are spelled as the checker parses them (`shave_law.parse_point`), and read back to themselves.
* The printed `bands` key, read back the checker's way, is `bandsOf (ofPolicyShaved P)`: the bands the lowerer lowers
  with, widest first (the order the `shave_ir`'s `coeff` offsets use). The full-board document carries it.
* The tree document's `raw` is the record the `.grow` tree document prints (`TreeDoc.jRaw`), read back as JSON; its
  preorder is the lowered tree's; the document's `shave_ir` is unchanged.
* Negative controls: another policy prints other bands; a point the checker refuses is not read.
-/

namespace Shor.Emit.Tests.ShaveRecords

open Shor Lean Operations PolicySubmission.Policies

#guard [Point.int 0, .int (-2), .int 1, .frac 0, .frac 2, .frac (-4)].map AFSym.pointString ==
  ["0", "-2", "1", "inf", "1/2", "-1/4"]
#guard [Point.int 0, .int (-2), .int 1, .int 7, .frac 0, .frac 2, .frac (-4), .frac 1, .frac (-1)].all fun p =>
  AFSym.parsePoint (AFSym.pointString p) == some p
#guard AFSym.parsePoint "2/3" == none && AFSym.parsePoint "x" == none

def pols : List ShorLoweringPolicy := [AfPp2048.policy.policy, smallPolicy]

-- the printed bands are the lowerer's, widest first
#guard pols.all fun P =>
  AFSym.parseBands (AFSym.bandsJson P) == some (AFSym.bandsOf (PhaseProductLowerer.ofPolicyShaved P))
#guard pols.all fun P =>
  let th := (AFSym.bandsOf (PhaseProductLowerer.ofPolicyShaved P)).map (·.1)
  th.zip th.tail |>.all fun p => p.1 > p.2
#guard AFSym.parseBands (AFSym.bandsJson AfPp2048.policy.policy) ==
  some [(1025, 4, [.int 0, .frac 0, .int 1, .int (-1), .int 2, .frac 2, .frac (-2)]),
        (74, 3, [.int 0, .frac 0, .int 1, .int (-1), .frac 2]), (44, 2, [.int 0, .frac 0, .int 1])]
-- negative control
#guard AFSym.bandsJson AfPp2048.policy.policy != AFSym.bandsJson smallPolicy

-- the full-board document carries it
#guard pols.all fun P =>
  ((AFSym.fullBoardDocumentJson P [(6, 6)] [(6, 6)]).getObjVal? "bands").toOption == some (AFSym.bandsJson P)

/-! ## The tree record -/

def tr : ShorLoweringTree := .node 1 5 ![.leaf, .bands, .node 2 3 ![.leaf, .leaf, .bands], .leaf, .leaf]

def sTree : ShorTreeSubmission := ⟨AfPp2048.policy, tr, by decide⟩

def sBands : ShorTreeSubmission := ShorTreeSubmission.ofPolicy AfPp2048.policy

def subs : List ShorTreeSubmission := [sTree, sBands]

-- the record is the `.grow` tree document's, as JSON
#guard subs.all fun s =>
  match Json.parse (TreeDoc.jRaw (TreeDoc.raw s)) with
  | .ok j => j == AFSym.treeRecordJson s
  | .error _ => false
#guard (TreeDoc.raw sTree).tree == [2, 1, 5, 0, 1, 2, 2, 3, 0, 0, 1, 0, 0] && (TreeDoc.raw sBands).tree == [1]

-- the document prints it beside an unchanged `shave_ir`
#guard subs.all fun s =>
  let d := AFSym.treeDocumentJsonWithRecord s
  (d.getObjVal? "raw").toOption == some (AFSym.treeRecordJson s) &&
    (d.getObjVal? "bands").toOption == some (AFSym.bandsJson s.policy) &&
    (d.getObjVal? "shave_ir").toOption == ((AFSym.treeDocumentJson s.policy s.tree "c").getObjVal? "shave_ir").toOption &&
    (d.getObjValAs? String "schema").toOption == some "forshor.shave-tree/v1"
-- the tree document's certificate is its printed product's (lens A A-01), not the balanced reference program's
#guard subs.all fun s => [false, true].all fun mf =>
  let d := AFSym.treeDocumentJsonWithRecord s (AFSym.mfm mf)
  (d.getObjValAs? String "certificate").toOption == some "Shor.AF.treePlan_ready" &&
    (d.getObjValAs? String "certificate_status").toOption == some AFSym.treeProductCertificate.2 &&
    (d.getObjVal? "pp_qubit_label").toOption == some (AFSym.productLabel true (AFSym.mfm mf))
#guard ((AFSym.productLabel true .rossSelinger).getObjValAs? ℕ "qubits").toOption == some 4096 &&
  ((AFSym.productLabel true .mixedFallback).getObjValAs? ℕ "qubits").toOption == some 4097 &&
  ((AFSym.productLabel true .rossSelinger).getObjValAs? String "theorem").toOption ==
    some "Shor.PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits"
open Lean Elab Command in
run_cmd do
  for n in ["Shor.AF.treePlan_ready", "Shor.PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits"] do
    unless (← getEnv).contains n.toName do throwError s!"printed name {n} is not a declaration"
-- the record's keys are the checker's (`intake_v2.shave_tree_document`: `bands`, `tree`)
#guard ["bands", "tree", "exact_widths", "scratch_negation"].all fun k =>
  ((AFSym.treeRecordJson sTree).getObjVal? k).isOk
-- negative control: another tree, another record
#guard AFSym.treeRecordJson sTree != AFSym.treeRecordJson sBands

example : (TreeDoc.raw sTree).tree = TreeDoc.rawTree sTree.tree := (AFSym.treeRecord_binds sTree).1

end Shor.Emit.Tests.ShaveRecords
