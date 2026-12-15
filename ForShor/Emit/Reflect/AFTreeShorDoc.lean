import ForShor.Emit.Reflect.AFShorDoc
import ForShor.Emit.Reflect.AFFullDoc

/-!
# The ancilla-free full board of a tree submission (`full_board` of `forshor.shave-tree/v1`)

The J5 circuits (`ReferenceAF.circuitOf (ready_treeShaved P t 1 inst m)`, `ReferenceAF.j5TreeSemiclassical P t`,
`Submission/ShaveJ5Tree.lean`) lowered through the tree lowerer `ofTreeShaved P t`. `treeFullDoc P t` is the tree's
`shave_ir` (`treeDoc P t`) with `shave_shor` and `shave_readout_round`. Every phase product the board makes (the
order finding's sites, the square+strip sites' children, the QFTs' twiddle products) calls the tree's entries
`shave_tree` / `shave_ctree`. The policy's dispatchers `shave_product` / `shave_cproduct`, their band bodies and tap
blocks are called only by the tree's `bands` subtrees and by their own recursion (`treeTarget`).

Cells: `Emit/Tests/ShaveTreeShor.lean` (gate by gate against the J5 tree circuits; the policy's J5 circuit as a
negative control).
-/

namespace Shor
namespace AFSym

open IR

/-- The phase-product calls of the board, routed to the tree. -/
def treeTarget : String → String
  | "shave_product" => "shave_tree"
  | "shave_cproduct" => "shave_ctree"
  | s => s

/-- Every `call` target of a node renamed by `f`. -/
partial def renameCalls (f : String → String) : Node → Node
  | .op n r w a fl => .op n r w a fl
  | .seq b => .seq (b.map (renameCalls f))
  | .adj b => .adj (renameCalls f b)
  | .cond g t e => .cond g (renameCalls f t) (renameCalls f e)
  | .call tm w a r => .call (f tm) w a r
  | .loop v lo hi b => .loop v lo hi (renameCalls f b)

/-- The templates that stay on the policy's dispatcher: the dispatchers, the band bodies and tap blocks, the tree's
node templates. -/
def treeKeeps (P : ShorLoweringPolicy) (name : String) : Bool :=
  name == "shave_product" || name == "shave_cproduct" || name.startsWith "shave_tree" ||
    name.startsWith "shave_ctree" || (bandTemplates P).any (·.name == name)

/-- **The tree's full-board `shave_ir`** (entry `shave_shor`; `shave_readout_round` for the semiclassical readout). -/
def treeFullDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Doc :=
  let base := treeDoc P t
  { templates := (base.templates ++ [shaveShorTemplate, shaveReadoutRoundTemplate]).map fun tm =>
      if treeKeeps P tm.name then tm else { tm with body := renameCalls treeTarget tm.body }
    opaqueFns := (fullDoc P).opaqueFns
    entry := "shave_shor" }

open Lean (Json toJson) in
/-- The certificate of the tree's printed J5 circuit, and its status (`Submission/Proofs/ShaveJ5Tree.lean`). -/
def treeCertificateFor (semiclassical : Bool) : String × String :=
  if semiclassical then
    ("Shor.PhaseProductLowerer.ReferenceAF.j5Tree_semiclassical_correct",
      "proved (P-AF12, ported to ofTreeShaved): Shor.PhaseProductLowerer.ReferenceAF.j5Tree_semiclassical_correct : J5TreeSemiclassicalCorrectStmt P t, every policy and tree, every QSemantics")
  else ("Shor.PhaseProductLowerer.ReferenceAF.j5Tree_coherent_correct",
      "proved (P-AF12, ported to ofTreeShaved): Shor.PhaseProductLowerer.ReferenceAF.j5Tree_coherent_correct : J5TreeCoherentCorrectStmt P t, every policy and tree, every QSemantics")

open Lean (Json toJson) in
/-- The J5 label through the tree lowerer: `fullBoardLabel`'s figures (the peak theorems have the same form) with the
tree theorems. -/
def treeFullBoardLabel (negm : NegationMethod) (semiclassical : Bool) (rm : RotationBackend) (scopedM : Bool := false) :
    Json :=
  (fullBoardLabel negm false semiclassical rm scopedM).mergeObj (Json.mkObj [
    ("design", Json.str (if semiclassical
      then "scratch comparator, upstream reference layout (padding reserves allocated, never live), square+strip sites, tree lowerer (ofTreeShaved), semiclassical readout"
      else "scratch comparator, ancilla-free reference layout, square+strip sites, tree lowerer (ofTreeShaved), coherent readout")),
    ("theorem", Json.str (if semiclassical then "Shor.PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical_peak2048"
      else "Shor.PhaseProductLowerer.ReferenceAF.j5TreeCoherentPeak2048"))])

open Lean (Json toJson) in
/-- **The `full_board` key** of the tree's `.shave` document (scratch comparator; `d?` replaces the `shave_ir`, e.g. by
`AFSym.treeBandFullDoc` for banded QFT families). The HRS-PP-hybrid comparator's is
`HRSHybrid.Shave.fullBoardJson` (it needs the hybrid's templates, so the core executable does not print it). -/
def treeFullBoardJson (s : ShorTreeSubmission) (hybrid semiclassical : Bool) (rm : RotationBackend)
    (scopedM : Bool := false) (d? : Option Doc := none) : Json :=
  if hybrid then
    Json.mkObj [("refused", Json.str "the ancilla-free HRS-PP-hybrid tree document is printed by forshor_tree_policy_submission (HRSHybrid.Shave.fullBoardJson; it needs the hybrid's templates)")]
  else
    let cert := treeCertificateFor semiclassical
    Json.mkObj [
      ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
      ("circuit", Json.str (if semiclassical then "Shor.PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical"
        else "Shor.PhaseProductLowerer.ReferenceAF.circuitOf (ready_treeShaved P t 1 inst m)")),
      ("entry", Json.str (if semiclassical then "shave_readout_round" else "shave_shor")),
      ("certificate", Json.str cert.1),
      ("certificate_status", Json.str cert.2),
      ("qubit_label", treeFullBoardLabel s.policy.negation semiclassical rm scopedM),
      ("shave_ir", IR.docJson (d?.getD (treeFullDoc s.policy s.tree)))]

end AFSym
end Shor
