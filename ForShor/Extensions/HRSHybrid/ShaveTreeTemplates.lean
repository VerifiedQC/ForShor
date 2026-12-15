import ForShor.Extensions.HRSHybrid.ShaveTemplates
import ForShor.Emit.Reflect.AFTreeShorDoc

/-!
# The ancilla-free HRS-PP-hybrid document of a tree submission

`treeDoc P t measured`: the tree's `shave_ir` (`AFSym.treeDoc P t`) plus the AF hybrid templates
(`ShaveTemplates.lean`), with every phase product the hybrid and the board make (the hybrid's unsigned sites,
the CT and scaled-CT products, the QFTs' twiddles, the square+strip children) routed to the tree's entries
`shave_tree` / `shave_ctree` (`AFSym.renameCalls AFSym.treeTarget`). The policy's dispatchers and band
bodies are left as they are: only the tree's `bands` subtrees call them (`AFSym.treeKeeps`). It prints the
circuits of `ShaveTreeHybrid.lean` (cells: `ShaveTreeTests.lean`). `fullBoardJson` is the tree document's
`full_board` key for the hybrid comparator.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace Shave

open IR

/-- **The AF hybrid document of a tree** (entry `shave_shor_hybrid`, or `shave_hybrid_round` when measured). -/
def treeDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (measured : Bool) : Doc :=
  let base := AFSym.treeDoc P t
  { templates := (base.templates ++ templates).map fun tm =>
      if AFSym.treeKeeps P tm.name then tm else { tm with body := AFSym.renameCalls AFSym.treeTarget tm.body }
    opaqueFns := base.opaqueFns ++ [("mod", 2), ("modpow", 3), ("step5Const", 2)]
    entry := if measured then roundName else shorName }

open Lean (Json toJson) in
/-- The certificate of the tree's printed AF hybrid, and its status. -/
def treeCertificateFor (measured : Bool) : String × String :=
  if measured then ("Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_correct",
    "proved (P-AF13, ported to ofTreeShaved): Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_correct : AFTreeHybridMeasuredCorrectStmt P t, every policy and tree; odd N, the hybrid's model semantics (Model.qs)")
  else ("Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_correct_printed",
    "proved (P-AF13, ported to ofTreeShaved, at the printed circuit): Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_correct_printed : AFTreeHybridCoherentCorrectPrintedStmt P t, every policy and tree; odd N, the hybrid's model semantics (Model.qs)")

open Lean (Json toJson) in
/-- The AF hybrid label through the tree lowerer: `fullBoardLabel`'s figures with the tree theorems. -/
def treeLabel (negm : NegationMethod) (measured : Bool) (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  let status := if measured
    then "Lean-certified (the printed measured circuit): Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_peak2048 : AFTreeHybridMeasuredPeak2048Stmt P t, every policy and tree"
    else "Lean-certified (P-AF14, ported to ofTreeShaved, the printed circuit): Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_peak2048_printed : AFTreeHybridCoherentPeak2048PrintedStmt P t, every policy and tree, odd N"
  (AFSym.fullBoardLabel negm true measured rm scopedM).mergeObj (Json.mkObj [
    ("design", Json.str (if measured
      then "HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFProvider.afProvider), tree lowerer (ofTreeShaved), semiclassical readout"
      else "HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFProvider.afProvider), tree lowerer (ofTreeShaved), coherent readout")),
    ("theorem", Json.str (if measured then "Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_peak2048"
      else "Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_peak2048_printed")),
    ("lean_qubits_status", Json.str status)])
    |>.mergeObj (if AFSym.measuredAncilla rm || scopedM then Json.mkObj [] else Json.mkObj [("qubits_status", Json.str status)])

open Lean (Json toJson) in
/-- **The `full_board` key** of the tree's `.shave` document for the HRS-PP-hybrid comparator. -/
def fullBoardJson (s : ShorTreeSubmission) (measured : Bool) (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  let cert := treeCertificateFor measured
  Json.mkObj [
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
    ("circuit", Json.str (if measured then "Shor.IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid"
      else "Shor.IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid")),
    ("entry", Json.str (if measured then roundName else shorName)),
    ("certificate", Json.str cert.1),
    ("certificate_status", Json.str cert.2),
    ("qubit_label", treeLabel s.policy.negation measured rm scopedM),
    ("shave_ir", IR.docJson (treeDoc s.policy s.tree measured))]

end Shave
end HRSHybrid
end IR
end Shor
