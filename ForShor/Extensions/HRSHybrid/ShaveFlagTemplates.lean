import ForShor.Extensions.HRSHybrid.ShaveTreeTemplates
import ForShor.Emit.Reflect.AFFullDoc
import ForShor.ShorVerification.Framework.ComparatorChoice

/-!
# The ancilla-free HRS-PP-hybrid with the flag-carry Step 3, in ForShor's IR

`coreFlagTemplate` is `Shave.coreTemplate` (`ShaveTemplates.lean`, the AF provider's `coreFor`) with its Step 3
replaced by the flag-carry Step 3 of `Templates.coreTemplate`'s `step3F` (`Hybrid.Step3.step3FlagG`), every slot the
AF one: `shave_ct` at `flagWord = dataCarry ++ [flag]` (width d+2) around one phase gradient by `−N`, `shave_ct` at
`dataCarry` around the AF product `flag × dataCarry` at `+2N/2^(d+1)`, `X flag`. No CNOT, no Step-3 helper. Every
other step is `Shave.coreTemplate`'s, verbatim (the body is taken apart, not rebuilt).

`docFlag` / `treeDocFlag` are `Shave.doc` / `Shave.treeDoc` with that core (same template name, so the round and
Shor templates are unchanged). `flagDocumentJson` / `treeFullBoardJsonFlag` are the printed documents: the
`.shave` full-board document (`AFSym.fullBoardDocumentJson`) with the flag core, its certificates
(`Proofs/ShaveFlag.lean`) and its label (4,399 measured / 8,495 coherent, the same figures as the borrowed-helper
hybrid: `coreFlag_peak_eq_core_peak`), and `submitted_hybrid_step3: flag_carry`.

Checked against `(afProvider L ctx).coreForFlag` and the hybrid's whole circuits by evaluation
(`ShaveFlagTests.lean`).
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace Shave

open IR

private def v (s : String) : WExpr := .var s
private def n (k : ℕ) : WExpr := .lit k
private def pow2 (e : WExpr) : WExpr := .opaque "pow" [.lit 2, e]
private def op (name : String) (regs : List RegExpr) (nats : List WExpr := [])
    (angle : Option AExpr := none) : Node :=
  .op name regs nats angle []

/-- **The flag-carry Step 3 over the AF provider** (`SiteProvider.stage3Flag (afProvider L)`). -/
def step3FlagNode : Node :=
  let d := v "d"
  let N := v "N"
  let flagQ := RegExpr.qubit (.var "flag") (n 0)
  let D := RegExpr.activeSlice (.grow (.var "data") (n 1)) (n 0) (.add d (n 1))
  let flagWord := RegExpr.grow (.ext D flagQ) (n 1)
  let fam (r : RegExpr) (w' : WExpr) : Node := .call ctName [w'] [] [r]
  let FwF := fam flagWord (.add d (n 2))
  let Fd := fam D (.add d (n 1))
  let p3F := unsigned none (.var "flag") D (n 1) (.add d (n 1)) (.ratio (.mul (n 2) N) (pow2 (.add d (n 1))))
  Node.seq [.seq [FwF, .call gradientName [.add d (n 2), N] [] [flagWord], .adj FwF],
    .seq [Fd, p3F, .adj Fd], op "X" [flagQ]]

/-- `shave_hybrid_core` with the flag-carry Step 3: `(afProvider L ctx).coreForFlag ctx`, odd modulus. -/
def coreFlagTemplate : Template :=
  let body := match coreTemplate.body with
    | .seq [s1, s2, _, s4, s5] => Node.seq [s1, s2, step3FlagNode, s4, s5]
    | b => b
  { coreTemplate with
    body := body
    provenance := "Hybrid.SiteProvider.coreForFlag (Hybrid.AFProvider.afProvider L) (built, not extracted; odd modulus; flag-carry Step 3)" }

/-- The AF hybrid templates with the flag core in place of the core. -/
def flagTemplates : List Template :=
  templates.map fun t => if t.name == coreName then coreFlagTemplate else t

/-- **The AF flag hybrid document of `P`.** -/
def docFlag (P : ShorLoweringPolicy) (measured : Bool) : Doc :=
  { doc P measured with templates := (AFSym.doc P).templates ++ flagTemplates }

/-- **The AF flag hybrid document of a tree** (`treeDoc` with the flag core). -/
def treeDocFlag (P : ShorLoweringPolicy) (t : ShorLoweringTree) (measured : Bool) : Doc :=
  let base := AFSym.treeDoc P t
  { templates := (base.templates ++ flagTemplates).map fun tm =>
      if AFSym.treeKeeps P tm.name then tm else { tm with body := AFSym.renameCalls AFSym.treeTarget tm.body }
    opaqueFns := base.opaqueFns ++ [("mod", 2), ("modpow", 3), ("step5Const", 2)]
    entry := if measured then roundName else shorName }

/-! ## Certificates and labels -/

/-- The certificate of the printed AF flag hybrid (policy lowerer, or the tree's), and its status. -/
def flagCertificateFor (tree measured : Bool) : String × String :=
  let pre := if tree then "afTreeFlagHybrid" else "afFlagHybrid"
  let stmt := if tree then "AFTreeFlagHybrid" else "AFFlagHybrid"
  let args := if tree then "P t, every policy and tree" else "P, every policy"
  if measured then (s!"Shor.IR.HRSHybrid.ShaveCert.{pre}_measured_correct",
    s!"proved (by hand: P-AF13 ported to SiteProvider.coreForFlag): Shor.IR.HRSHybrid.ShaveCert.{pre}_measured_correct : {stmt}MeasuredCorrectStmt {args}")
  else (s!"Shor.IR.HRSHybrid.ShaveCert.{pre}_coherent_correct_printed",
    s!"proved (by hand: P-AF13 ported to SiteProvider.coreForFlag, at the printed circuit): Shor.IR.HRSHybrid.ShaveCert.{pre}_coherent_correct_printed : {stmt}CoherentCorrectPrintedStmt {args}; odd N, the hybrid's model semantics (Model.qs)")

open Lean (Json toJson) in
/-- The AF flag hybrid's label: `fullBoardLabel`'s figures (the flag core peaks where the core does) with the flag
theorems. -/
def flagLabel (negm : NegationMethod) (tree measured : Bool) (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  let lw := if tree then "tree lowerer (ofTreeShaved)" else "policy lowerer (ofPolicyShaved)"
  let thm := if measured then
      (if tree then "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagHybrid_measured_peak2048"
        else "Shor.IR.HRSHybrid.ShaveCert.afFlagHybrid_measured_peak2048")
    else (if tree then "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagHybrid_coherent_peak2048_printed"
      else "Shor.IR.HRSHybrid.ShaveCert.afFlagHybrid_coherent_peak2048_printed")
  let status := if measured then s!"Lean-certified (by hand, the printed measured circuit): {thm}"
    else s!"Lean-certified (by hand: P-AF14 ported to SiteProvider.coreForFlag, the printed circuit): {thm}, odd N"
  (AFSym.fullBoardLabel negm true measured rm scopedM).mergeObj (Json.mkObj [
    ("design", Json.str s!"HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFProvider.afProvider), flag-carry Step 3 (SiteProvider.coreForFlag), {lw}, {if measured then "semiclassical" else "coherent"} readout"),
    ("theorem", Json.str thm),
    ("lean_qubits_status", Json.str status)])
    |>.mergeObj (if AFSym.measuredAncilla rm || scopedM then Json.mkObj [] else Json.mkObj [("qubits_status", Json.str status)])

open Lean (Json toJson) in
/-- **The printed `.shave` document of the AF flag hybrid** (policy board, `forshor_policy_submission`). -/
def flagDocumentJson (P : ShorLoweringPolicy) (w : ℕ) (measured : Bool) (rm : RotationBackend)
    (scopedM : Bool := false) (ppRm : Option RotationBackend := none) : Json :=
  let cert := flagCertificateFor false measured
  (AFSym.fullBoardDocumentJson P [(w, w)] [(w, w)] true measured rm (some (docFlag P measured)) scopedM ppRm).mergeObj
    (Json.mkObj [("certificate", Json.str cert.1), ("certificate_status", Json.str cert.2),
      ("qubit_label", flagLabel P.negation false measured rm scopedM),
      ("submitted_hybrid_step3", Json.str (_root_.Shor.HybridStep3.label .flagCarry))])

open Lean (Json toJson) in
/-- **The `full_board` key** of the tree's `.shave` document for the AF flag hybrid. -/
def treeFullBoardJsonFlag (s : ShorTreeSubmission) (measured : Bool) (rm : RotationBackend) (scopedM : Bool := false) :
    Json :=
  let cert := flagCertificateFor true measured
  Json.mkObj [
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
    ("circuit", Json.str (if measured then "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagMeasuredHybrid"
      else "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagCoherentHybrid")),
    ("entry", Json.str (if measured then roundName else shorName)),
    ("submitted_hybrid_step3", Json.str (_root_.Shor.HybridStep3.label .flagCarry)),
    ("certificate", Json.str cert.1),
    ("certificate_status", Json.str cert.2),
    ("qubit_label", flagLabel s.policy.negation true measured rm scopedM),
    ("shave_ir", IR.docJson (treeDocFlag s.policy s.tree measured))]

end Shave
end HRSHybrid
end IR
end Shor
