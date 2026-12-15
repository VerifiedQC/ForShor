import ForShor.Extensions.HRSHybrid.ShaveCut
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.Extensions.HRSHybrid.ShaveFlagTemplates

/-!
# The ancilla-free HRS-PP-hybrid with approximate CT cuts, in ForShor's IR

* `shave_approx_ct(w, t)`: `Hybrid.approxCTWith (afMiddle L) t` — the leading-bit CT whose retained twiddle at
  each split is the AF product (`shave_unsigned`) of the two halves' top `min(half, t)` bits at angle
  `2 / 2^(min(l,t) + min(u,t))` (the shape of `Templates.approxQftTemplate` with the AF product);
* `leading_qft`, `classic_qft`: `.grow`'s templates verbatim (`Templates.leadingQftTemplate` / `classicQftTemplate`:
  ApproxQFT's direct-`CPhase` plans hold no workspace in either mode);
* `cutCoreTemplate a flag`: `Shave.coreTemplate` (or `coreFlagTemplate`) with each `shave_ct` call re-targeted by
  step and width to the declared slot: Step 1 → `t1`, Step 2 → `t2`, Step 5 → `t5`; Step 3 width `d+2` → `wide`,
  `d+1` → `carry`; Step 4 width `d+1` → `accum`, width `w` → `low` (the `a = −M` member `shave_ct_scaled` is never
  touched). Uncut slots keep `shave_ct`.

`docCut` / `treeDocCut`: the AF hybrid documents with that core; `cutDocumentJson` / `treeFullBoardJsonCut`: the
printed documents with the certificates of `Proofs/ShaveCut.lean`. Cells: `ShaveCutTests.lean`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace Shave

open IR

private def cv (s : String) : WExpr := .var s
private def cn (k : ℕ) : WExpr := .lit k
private def cpow2 (e : WExpr) : WExpr := .opaque "pow" [.lit 2, e]
private def chalf (w : WExpr) : WExpr := .div w (cn 2)
private def cupper (w : WExpr) : WExpr := .sub w (chalf w)

def approxAFName : String := "shave_approx_ct"

/-- `shave_approx_ct(w, t)` on `r`: `Hybrid.approxCTWith (Hybrid.AFProvider.afMiddle L) t`. -/
def approxAFTemplate : Template :=
  let r := RegExpr.var "r"
  let l := chalf (cv "w")
  let u := cupper (cv "w")
  let ml := WExpr.min l (cv "t")
  let mr := WExpr.min u (cv "t")
  let rec' (w' : WExpr) (half' : RegExpr) : Node := .call approxAFName [w', cv "t"] [] [half']
  { name := approxAFName, wParams := ["w", "t"], aParams := [], rParams := ["r"],
    body := ctBase r (ctSplit r (rec' u (rightHalf r))
      (unsigned none (.activeSlice r (.sub l ml) l) (.activeSlice r (.sub (cv "w") mr) (cv "w")) ml mr
        (.ratio (cn 2) (cpow2 (.add ml mr))))
      (rec' l (leftHalf r)))
    provenance := "Hybrid.approxCTWith (Hybrid.AFProvider.afMiddle L) t (built, not extracted)" }

/-- The slot call of a `work`/`data` transform under a cut. -/
def slotCall (c : Option _root_.Shor.HybridCut) (r : RegExpr) (w' : WExpr) : Node :=
  match c with
  | none => .call ctName [w'] [] [r]
  | some (.truncated t) => .call approxAFName [w', cn t] [] [r]
  | some (.leadingBit t) => .call leadingName [w', cn t] [] [r]
  | some (.classic m) => .call classicName [w', cn m] [] [r]

/-- The slot call of a comparator member under a cut. -/
def memberCall (c : Option ℕ) (r : RegExpr) (w' : WExpr) : Node :=
  match c with
  | none => .call ctName [w'] [] [r]
  | some t => .call approxAFName [w', cn t] [] [r]

/-- Rewrite every node `f` answers for (pre-order; the rewritten node is not re-entered). -/
partial def mapNode (f : Node → Option Node) (nd : Node) : Node :=
  match f nd with
  | some n' => n'
  | none =>
    match nd with
    | .seq b => .seq (b.map (mapNode f))
    | .adj b => .adj (mapNode f b)
    | .cond g a b => .cond g (mapNode f a) (mapNode f b)
    | .loop x lo hi b => .loop x lo hi (mapNode f b)
    | nd => nd

/-- Re-target the `shave_ct` calls of a subtree: `pick w'` gives the replacement of a call of width `w'`. -/
def retarget (pick : WExpr → RegExpr → Option Node) : Node → Node :=
  mapNode fun
    | .call nm [w'] [] [r] => if nm == ctName then pick w' r else none
    | _ => none

/-- The core body with the declared cuts. -/
def cutBody (a : _root_.Shor.HybridApproxCT) (body : Node) : Node :=
  let d1 := WExpr.add (cv "d") (cn 1)
  let d2 := WExpr.add (cv "d") (cn 2)
  match body with
  | .seq [s1, s2, s3, s4, s5] =>
    .seq [retarget (fun w' r => some (slotCall a.t1 r w')) s1,
      retarget (fun w' r => some (slotCall a.t2 r w')) s2,
      retarget (fun w' r => if w' == d2 then some (memberCall a.wide r w')
        else if w' == d1 then some (memberCall a.carry r w') else none) s3,
      retarget (fun w' r => if w' == d1 then some (memberCall a.accum r w')
        else if w' == cv "w" then some (memberCall a.low r w') else none) s4,
      retarget (fun w' r => some (slotCall a.t5 r w')) s5]
  | b => b

/-- `shave_hybrid_core` with the declared cuts (and the flag-carry Step 3 if `flag`). -/
def cutCoreTemplate (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Template :=
  let base := if flag then coreFlagTemplate else coreTemplate
  { base with
    body := cutBody a base.body
    provenance := s!"Hybrid.AFCut.afCutCoreFor L a {flag} = (afCutProvider L ctx a).{if flag then "coreForFlag" else "coreFor"} (built, not extracted; odd modulus)" }

/-- The AF hybrid templates with the cut core, plus the cut transforms. -/
def cutTemplates (a : _root_.Shor.HybridApproxCT) (flag : Bool) : List Template :=
  [approxAFTemplate, leadingQftTemplate, classicQftTemplate] ++
    templates.map fun t => if t.name == coreName then cutCoreTemplate a flag else t

/-- **The AF cut hybrid document of `P`.** -/
def docCut (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag measured : Bool) : Doc :=
  { doc P measured with templates := (AFSym.doc P).templates ++ cutTemplates a flag }

/-- **The AF cut hybrid document of a tree.** -/
def treeDocCut (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT) (flag measured : Bool) : Doc :=
  let base := AFSym.treeDoc P t
  { templates := (base.templates ++ cutTemplates a flag).map fun tm =>
      if AFSym.treeKeeps P tm.name then tm else { tm with body := AFSym.renameCalls AFSym.treeTarget tm.body }
    opaqueFns := base.opaqueFns ++ [("mod", 2), ("modpow", 3), ("step5Const", 2)]
    entry := if measured then roundName else shorName }

/-! ## Certificates and labels -/

def cutCertificateFor (tree measured : Bool) : String × String :=
  let pre := if tree then "afTreeCutHybrid" else "afCutHybrid"
  let args := if tree then "P t a flag, every policy, tree and declaration" else "P a flag, every policy and declaration"
  if measured then (s!"Shor.IR.HRSHybrid.ShaveCert.{pre}_measured",
    s!"proved (by hand): Shor.IR.HRSHybrid.ShaveCert.{pre}_measured : AFCutHybridMeasuredStmtL _ {args}; each round charged stepErr 1600 η + cutAllowanceRef")
  else (s!"Shor.IR.HRSHybrid.ShaveCert.{pre}_coherent_printed",
    s!"proved (by hand, at the printed circuit): Shor.IR.HRSHybrid.ShaveCert.{pre}_coherent_printed : AFCutHybridCoherentPrintedStmtL _ {args}; each exponent qubit charged stepErr 1600 η + cutAllowanceRef; odd N, Model.qs")

open Lean (Json toJson) in
def cutLabel (negm : NegationMethod) (tree measured : Bool) (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  let thm := if measured then
      (if tree then "Shor.IR.HRSHybrid.ShaveCert.afTreeCutHybrid_measured_peak2048"
        else "Shor.IR.HRSHybrid.ShaveCert.afCutHybrid_measured_peak2048")
    else (if tree then "Shor.IR.HRSHybrid.ShaveCert.afTreeCutHybrid_coherent_peak2048_printed"
      else "Shor.IR.HRSHybrid.ShaveCert.afCutHybrid_coherent_peak2048_printed")
  let status := s!"Lean-certified (by hand, the printed circuit: every AF transform, cut or not, walks at +0): {thm}"
  (AFSym.fullBoardLabel negm true measured rm scopedM).mergeObj (Json.mkObj [
    ("design", Json.str s!"HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFCut.afCutProvider), approximate CT cuts, {if tree then "tree lowerer (ofTreeShaved)" else "policy lowerer (ofPolicyShaved)"}, {if measured then "semiclassical" else "coherent"} readout"),
    ("theorem", Json.str thm), ("lean_qubits_status", Json.str status)])
    |>.mergeObj (if AFSym.measuredAncilla rm || scopedM then Json.mkObj [] else Json.mkObj [("qubits_status", Json.str status)])

open Lean (Json toJson) in
/-- The error ledger key: the per-round allowance in closed form (the consumer evaluates it at δ = 1e-2). -/
def cutLedgerJson (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Json :=
  Json.mkObj [("allowance", Json.str "Hybrid.AFCut.cutAllowanceW a flag d w"),
    ("formula", Json.str s!"cut(t1,w) + 2 cut(t2,d+1) + {if flag then 2 else 4} ct(d+2,wide) + 2 ct(d+1,carry) + 4 ct(d+1,accum) + 2 ct(w,low) + cut(t5,w); cut = ctBound (truncated, leading_bit) or truncBound (classic); per round, added to stepErr 1600 eta"),
    ("declaration", _root_.Shor.HybridApproxCT.json a)]

/-! ## The cut ledger at the board (`R:shave-hybrid`, δ = 1e-2) -/

/-- The board's hybrid at 2048: data width `d`, work width `w`, rounds (the exponent width; the consumer's `yW`,
`workW`, `xW`). `4,399 = d + w + 4` (P-AF9). -/
def ledgerD : ℕ := 2048
def ledgerW : ℕ := 2347
def ledgerRounds : ℕ := 4095

/-- The pool the cuts' ledger comes out of: `ROTATION_FRACTION · δ = 1/2 · 1e-2` (the consumer's). -/
def ledgerPool : ℚ := 1 / 2 * (1 / 100)

/-- The cuts' ledger over the run: `rounds · cutAllowanceW a flag d w`. -/
def cutLedger (a : _root_.Shor.HybridApproxCT) (flag : Bool) : ℚ :=
  ledgerRounds * Hybrid.AFCut.cutAllowanceW a flag ledgerD ledgerW

/-- **`R:shave-hybrid`, the ledger**: the cuts' ledger must be below the pool (strictly, as the consumer prices it). A
cut over the pool has no synthesis budget left, so the `.shave` executables refuse it before printing (rc 3), as the
consumer refuses it at pricing and `.grow`'s consumer does (`rest ≤ 0`). -/
def cutLedgerFits (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Bool := decide (cutLedger a flag < ledgerPool)

/-- The refusal message (`R:shave-hybrid`). -/
def cutLedgerRefusal (a : _root_.Shor.HybridApproxCT) (flag : Bool) : String :=
  let per := Hybrid.AFCut.cutAllowanceW a flag ledgerD ledgerW
  s!"submittedOverflow := .shave: the approximate-CT cut ledger {(cutLedger a flag).floor}+ (= {ledgerRounds} rounds x cutAllowanceW {per.num}/{per.den}) does not fit the pool 1/200 at delta 1e-2 (R:shave-hybrid, Shor.IR.HRSHybrid.Shave.cutLedgerFits): no synthesis budget is left. Use larger cutoffs, or remove the cuts."

/-- The refusal of a cell's cuts (the approximate-QFT driver's roles merged in), if any. -/
def cutRefusal? (ct : Option _root_.Shor.HybridApproxCT) (aqft : Option _root_.Shor.AqftDriver) (flag : Bool) :
    Option String :=
  (_root_.Shor.AqftDriver.mergeInto aqft (_root_.Shor.HybridApproxCT.canon ct)).bind fun a =>
    if cutLedgerFits a flag then none else some (cutLedgerRefusal a flag)

open Lean (Json toJson) in
/-- **The printed `.shave` document of the AF cut hybrid** (policy board). -/
def cutDocumentJson (P : ShorLoweringPolicy) (w : ℕ) (a : _root_.Shor.HybridApproxCT) (flag measured : Bool)
    (rm : RotationBackend) (scopedM : Bool := false) (ppRm : Option RotationBackend := none) : Json :=
  let cert := cutCertificateFor false measured
  (AFSym.fullBoardDocumentJson P [(w, w)] [(w, w)] true measured rm (some (docCut P a flag measured)) scopedM ppRm).mergeObj
    (Json.mkObj ([("certificate", Json.str cert.1), ("certificate_status", Json.str cert.2),
      ("qubit_label", cutLabel P.negation false measured rm scopedM),
      ("submitted_hybrid_approx_ct", _root_.Shor.HybridApproxCT.json a), ("cut_ledger", cutLedgerJson a flag)] ++
      (if flag then [("submitted_hybrid_step3", Json.str (_root_.Shor.HybridStep3.label .flagCarry))] else [])))

open Lean (Json toJson) in
/-- **The `full_board` key** of the tree's `.shave` document for the AF cut hybrid. -/
def treeFullBoardJsonCut (s : ShorTreeSubmission) (a : _root_.Shor.HybridApproxCT) (flag measured : Bool)
    (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  let cert := cutCertificateFor true measured
  Json.mkObj ([
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
    ("circuit", Json.str (if measured then "Shor.IR.HRSHybrid.ShaveCert.afCutMeasuredHybridL" else "Shor.IR.HRSHybrid.ShaveCert.afCutCoherentHybridL")),
    ("entry", Json.str (if measured then roundName else shorName)),
    ("submitted_hybrid_approx_ct", _root_.Shor.HybridApproxCT.json a), ("cut_ledger", cutLedgerJson a flag),
    ("certificate", Json.str cert.1), ("certificate_status", Json.str cert.2),
    ("qubit_label", cutLabel s.policy.negation true measured rm scopedM),
    ("shave_ir", IR.docJson (treeDocCut s.policy s.tree a flag measured))] ++
    (if flag then [("submitted_hybrid_step3", Json.str (_root_.Shor.HybridStep3.label .flagCarry))] else []))

end Shave
end HRSHybrid
end IR
end Shor
