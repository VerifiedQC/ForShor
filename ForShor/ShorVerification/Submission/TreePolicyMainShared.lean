import ForShor.ShorVerification.Submission.TreePolicyCheck
import ForShor.ShorVerification.Submission.TreeDocument
import ForShor.Emit.Reflect.AFSymbolic
import ForShor.Emit.Reflect.AFRecords
import ForShor.Emit.Reflect.AFTreeShorDoc
import ForShor.Emit.Reflect.AFLeafCharge
import ForShor.Emit.Reflect.AFTreeQuotient
import ForShor.Emit.Reflect.AFQuotientKick
import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFKickBoardDoc

/-!
# Print the document of a tree submission

`TreePolicyMain.lean` runs `treePolicyMainFull`. `TreePolicyMainCore.lean` runs the shared path below
without the hybrid extension. The core routes the hybrid and, under `.shave`, J5 drivers and banded QFTs
to `forshor_tree_policy_submission` (exit 2, routing diagnostic on stderr, no document).

Run after `TreePolicyCheck.lean` has built. Arguments are operand widths to
price at. A width written `p64` is also priced by walking the real plan, and
`m32` also from the built circuit, as cross-checks of the recurrence.

    lake exe forshor_tree_policy_submission 2048 p64 m24

Evaluation only. The checker binds the printed `raw` field to the submitted
object by a kernel proof in a generated audit module.

The document also carries the submission's design selections, in the keys a
policy submission's export uses: `submitted_readout` (always), and, when
declared, `submitted_full_run`, `submitted_primitive`, `submitted_comparator`,
`submitted_hybrid_approx_ct`, `submitted_scaled_catalytic_route`,
`submitted_hybrid_step3`, `submitted_aqft_driver` and `submitted_phase_leaf` (`submittedPhaseLeaf := .uniform` prints the
`submitted_primitive` object of `.catalyticB2` instead). They are the declarations `TreePolicyCheck.lean`
resolved and decided by the same rules as a policy's (`Submission/OptIn.lean`),
attested by the same functions, so a consumer reads a tree's selections exactly
as it reads a policy's. With `submittedComparator := .hrsPPHybrid` the document
also carries the `hybrid` block: the 2048-bit census and pools of the HRS hybrid
on the tree's own reserve function and reference layout (`HRSHybrid.lowererExtension` at
`PhaseProductLowerer.ofTree`), for every tree, a palette that mixes band tables and recursive nodes
included. Its `lowerer` record names the hybrid's theorems, stated for any `PhaseProductLowerer`, as read
at the tree (`ofTreeFacts`, `ofTree_angleFree`), the approximate-QFT driver's among them when the
submission declares one.
-/

open Lean (Json)
open Shor Shor.TreeDoc

def parseWidth (arg : String) : Option (ℕ × ℕ) :=
  if arg.startsWith "m" then (arg.drop 1).toNat?.map fun n => (n, 2)
  else if arg.startsWith "p" then (arg.drop 1).toNat?.map fun n => (n, 1)
  else arg.toNat?.map fun n => (n, 0)

/-- `PolicyMain.lean`'s `attestFullRun`, the same rule: `reference` adds no key; a qualified selection
names its `profile`; an unqualified one carries its `design` body (on the coherent readout an
exponent-only design carries `FullRunDesign.coherentBody?`; beside a leaf that names the steps an explicit
Ross–Selinger step is kept, `FullRunDesign.bodyBesideLeaf?`). -/
def attestTreeFullRun (fullRun : _root_.Shor.FullRunDesign) (doc : Json)
    (readout : _root_.Shor.SubmissionReadout) (besideLeaf : Bool := false) : Json :=
  let sel (k : String) (v : Json) := doc.mergeObj (Json.mkObj [("submitted_full_run", Json.mkObj [
    ("schema", Json.str "forshor.full-run-selection/v1"), (k, v)])])
  let body := (if besideLeaf then fullRun.bodyBesideLeaf? else fullRun.body?)
    <|> (if readout == .coherent then fullRun.coherentBody? <|> fullRun.coherentSynthesisBody? <|> fullRun.coherentWideBody? else none)
  match fullRun.compiledSelection?, fullRun.label?, body with
  | some _, some profile, _ => sel "profile" (Json.str profile)
  | some _, none, some body => sel "design" body
  | _, _, _ => doc

/-- **The values a tree template resolves to** (`TreePolicyCheck.lean`'s `resolved*`), as one record;
`TreeCell.shipped` is the template's own (what the shipped executables run). -/
structure TreeCell where
  policy : ShorTreeSubmission := TreePolicySubmission.policy
  readout : _root_.Shor.SubmissionReadout := _root_.TreePolicySubmission.resolvedDesign.readout
  overflow : _root_.Shor.OverflowMode := _root_.TreePolicySubmission.resolvedOverflow
  primitive : _root_.Shor.PrimitiveSynthesis := _root_.TreePolicySubmission.resolvedPrimitive
  leaf : _root_.Shor.PhaseLeaf := _root_.TreePolicySubmission.resolvedPhaseLeaf
  fullRun : _root_.Shor.FullRunDesign := _root_.TreePolicySubmission.resolvedFullRun
  comparator : _root_.Shor.ComparatorChoice := _root_.TreePolicySubmission.resolvedComparator
  approxCT : Option _root_.Shor.HybridApproxCT := _root_.TreePolicySubmission.resolvedHybridApproxCT
  route : _root_.Shor.ScaledCatalyticRoute := _root_.TreePolicySubmission.resolvedScaledCatalyticRoute
  step3 : _root_.Shor.HybridStep3 := _root_.TreePolicySubmission.resolvedHybridStep3
  aqft : Option _root_.Shor.AqftDriver := _root_.TreePolicySubmission.resolvedAqftDriver

/-- The template's own values. -/
def TreeCell.shipped : TreeCell := {}

/-- The design selections of the tree submission, as the keys they add to its document. -/
def attestSelectionsWith (c : TreeCell) : Json :=
  let saved := c.readout
  let doc := Json.mkObj [("submitted_readout", Json.str saved.label)]
  _root_.Shor.AqftDriver.attest c.aqft
  (_root_.Shor.HybridStep3.attest c.step3
    (_root_.Shor.ScaledCatalyticRoute.attest c.route
      (_root_.Shor.HybridApproxCT.attest c.approxCT
        (_root_.Shor.ComparatorChoice.attest c.comparator
          (_root_.Shor.PhaseLeaf.attestWith c.leaf
            c.primitive .pp
            (attestTreeFullRun c.fullRun doc saved
              (_root_.Shor.PhaseLeaf.keepsRossSelingerSteps c.primitive
                c.leaf)))))))

/-- `attestSelectionsWith` at the template's own values. -/
def attestSelections : Json := attestSelectionsWith TreeCell.shipped

/-- What `board_tables` (`TreePolicyCheck.lean`) kernel-checked, for every palette (dyadic or not);
`point_rule` records whether every point is `0`, `∞`, `±2^e`, `±1/2^e`. -/
def boardTables (s : ShorTreeSubmission) : Json :=
    Json.mkObj [("board_tables", Json.mkObj [
      ("point_rule", Json.str (_root_.Shor.Board.pointRuleLabel s.policy)),
      ("theorem", Json.str "TreePolicySubmission.board_tables"),
      ("statement", Json.str "Shor.Board.tableObligation (Shor.ShorTreeSubmission.policy TreePolicySubmission.policy) = true"),
      ("checks", Json.str
        "every band's table passes STO's per-table contract without validPoint? \
         (Shor.Board.tableObligation_iff, Shor.Board.tableCheckGeneral_iff_framework), by decide +kernel")])]

/-- `document` with the keys of `extra` appended, in `jObject`'s format. The printed document is
left byte for byte as `document` prints it up to its closing brace. -/
def withKeys (doc : String) (extra : Json) : String :=
  match extra.getObj? with
  | .ok kvs =>
      let fields := kvs.toList.map fun (k, v) => "\"" ++ k ++ "\": " ++ v.compress
      if fields.isEmpty || !doc.endsWith "}" then doc
      else (doc.dropEnd 1).toString ++ ", " ++ ", ".intercalate fields ++ "}"
  | .error _ => doc

/-- What the hybrid contributes to `treePolicyMain`: `HRSHybrid.lowererExtension` (`Extensions/HRSHybrid/Block.lean`) at
the tree's own lowerer. Given the tree submission, the approximate-CT declaration with the approximate-QFT driver's
roles merged in (`AqftDriver.mergeInto`), the Step 3 selection, whether the readout is measured and whether an
approximate-QFT driver is declared, it is the block to merge or the reason the hybrid tier refused. `none` is the
executable that does not carry the hybrid. -/
abbrev TreeHybridExt : Type :=
  ShorTreeSubmission → Option _root_.Shor.HybridApproxCT → _root_.Shor.HybridStep3 → Bool → Bool →
    Except String Json

/-- The kick blocks of a `.shave` tree document (lane K, `KickDoc.attestKick` through the tree). -/
def TreeCell.attestKick (c : TreeCell) (doc : Json) : Json :=
  -- COMPAT #24: a declared B route on the tree hybrid's kick block (declaration-only, as at `.grow`)
  _root_.Shor.AF.KickDoc.attestRoute c.route <|
  -- the kick-form quotient board's figures (lane Q): `full_board.qubit_label` and the kick block's W, g, m* and Q
  _root_.Shor.AF.Quotient.Kick.attest c.policy.bands.policy c.policy.tree true c.primitive c.leaf c.fullRun
    (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun) (_root_.Shor.AFSym.scopedMeasured c.fullRun) <|
  _root_.Shor.AF.KickBoardDoc.attestKick c.policy.bands.policy c.policy.tree "tree"
    ((if c.comparator == .hrsPPHybrid then "tree-hybrid-"
      else if c.fullRun.multiplier == .quotientStream then "tree-quotient-" else "tree-j5-") ++ c.readout.label)
    c.primitive c.leaf c.fullRun doc
    (plainHybrid := c.step3 == .borrowedHelper && (_root_.Shor.HybridApproxCT.canon c.approxCT).isNone &&
      (_root_.Shor.AqftDriver.canon c.aqft).isNone) (aqft := c.aqft)
    (cuts := (_root_.Shor.HybridApproxCT.canon c.approxCT).isSome) (approxCT := c.approxCT)
    (flag := c.step3 == .flagCarry) (routeA := c.route == .inPlaceMultiply)

/-- Upstream #101 beside `.shave`: under the signed-product leaf, the tree document's labels count its clean qubits
(`AFSym.LeafCharge.chargeTreeDoc`), read from `d`, the full board's printed `shave_ir`. -/
def TreeCell.leafCharged (c : TreeCell) (d : _root_.Shor.IR.Doc) (doc : Json) : Json :=
  if c.leaf.isSignedProduct then
    _root_.Shor.AFSym.LeafCharge.chargeTreeDoc c.policy.policy c.policy.tree d (c.comparator == .hrsPPHybrid)
      (c.readout == .semiclassical) doc
  else doc

/-- **The tree's `.shave` document** with the full board `fullBoard`: the tree's `shave_ir` with its record, product
certificate and PhaseProduct label (`treeDocumentJsonWithRecord`, the leaf's method), the `full_board` key, the
selections (`attestSelectionsWith`), the kick blocks (`attestKick`, lane K) and `board_tables` (`boardTables`, the
record `TreePolicySubmission.board_tables` kernel-checked, as the `.grow` document prints it: the submissions publish
path reads it as the palette's evidence). -/
def treeShaveDocWith (c : TreeCell) (fullBoard : Json) : Json :=
  ((((_root_.Shor.AFSym.treeDocumentJsonWithRecord c.policy (_root_.Shor.AFSym.leafMethod c.leaf)).mergeObj
    (Json.mkObj [("full_board", fullBoard)])).mergeObj (attestSelectionsWith c)) |> c.attestKick).mergeObj
    (boardTables c.policy)

/-- The tree's `.shave` document with the scratch comparator's J5 full board (the core executable's). -/
def treeShaveDoc (c : TreeCell) : Json :=
  let rm := _root_.Shor.AFSym.synthesisOf c.leaf c.fullRun
  let sc := _root_.Shor.AFSym.scopedMeasured c.fullRun
  -- COMPAT #12 (lane Q): a quotient-stream profile's tree board is the quotient-stream document through the tree
  if c.fullRun.multiplier == .quotientStream then
    c.leafCharged (_root_.Shor.AFSym.Quotient.treeQuotientDoc c.policy.policy c.policy.tree) <|
      treeShaveDocWith c (_root_.Shor.AFSym.Quotient.treeQuotientFullBoardJson c.policy rm sc)
  else
    c.leafCharged (_root_.Shor.AFSym.treeFullDoc c.policy.policy c.policy.tree) <|
      treeShaveDocWith c (_root_.Shor.AFSym.treeFullBoardJson c.policy (c.comparator == .hrsPPHybrid)
        (c.readout == .semiclassical) rm sc)

def treePolicyMainWith (c : TreeCell) (ext? : Option TreeHybridExt) (args : List String) : IO UInt32 := do
  let s := c.policy
  -- the ancilla-free lowering prints its own document (`forshor.shave-tree/v1`, `Reflect/AFSymbolic.lean`):
  -- one symbolic template per tree node and flavour over the policy's band bodies, with the tree record (`raw`) and
  -- `bands` (`Reflect/AFRecords.lean`), and the J5 full board through the tree lowerer (`full_board`,
  -- `Reflect/AFTreeShorDoc.lean`); its build-time check
  -- and certificate are `TreePolicySubmission.shave_*` and `orderFinding_correct_*_shave`
  if c.overflow == .shave then
    -- the AF hybrid's tree document needs the hybrid's templates: `forshor_tree_policy_submission` (`TreePolicyMain.lean`)
    -- prints it before reaching here, so only the core executable gets here with the hybrid
    if c.comparator == .hrsPPHybrid then
      IO.eprintln "forshor_tree_policy_submission_core: the ancilla-free HRS-PP-hybrid tree document is printed by forshor_tree_policy_submission (it needs the hybrid's templates)"
      return 2
    -- Only treeShaveDriverDoc prints the driver's IR and checks its ledger.
    if (_root_.Shor.AqftDriver.canon c.aqft).isSome then
      IO.eprintln "forshor_tree_policy_submission_core: the ancilla-free J5 tree document with the approximate-QFT driver is printed by forshor_tree_policy_submission (it needs ApproxQFT's bound)"
      return 2
    -- approximate Ross–Selinger families: the banded document needs ApproxQFT's bound (`forshor_tree_policy_submission`)
    if !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then
      IO.eprintln "forshor_tree_policy_submission_core: the ancilla-free tree document with approximate Ross-Selinger QFT families (the banded AF QFT) is printed by forshor_tree_policy_submission (it needs ApproxQFT's bound)"
      return 2
    if let some msg := _root_.Shor.AF.Quotient.Kick.refusal? c.policy.bands.policy c.policy.tree c.primitive c.leaf
        c.fullRun then
      IO.eprintln msg
      return 2
    IO.println (treeShaveDoc c).compress
    return 0
  let mut prices : List Price := []
  for arg in args do
    match parseWidth arg with
    | none =>
        IO.eprintln s!"not a width: {arg}"
        return 2
    | some (n, level) =>
        match price s n level with
        | .ok p => prices := prices ++ [p]
        | .error e =>
            IO.eprintln e
            return 2
  let mut extra := (attestSelectionsWith c).mergeObj (boardTables s)
  if c.comparator == .hrsPPHybrid then
    -- on the hybrid the driver's roles are realised in their slots, as for a policy (`AqftDriver.mergeInto`)
    let some hybridExt := ext?
      | IO.eprintln "forshor_tree_policy_submission_core: this tree declares submittedComparator := .hrsPPHybrid, which needs the HRS hybrid; use forshor_tree_policy_submission"
        return 2
    match hybridExt s
        (_root_.Shor.AqftDriver.mergeInto c.aqft
          c.approxCT) c.step3
        (c.readout == .semiclassical)
        (_root_.Shor.AqftDriver.canon c.aqft).isSome with
    | .ok h => extra := extra.mergeObj h
    | .error e =>
        IO.eprintln s!"hybrid census FAILED: {e}"
        return 2
  IO.println (withKeys (document s prices) extra)
  return 0

/-- **The shipped entry**: `treePolicyMainWith` at the template's own values. -/
def treePolicyMain (ext? : Option TreeHybridExt) (args : List String) : IO UInt32 :=
  treePolicyMainWith TreeCell.shipped ext? args
