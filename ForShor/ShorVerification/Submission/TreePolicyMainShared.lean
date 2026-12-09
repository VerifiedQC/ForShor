import ForShor.ShorVerification.Submission.TreePolicyCheck
import ForShor.ShorVerification.Submission.TreeDocument

/-!
# Print the document of a tree submission

(This file is the part of the executable that does not need the HRS hybrid. `TreePolicyMain.lean` is
`forshor_tree_policy_submission`, which adds the hybrid and calls `treePolicyMain` below with it;
`TreePolicyMainCore.lean` is `forshor_tree_policy_submission_core`, which does not import the hybrid and refuses
a tree that declares `submittedComparator := .hrsPPHybrid`. For every other tree the two print the same document,
byte for byte, because they run the same `treePolicyMain`.)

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
`submitted_hybrid_step3` and `submitted_phase_leaf` (`submittedPhaseLeaf := .uniform` prints the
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

/-- The design selections of the tree submission, as the keys they add to its document. -/
def attestSelections : Json :=
  let saved := _root_.TreePolicySubmission.resolvedDesign.readout
  let doc := Json.mkObj [("submitted_readout", Json.str saved.label)]
  _root_.Shor.AqftDriver.attest _root_.TreePolicySubmission.resolvedAqftDriver
  (_root_.Shor.HybridStep3.attest _root_.TreePolicySubmission.resolvedHybridStep3
    (_root_.Shor.ScaledCatalyticRoute.attest _root_.TreePolicySubmission.resolvedScaledCatalyticRoute
      (_root_.Shor.HybridApproxCT.attest _root_.TreePolicySubmission.resolvedHybridApproxCT
        (_root_.Shor.ComparatorChoice.attest _root_.TreePolicySubmission.resolvedComparator
          (_root_.Shor.PhaseLeaf.attestWith _root_.TreePolicySubmission.resolvedPhaseLeaf
            _root_.TreePolicySubmission.resolvedPrimitive .pp
            (attestTreeFullRun _root_.TreePolicySubmission.resolvedFullRun doc saved
              (_root_.Shor.PhaseLeaf.keepsRossSelingerSteps _root_.TreePolicySubmission.resolvedPrimitive
                _root_.TreePolicySubmission.resolvedPhaseLeaf)))))))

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

def treePolicyMain (ext? : Option TreeHybridExt) (args : List String) : IO UInt32 := do
  let s := TreePolicySubmission.policy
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
  let mut extra := attestSelections.mergeObj (boardTables s)
  if _root_.TreePolicySubmission.resolvedComparator == .hrsPPHybrid then
    -- on the hybrid the driver's roles are realised in their slots, as for a policy (`AqftDriver.mergeInto`)
    let some hybridExt := ext?
      | IO.eprintln "forshor_tree_policy_submission_core: this tree declares submittedComparator := .hrsPPHybrid, which needs the HRS hybrid; use forshor_tree_policy_submission"
        return 2
    match hybridExt s
        (_root_.Shor.AqftDriver.mergeInto _root_.TreePolicySubmission.resolvedAqftDriver
          _root_.TreePolicySubmission.resolvedHybridApproxCT) _root_.TreePolicySubmission.resolvedHybridStep3
        (_root_.TreePolicySubmission.resolvedDesign.readout == .semiclassical)
        (_root_.Shor.AqftDriver.canon _root_.TreePolicySubmission.resolvedAqftDriver).isSome with
    | .ok h => extra := extra.mergeObj h
    | .error e =>
        IO.eprintln s!"hybrid census FAILED: {e}"
        return 2
  IO.println (withKeys (document s prices) extra)
  return 0
