import ForShor.ShorVerification.Submission.PTPPolicyCheck
import ForShor.Emit.Json.Common

/-!
# `forshor_ptp_policy_submission`: the printed document of a PhaseTripleProduct policy

The executable of [`PTPPolicyCheck.lean`](PTPPolicyCheck.lean), as `forshor_policy_submission` is of
[`PolicyCheck.lean`](PolicyCheck.lean). It runs after `lake build PTPPolicySubmission`, which has already
kernel-checked the table contract, the strict decrease of the thresholds and the exact-width threshold rule
(`PTPPolicySubmission.check`, `PTPPolicySubmission.chain_exact`) and audited their axioms, so an executable that
exists is the executable of an accepted policy. It does not evaluate them again: at a `k = 8` band the compiled
evaluation of the exact-width recursion takes many minutes where the kernel takes seconds. It prints the document:

```
lake build PTPPolicySubmission forshor_ptp_policy_submission
lake exe forshor_ptp_policy_submission > policy.json
```

The bands are printed in the spelling `forshor_policy_submission` uses for a PhaseProduct policy (`threshold`, `k`,
`points`, `ops`), so one reader serves both. Unlike the PhaseProduct document there is no IR here: a PhaseTripleProduct
policy has no ForShor emitter, and the boards price it with the Qualtran leaf of the results engine. The exact-width
ladder and the peak qubit count are not printed: the boards' engine and the mirror's kernel certificate compute and
prove them, and a number evaluated here would only be a third, slower copy.

Exit status: 0 printed.
-/

open Lean (Json)
open Shor

namespace PTPPolicySubmission

/-- One band, in the PhaseProduct document's spelling. -/
def bandJson (i : ℕ) (b : _root_.Shor.PTP.PTPBand) : Json :=
  Json.mkObj [
    ("index", (i : Json)),
    ("threshold", (b.threshold : Json)),
    ("k", (b.table.k : Json)),
    ("points", Json.arr (b.table.pts.map _root_.Shor.pointJson).toArray),
    ("ops", _root_.Shor.progJson b.table.ops)]

/-- For a policy with a point other than `0`, `∞`, `±2^e`, `±1/2^e`: what `check` and `chain_exact`
(`PTPPolicyCheck.lean`) kernel-checked in this build. ForShor's PhaseTripleProduct contract names no point, so
the same two theorems are the kernel's verdict on such a policy; the exact ladder is pinned beside them by
`lean_lib PTPPolicyBoardLadder`, which the submissions verifier writes and builds. A policy on dyadic points
gets no field, so its document is unchanged. -/
def boardCheckFields (P : _root_.Shor.PTP.PTPPolicy) : List (String × Json) :=
  if P.allDyadic then [] else
    [("board_check", Json.mkObj [
      ("point_rule", Json.str P.pointRuleLabel),
      ("theorem", Json.str "PTPPolicySubmission.check"),
      ("statement", Json.str "PTPPolicySubmission.policy.check = true"),
      ("checks", Json.str
        "PTPPolicySubmission.check and PTPPolicySubmission.chain_exact, by decide +kernel: every table passes the \
         PhaseTripleProduct contract, which names no point (3 k - 2 pairwise distinct points, ordered consumption, no \
         addScaled onto itself, the program returns to the start), and the exact-width threshold rule holds from 2048"),
      ("width", (_root_.PTPPolicySubmission.target : Json))])]

/-- The printed document. -/
def policyDoc (P : _root_.Shor.PTP.PTPPolicy) : Json :=
  let doc := Json.mkObj [
    ("schema", Json.str "forshor.ptp-policy-submission/v1"),
    ("negation", _root_.Shor.negationMethodJson P.negation),
    ("bands", Json.arr (P.bands.zipIdx.map (fun p => bandJson p.2 p.1)).toArray),
    ("benchmark", Json.mkObj [("bits", (2048 : Json))]),
    ("checks", Json.mkObj [
      ("check", Json.str "kernel-checked at build time (PTPPolicySubmission.check): thresholds strictly decrease and every table passes the PTP contract"),
      ("threshold_rule", Json.str "kernel-checked at build time (PTPPolicySubmission.chain_exact): the exact-width threshold rule from 2048"),
      ("axioms", Json.str "propext, Classical.choice, Quot.sound only (#assert_axioms)"),
      ("not_proved", Json.str "the T count and the qubit count are counted by the boards' engine and are not proved in Lean (the correctness, the threshold rule and the peak bound are theorems at this policy)")])]
  match boardCheckFields P with
  | [] => doc
  | fs => doc.mergeObj (Json.mkObj fs)

end PTPPolicySubmission

def main : IO UInt32 := do
  let doc := _root_.PTPPolicySubmission.policyDoc _root_.PTPPolicySubmission.policy
  IO.println (_root_.Shor.PhaseLeaf.attestWith _root_.PTPPolicySubmission.resolvedPhaseLeaf
    _root_.PTPPolicySubmission.resolvedPrimitive .ptp doc).pretty
  return 0
