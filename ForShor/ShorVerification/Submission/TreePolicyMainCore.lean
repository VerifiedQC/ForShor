import ForShor.ShorVerification.Submission.TreePolicyMainShared

/-!
# `forshor_tree_policy_submission_core`

`forshor_tree_policy_submission` without the HRS hybrid in its import closure (`ForShor.Extensions.HRSHybrid.Block`
and the `hybrid/` libraries it pulls in). It prints the document of any tree that does not declare
`submittedComparator := .hrsPPHybrid`, byte for byte as `forshor_tree_policy_submission` does, because both run
`treePolicyMain` (`TreePolicyMainShared.lean`). A tree that does declare it is refused here (exit 2, nothing on
stdout); the caller runs `forshor_tree_policy_submission` for it.
-/

/-- `treePolicyMain` with no hybrid. -/
def main (args : List String) : IO UInt32 :=
  treePolicyMain none args
