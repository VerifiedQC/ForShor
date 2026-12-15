import ForShor.ShorVerification.Submission.TreePolicyMainHybrid

/-!
# `forshor_tree_policy_submission`

The executable of `TreePolicyMainShared.lean` with the HRS hybrid (`ForShor/Extensions/HRSHybrid/`), which it
runs for a tree that declares `submittedComparator := .hrsPPHybrid`. Its documentation and behaviour are those of
`TreePolicyMainShared.lean`'s module comment. `forshor_tree_policy_submission_core` (`TreePolicyMainCore.lean`) is
the same program without the hybrid's import closure.
-/

open Shor

/-- `treePolicyMain` with the hybrid (`TreePolicyMainHybrid.lean`), at the template's own values. -/
def main (args : List String) : IO UInt32 :=
  treePolicyMainFull TreeCell.shipped args
