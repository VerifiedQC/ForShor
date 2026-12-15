import ForShor.ShorVerification.Submission.PolicyMainHybrid

/-!
# `forshor_policy_submission`

The executable of `PolicyMainShared.lean` with the HRS hybrid (`ForShor/Extensions/HRSHybrid/`), which it
runs for a submission that declares `submittedComparator := .hrsPPHybrid`. Its documentation, flags and
behaviour are those of `PolicyMainShared.lean`'s module comment. `forshor_policy_submission_core`
(`PolicyMainCore.lean`) is the same program without the hybrid's import closure.
-/

/-- `policyMain` with the hybrid (`PolicyMainHybrid.lean`), at the template's own values. -/
unsafe def main (args : List String) : IO UInt32 :=
  policyMainFull PolicyCell.shipped args
