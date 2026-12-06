import ForShor.ShorVerification.Submission.PolicyMainShared

/-!
# `forshor_policy_submission_core`

`forshor_policy_submission` without the HRS hybrid in its import closure (`ForShor.Extensions.HRSHybrid.Block`
and the `hybrid/` libraries it pulls in are about half of that executable's build). It prints the document of
any submission that does not declare `submittedComparator := .hrsPPHybrid`, byte for byte as
`forshor_policy_submission` does, because both run `policyMain` (`PolicyMainShared.lean`) and the hybrid is
consulted only for that declaration. A submission that does declare it is refused here (exit 2, nothing on
stdout); the caller runs `forshor_policy_submission` for it.
-/

/-- `policyMain` with no hybrid. -/
unsafe def main (args : List String) : IO UInt32 :=
  policyMain none args
