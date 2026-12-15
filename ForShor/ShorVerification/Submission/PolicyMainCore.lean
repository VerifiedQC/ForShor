import ForShor.ShorVerification.Submission.PolicyMainShared

/-!
# `forshor_policy_submission_core`

The shared printer without the hybrid extension. For the HRS hybrid or a `.shave` J5 driver or banded QFT,
this exits 2 with a routing diagnostic on stderr and no document. The caller retries those diagnostics with
`forshor_policy_submission`. Other exit-2 errors are not retries.
-/

/-- `policyMain` with no hybrid. -/
unsafe def main (args : List String) : IO UInt32 :=
  policyMain none args
