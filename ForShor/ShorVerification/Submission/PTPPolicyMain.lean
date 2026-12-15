import ForShor.ShorVerification.Submission.PTPPolicyMainShared

/-!
# `forshor_ptp_policy_submission`

The program is `ptpMainWith` (`PTPPolicyMainShared.lean`), run here at the template's own values.
-/

def main : IO UInt32 :=
  ptpMainWith PTPCell.shipped
