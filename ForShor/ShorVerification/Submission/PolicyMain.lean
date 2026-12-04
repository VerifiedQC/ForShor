import ForShor.ShorVerification.Submission.PolicyMainShared
import ForShor.Extensions.HRSHybrid.Block

/-!
# `forshor_policy_submission`

The executable of `PolicyMainShared.lean` with the HRS hybrid (`ForShor/Extensions/HRSHybrid/`), which it
runs for a submission that declares `submittedComparator := .hrsPPHybrid`. Its documentation, flags and
behaviour are those of `PolicyMainShared.lean`'s module comment. `forshor_policy_submission_core`
(`PolicyMainCore.lean`) is the same program without the hybrid's import closure.
-/

/-- `policyMain` with the hybrid: for the hybrid comparator the block `HRSHybrid.extension` computes is merged
into the document, exactly as before the executable was split. -/
unsafe def main (args : List String) : IO UInt32 :=
  policyMain (some fun approxCT step3 s ref measured =>
    _root_.Shor.IR.HRSHybrid.extension approxCT step3 s ref measured) args
