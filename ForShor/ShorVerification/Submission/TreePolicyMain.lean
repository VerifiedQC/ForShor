import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.Extensions.HRSHybrid.Block

/-!
# `forshor_tree_policy_submission`

The executable of `TreePolicyMainShared.lean` with the HRS hybrid (`ForShor/Extensions/HRSHybrid/`), which it
runs for a tree that declares `submittedComparator := .hrsPPHybrid`. Its documentation and behaviour are those of
`TreePolicyMainShared.lean`'s module comment. `forshor_tree_policy_submission_core` (`TreePolicyMainCore.lean`) is
the same program without the hybrid's import closure.
-/

open Shor

/-- `treePolicyMain` with the hybrid: the block `HRSHybrid.lowererExtension` computes at the tree's own lowerer
is merged into the document, exactly as before the executable was split. -/
def main (args : List String) : IO UInt32 :=
  treePolicyMain (some fun (s : ShorTreeSubmission) approxCT step3 measured driver =>
    _root_.Shor.IR.HRSHybrid.lowererExtension approxCT step3
      (PhaseProductLowerer.ofTree s.bands.policy s.tree) measured driver) args
