import ForShor.ShorVerification.Submission.PTPPolicyCheck

/-!
# The submitted PhaseTripleProduct policy's exact ladder at the board width, as a kernel-checked literal

`PTPPolicyCheck.lean`'s `check` and `chain_exact` kernel-check, for any policy (a point other than `0`, `∞` and
signed powers of two and their reciprocals included), every band's table contract and the exact-width threshold
rule along `PTPPolicy.ladderX policy 2048`. This file pins that ladder to a literal: the PhaseTripleProduct
board prices the policy at these widths.

The submissions verifier writes this file for a policy on non-dyadic points, with the ladder its own exact-width
transcription computes, and builds `lean_lib PTPPolicyBoardLadder`; the kernel decides the equality, so a literal
that is not the ladder does not build. The file shipped here is the shipped template's ladder.
-/

namespace PTPPolicySubmission

theorem board_ladder :
    _root_.PTPPolicySubmission.policy.ladderX _root_.PTPPolicySubmission.target =
      [(2048, some 4), (519, some 4), (139, none)] := by
  decide +kernel

#assert_axioms _root_.PTPPolicySubmission.board_ladder

end PTPPolicySubmission
