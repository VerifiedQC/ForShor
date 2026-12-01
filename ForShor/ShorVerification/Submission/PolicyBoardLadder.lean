import ForShor.ShorVerification.Submission.PolicyCheck

/-!
# The submitted policy's exact ladder at the board width, as a kernel-checked literal

`PolicyCheck.lean`'s `board_check` kernel-checks, for a policy with a point other than `0`, `∞` and
signed powers of two and their reciprocals, every band's table contract, the exact-width threshold rule
and the compiler's widths along `Shor.Board.ladder policy.policy Shor.Board.boardWidth`. This file pins
that ladder to a literal: the PhaseProduct board prices the policy at these widths.

The submissions verifier writes this file for such a policy, with the ladder its own exact-width
transcription computes, and builds `lean_lib PolicyBoardLadder`; the kernel decides the equality, so a
literal that is not the ladder does not build. The file shipped here is the shipped template's ladder.
-/

namespace PolicySubmission

theorem board_ladder :
    Shor.Board.ladder policy.policy Shor.Board.boardWidth =
      [(2048, some 3), (687, some 3), (233, some 3), (82, some 3), (31, some 2), (17, some 2), (10, none)] := by
  decide +kernel

#assert_axioms _root_.PolicySubmission.board_ladder

end PolicySubmission
