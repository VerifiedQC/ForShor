import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Implementation.AF.Node

/-!
# The PhaseTripleProduct board's ancilla-free clause (`submittedOverflow := .shave`)

The PTP counterpart of `Shor.Board.shaveObligation`. At three `2048`-bit operands, the policy's table
must have a common limb width of at least one, so the root of `PTP.AF.lower` is a node rather than
the leaf. Every point's row must plan (have a `±1` entry), so no point program is empty. Widths and
rows only: kernel-decidable at 2048. The declaration rules (`R:shave-primitive`, `R:shave-leaf`) are
`ShaveRuleCore.lean`'s.
-/

namespace Shor.Board

open Shor.AF

/-- The PTP board's AF clause at three `n`-bit operands. -/
def ptpShaveObligationAt (Pt : _root_.Shor.PTP.PTPPolicy) (n : ℕ) : Bool :=
  match Pt.choose n with
  | none => false
  | some T =>
      decide (1 ≤ _root_.Shor.PTP.limbWidth3 ![n, n, n] T.k) &&
        T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome

/-- The clause at the board width 2048. -/
def ptpShaveObligation (Pt : _root_.Shor.PTP.PTPPolicy) : Bool := ptpShaveObligationAt Pt 2048

end Shor.Board

open Lean Elab Tactic in
elab "ptp_shave_board_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave needs the PhaseTripleProduct policy to shave at three 2048-bit operands: a band covering 2048 whose common limb width is at least one, and a ±1 entry in every point row (R:shave-table, Shor.Board.ptpShaveObligation). Check the band that covers 2048."
