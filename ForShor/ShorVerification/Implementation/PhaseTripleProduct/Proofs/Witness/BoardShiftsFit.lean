import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Main
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.ShiftCertificate
import ForShor.ShorVerification.Submission.Policies.Board.All
import ForShor.ShorVerification.Submission.Policies.RefPtp2048

/-!
# The PhaseTripleProduct board policies satisfy the shifted-adder side condition

`PTPPolicy.ShiftsFitX N` (every shifted adder of a node taken at a width `m ≤ N` has width `≥ 3` at that node's exact working
width) is what makes the census of the exact board equal the gate-level count (`PTPExactCensus`). It is decidable:
`shiftsFitCheck` evaluates it width by width, and `shiftsFitX_of_check` turns the evaluation into the proposition.
For the shipped tables the threshold certificate suffices for every target width.
-/

namespace Shor.PTP.Witness

open Shor

/-- The side condition at one width, as a `Bool`. -/
def shiftsFitAt (P : PTPPolicy) (m : ℕ) : Bool :=
  match P.choose m with
  | none => true
  | some T => !decide (ptpTightWidth T m < m) || decide (ShiftsFit (ptpTightWidth T m) T.ops)

/-- The side condition up to width `N`, as a `Bool`. -/
def shiftsFitCheck (P : PTPPolicy) (N : ℕ) : Bool := (List.range (N + 1)).all (shiftsFitAt P)

theorem shiftsFitX_of_check {P : PTPPolicy} {N : ℕ} (h : shiftsFitCheck P N = true) :
    P.ShiftsFitX N := by
  intro m hm T hc hlt
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [shiftsFitAt, hc, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt] at h1
  rcases h1 with h1 | h1
  · exact absurd hlt (by simpa [exactRule] using not_lt.mpr h1)
  · exact h1

open PolicySubmission.Policies.Board

/- Keep the original small exhaustive check as a regression. Its first threshold is 522. -/
theorem row82eaf805f71c_shiftsFit_512 : Row82eaf805f71c.policy.ShiftsFitX 512 :=
  shiftsFitX_of_check (by decide +kernel)

theorem row82eaf805f71c_fit (N : ℕ) : Row82eaf805f71c.policy.ShiftsFitX N :=
  Row82eaf805f71c.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem row265a0f53acbc_fit (N : ℕ) : Row265a0f53acbc.policy.ShiftsFitX N :=
  Row265a0f53acbc.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem row2ed7dc90d130_fit (N : ℕ) : Row2ed7dc90d130.policy.ShiftsFitX N :=
  Row2ed7dc90d130.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem row6f7d25984ff8_fit (N : ℕ) : Row6f7d25984ff8.policy.ShiftsFitX N :=
  Row6f7d25984ff8.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem row85fbe1296fbd_fit (N : ℕ) : Row85fbe1296fbd.policy.ShiftsFitX N :=
  Row85fbe1296fbd.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem rowc733baf3cd08_fit (N : ℕ) : Rowc733baf3cd08.policy.ShiftsFitX N :=
  Rowc733baf3cd08.policy.shiftsFitX_of_certificate (by decide +kernel) N

theorem reference_fit (N : ℕ) : PolicySubmission.Policies.RefPtp2048.policy.ShiftsFitX N :=
  PolicySubmission.Policies.RefPtp2048.policy.shiftsFitX_of_certificate (by decide +kernel) N

/-- The universal statement covers an actual selected shrinking node. -/
theorem row82eaf805f71c_active : Row82eaf805f71c.policy.choose 2048 = some Row82eaf805f71c.tbl0 ∧
    ptpTightWidth Row82eaf805f71c.tbl0 2048 = 522 ∧ 0 ∈ shiftList Row82eaf805f71c.tbl0.ops := by
  refine ⟨rfl, ?_⟩
  decide +kernel

end Shor.PTP.Witness
