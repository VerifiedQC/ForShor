import ForShor.ShorVerification.Implementation.AF.Quotient.Ops

/-! The kick-form quotient board's qubit law at n = 2048 (lane Q; `Quotient/Circuit.lean`'s P-Q5 statements, the
printed label `Emit/Reflect/AFQuotientKick.lean`). -/

namespace Shor
namespace AF
namespace Quotient

/-- **The kick-form quotient board's Q at n = 2048** (AF-B2r twiddles at gradient width `W`): the base 4,398, the
catalyst `W` (held throughout), and the larger of Step 4's window (`2 + indexWidth 2347 = 14`) and a kicked twiddle's
window (its 2 extension bits and the `W − 2` carries, `KickLower.runLayout`). No kicked site is controlled, so the
transient (`KickBoards.scratchHost`: the scratch's first qubit, idle on the quotient board) is never live. -/
def kickQ2048 (W : ℕ) : ℕ := 4398 + W + max (2 + indexWidth 2347) (2 + (W - 2))

theorem kickQ2048_eq (W : ℕ) (h : 14 ≤ W) : kickQ2048 W = 4398 + 2 * W := by
  unfold kickQ2048
  have : indexWidth 2347 = 12 := by decide
  omega

end Quotient
end AF
end Shor
