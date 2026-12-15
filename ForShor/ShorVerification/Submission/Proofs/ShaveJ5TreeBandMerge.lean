import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandMerge

/-! The B20 tree board supplies a plain banded core and a separate (unbanded)
kick core. The former is the actual constructor to which the plain bridge applies. -/

namespace Hybrid.J5Aqft.BandMerge

open Shor ArithmeticAQFT PhaseProductLowerer

theorem tree_plain_core (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (cuts : Cuts) (ctx : ArithmeticContext) (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    Agreement (SameRelease ch cuts) (j5AqftTreeCoreRB P t ch cuts ctx hw)
      (j5AqftTreeCoreR P t (merged ch cuts) ctx hw) :=
  plain_plan (ofTreeShaved P t) rfl ch cuts ctx (corePlan ctx) (j5Erase_wsOK _ rfl ctx _ hw)

theorem tree_plain_error (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (cuts : Cuts) (ctx : ArithmeticContext) (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate)
    (ψ φ : Model.State) (δ : ℝ)
    (base : ‖Model.evalLG (j5AqftTreeCoreR P t (merged ch cuts) ctx hw) ψ - φ‖ ≤
      ((coreQFTBudget ⟨ofTreeShaved P t, merged ch cuts⟩ ctx : ℝ) + δ) * ‖ψ‖) :
    ‖Model.evalLG (j5AqftTreeCoreRB P t ch cuts ctx hw) ψ - φ‖ ≤
      (((coreQFTBudget ⟨ofTreeShaved P t, ch⟩ ctx + bandBudget ch cuts ctx : ℚ) : ℝ) + δ) * ‖ψ‖ := by
  rw [(tree_plain_core P t ch cuts ctx hw).eval, ← budget_eq]
  exact base

end Hybrid.J5Aqft.BandMerge
