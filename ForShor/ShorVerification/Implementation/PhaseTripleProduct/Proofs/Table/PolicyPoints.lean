import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Table.Contract
import ForShor.ShorVerification.Submission.Audit

/-!
# PhaseTripleProduct: which points a policy uses, and what the contract does not ask of them

`PTPTable.contract` names no point (`Contract.lean`). STO's own table contract adds the clause that every point is
one `validPoint?` admits (`PTPTable.stoContract`), and `PTPPolicy.allDyadic` says that every point of every band
is such a point. This file states how the two checks relate on a policy:

* `allDyadic_iff`: `allDyadic` is exactly "every band's points all satisfy `validPoint?`";
* `check_iff_stoContract_of_allDyadic`: on a policy whose points are all of that form, `PTPPolicy.check` is the
  threshold order together with STO's per-table contract, so for such a policy nothing changed;
* `pointRuleLabel_eq_general_iff`: the label `"general-kernel"` is exactly the policies that are not all dyadic.
-/

namespace Shor
namespace PTP
namespace PTPPolicy

/-- A policy is `allDyadic` exactly when every point of every band satisfies `validPoint?`. -/
theorem allDyadic_iff (P : PTPPolicy) :
    P.allDyadic = true ↔ ∀ b ∈ P.bands, b.table.pts.all validPoint? = true := by
  simp [allDyadic]

/-- On a policy whose points are all `validPoint?` points, the check is the threshold order and STO's per-table
contract: dropping the point clause from `PTPTable.contract` changes no verdict for such a policy. -/
theorem check_iff_stoContract_of_allDyadic (P : PTPPolicy) (h : P.allDyadic = true) :
    P.check = true ↔ (sortedDesc (P.bands.map PTPBand.threshold) = true ∧
      ∀ b ∈ P.bands, PTPTable.stoContract b.table = true) := by
  have h1 := (allDyadic_iff P).mp h
  simp only [check, Bool.and_eq_true, List.all_eq_true, PTPTable.stoContract_iff]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨hs, fun b hb => ⟨hc b hb, List.all_eq_true.mp (h1 b hb)⟩⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hs, fun b hb => (hc b hb).1⟩

/-- The admission path a policy takes is `"general-kernel"` exactly when some point is not a `validPoint?` point. -/
theorem pointRuleLabel_eq_general_iff (P : PTPPolicy) :
    P.pointRuleLabel = "general-kernel" ↔ P.allDyadic = false := by
  unfold pointRuleLabel
  cases h : P.allDyadic <;> simp

end PTPPolicy

#assert_axioms _root_.Shor.PTP.PTPPolicy.allDyadic_iff
#assert_axioms _root_.Shor.PTP.PTPPolicy.check_iff_stoContract_of_allDyadic
#assert_axioms _root_.Shor.PTP.PTPPolicy.pointRuleLabel_eq_general_iff

end PTP
end Shor
