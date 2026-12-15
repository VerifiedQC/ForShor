import ForShor.ShorVerification.Implementation.AF.Body
import ForShor.ShorVerification.Submission.Decide

/-! # P-AF4 non-vacuity at the fixed reference tree

The two checked tables in `Submission.Decide` are the original tree example's tables.
Use the tree example's thresholds (40 and 14) and continuations here. The submission
being checked may have a completely different palette, root arity and tree. -/

namespace Shor
open Operations

namespace AFP4
namespace ReferenceTree

def bands : ShorPolicySubmission where
  bands := [(40, SubmissionSmokeTest.refSubmission), (14, SubmissionSmokeTest.tmplSubmission)]
  sorted := by decide
  widthRule := .exact
  negation := .oneQubit

def tree : ShorLoweringTree :=
  .node 0 5 ![.bands, .node 1 3 ![.bands, .leaf, .bands], .bands, .leaf,
    .node 0 5 ![.bands, .bands, .bands, .bands, .bands]]

end ReferenceTree

set_option maxRecDepth 100000 in
theorem nv2 : (ReferenceTree.bands.policy.tableAt 0).map
    (fun T => AF.shaveable T 2048 2048 && decide (5 = q T.k)) = some true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- N10a lem:nv: the reference tree is well formed. -/
theorem nv_wellFormed :
    ReferenceTree.tree.wellFormed ReferenceTree.bands.policy = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- N10b lem:nv: band 0 of the reference tree shaves at 2048 with arity 5 = q T.k. -/
theorem nv_shaveable : ∃ T, ReferenceTree.bands.policy.tableAt 0 = some T ∧
    AF.shaveable T 2048 2048 = true ∧ 5 = q T.k := by
  have h := nv2
  cases hT : ReferenceTree.bands.policy.tableAt 0 with
  | none => rw [hT] at h; simp at h
  | some T => rw [hT] at h; simp at h; exact ⟨T, rfl, h.1, h.2⟩

end AFP4

/-- `lem:nv` for the fixed reference tree. -/
theorem AF.template_nonvacuous :
    AFP4.ReferenceTree.tree.wellFormed AFP4.ReferenceTree.bands.policy = true ∧
    (match AFP4.ReferenceTree.bands.policy.tableAt 0 with
      | some T => AF.shaveable T 2048 2048 && decide (5 = q T.k)
      | none => false) = true :=
  ⟨AFP4.nv_wellFormed, by decide +kernel⟩

end Shor
