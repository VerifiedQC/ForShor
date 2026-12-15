import ForShor.ShorVerification.Submission.TreePolicyMainShared

/-! # Tree negation provenance, independent of labels and pricing -/

namespace Shor.AFSym

/-- The raw record and the policy supplied to the tree lowerer use the same negation. -/
theorem raw_scratch_negation (c : TreeCell) :
    (TreeDoc.raw c.policy).scratchNegation = (c.policy.policy.negation == .scratch) := rfl

/-- In particular, false identifies the one-qubit case. -/
theorem raw_oneQubit_iff (c : TreeCell) :
    (TreeDoc.raw c.policy).scratchNegation = false ↔ c.policy.policy.negation = .oneQubit := by
  rw [raw_scratch_negation]
  cases c.policy.policy.negation <;> decide

/-- Strict lookup in the JSON record that goes under the top-level `raw` key. -/
theorem record_scratch_negation (c : TreeCell) :
    ((treeRecordJson c.policy).getObjVal? "scratch_negation" >>= Lean.Json.getBool?) =
      .ok (c.policy.policy.negation == .scratch) := rfl

/-- The containing tree document preserves the same strict lookup for every synthesis selection. -/
theorem document_scratch_negation (c : TreeCell) (rm : RotationBackend) (scopedM : Bool) :
    ((treeDocumentJsonWithRecord c.policy rm scopedM).getObjVal? "raw" >>=
      (fun r => r.getObjVal? "scratch_negation") >>= Lean.Json.getBool?) =
      .ok (c.policy.policy.negation == .scratch) := rfl

end Shor.AFSym
