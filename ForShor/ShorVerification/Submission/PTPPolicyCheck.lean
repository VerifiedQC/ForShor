import ForShor.ShorVerification.Submission.PTPPolicyTemplate
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.PTPLeafRule
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Main

/-!
# The acceptance check for a PhaseTripleProduct policy submission

`lean_lib PTPPolicySubmission` is rooted here, so **building this file is the check**. Nothing in it is
edited by a submitter; everything it touches comes from
[`PTPPolicyTemplate.lean`](PTPPolicyTemplate.lean), the file a submitter owns. It is the
PhaseTripleProduct counterpart of [`PolicyCheck.lean`](PolicyCheck.lean).

## Kernel-checked, and audited

* `check`: the thresholds strictly decrease and every table passes the PTP table contract
  (`PTPPolicy.check`), reduced by the kernel (`decide +kernel`). The contract names no point: a table on
  any `3 k - 2` pairwise distinct points that the program consumes in order is admitted, and a policy whose
  points are not all dyadic (`PTPPolicy.allDyadic`) is printed with a `board_check` field
  ([`PTPPolicyMain.lean`](PTPPolicyMain.lean)) and its ladder pinned by
  [`PTPPolicyBoardLadder.lean`](PTPPolicyBoardLadder.lean).
* `chain_exact`: the exact-width threshold rule from the benchmark width 2048
  (`PTPPolicy.chainContractsTight`): on the recursion the policy takes from 2048 at exact widths, every band
  applied at width `w` has `k ≤ w` and strictly shrinks the width. This is what the boards require of a
  submission.
* `#assert_axioms` reads the axioms the finished terms depend on and fails unless they lie inside
  `propext`, `Classical.choice`, `Quot.sound`, so `native_decide`, `sorry` and a submitter's own `axiom` are
  rejected by name (see [`Audit.lean`](Audit.lean)).

## Stated at this policy (generic theorems, nothing to prove here)

`correct_exact` (the exact board computes `φ · x₀ · x₁ · x₂` at every width), `thresholds_at_target` (the
threshold rule without the ladder) and `peak_exact` (a gate-level circuit following the policy has framework
qubit count at most `3 n + ptpWsTD + ptpCleanAncD`) are ForShor's theorems for any accepted `PTPPolicy`,
instantiated at this one. The T count itself is not proved here: the boards count it in Python (Qualtran).

Every repo-owned name below is written with `_root_.`, for the reason given in `Check.lean`: inside
`namespace PTPPolicySubmission` a partly qualified name resolves one namespace deeper first, where a submitter
could place a decoy.
-/

namespace PTPPolicySubmission

open Shor.Audit

run_cmd (_root_.Shor.refuseOptional `PTPPolicySubmission.submittedFullRunDesign
  `ForShor.ShorVerification.Submission.PTPPolicyTemplate
  "full-run synthesis is not a PhaseTripleProduct option")

run_cmd (_root_.Shor.refuseOptional `PTPPolicySubmission.submittedComparator
  `ForShor.ShorVerification.Submission.PTPPolicyTemplate
  "the comparator choice is not a PhaseTripleProduct option: a PhaseTripleProduct policy is used by no modular multiplication")

run_cmd (_root_.Shor.refuseOptional `PTPPolicySubmission.submittedHybridApproxCT
  `ForShor.ShorVerification.Submission.PTPPolicyTemplate
  "the hybrid approximate CT is not a PhaseTripleProduct option: a PhaseTripleProduct policy is used by no modular multiplication")

run_cmd (_root_.Shor.refuseOptional `PTPPolicySubmission.submittedScaledCatalyticRoute
  `ForShor.ShorVerification.Submission.PTPPolicyTemplate
  "the catalytic a = -M route is not a PhaseTripleProduct option: a PhaseTripleProduct policy is used by no modular multiplication")

run_cmd (_root_.Shor.refuseOptional `PTPPolicySubmission.submittedHybridStep3
  `ForShor.ShorVerification.Submission.PTPPolicyTemplate
  "the hybrid's Step 3 is not a PhaseTripleProduct option: a PhaseTripleProduct policy is used by no modular multiplication")

/-- The benchmark width the threshold rule is checked from. -/
def target : ℕ := 2048

/-- Acceptance: thresholds strictly decrease and every table passes the PTP contract. -/
theorem check : _root_.PTPPolicySubmission.policy.check = true := by decide +kernel

/-- The exact-width threshold rule from 2048. -/
theorem chain_exact :
    _root_.PTPPolicySubmission.policy.chainContractsTight _root_.PTPPolicySubmission.target = true := by
  decide +kernel

#assert_axioms _root_.PTPPolicySubmission.policy
def resolvedPrimitive : _root_.Shor.PrimitiveSynthesis := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PrimitiveSynthesis ``_root_.Shor.PrimitiveSynthesis.rossSelinger
    `PTPPolicySubmission.submittedPrimitive (some `ForShor.ShorVerification.Submission.PTPPolicyTemplate)

#assert_axioms _root_.PTPPolicySubmission.resolvedPrimitive

/-- The leaf of the policy's run, or the default (Ross-Selinger rotations) when the policy declares none. Only a
`rotations` leaf is a PhaseTripleProduct option (`Shor.OptIn.ptpLeafForm`), and it is declared with no non-default
`submittedPrimitive` (`Shor.OptIn.ptpLeafTwice`). -/
def resolvedPhaseLeaf : _root_.Shor.PhaseLeaf := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PhaseLeaf ``_root_.Shor.PhaseLeaf.defaultLeaf
    (Lean.Name.append `PTPPolicySubmission _root_.Shor.PhaseLeaf.declaration)
    (some `ForShor.ShorVerification.Submission.PTPPolicyTemplate)

#assert_axioms _root_.PTPPolicySubmission.resolvedPhaseLeaf

theorem leaf_ptp : _root_.Shor.OptIn.ptpLeafForm _root_.PTPPolicySubmission.resolvedPhaseLeaf = true := by
  ptp_leaf_form_check

theorem leaf_twice :
    _root_.Shor.OptIn.ptpLeafTwice _root_.PTPPolicySubmission.resolvedPrimitive
      _root_.PTPPolicySubmission.resolvedPhaseLeaf = true := by
  ptp_leaf_twice_check

#assert_axioms _root_.PTPPolicySubmission.leaf_ptp
#assert_axioms _root_.PTPPolicySubmission.leaf_twice
#assert_axioms _root_.PTPPolicySubmission.check
#assert_axioms _root_.PTPPolicySubmission.chain_exact

/-- The exact PTP board is correct at every width. -/
theorem correct_exact :
    type_of% (_root_.Shor.PTP.evalPhaseTight_correct _root_.PTPPolicySubmission.policy
      _root_.PTPPolicySubmission.check) :=
  _root_.Shor.PTP.evalPhaseTight_correct _root_.PTPPolicySubmission.policy _root_.PTPPolicySubmission.check

/-- The acceptance rule without the ladder: every table chosen at every width the exact recursion from 2048
reaches has `k ≤ width` and strictly shrinks it. -/
theorem thresholds_at_target :
    type_of% (_root_.Shor.PTP.ptp_chainContractsTight_iff_reach _root_.PTPPolicySubmission.policy
      _root_.PTPPolicySubmission.target) :=
  _root_.Shor.PTP.ptp_chainContractsTight_iff_reach _root_.PTPPolicySubmission.policy
    _root_.PTPPolicySubmission.target

/-- The single-product peak on the exact board, at this policy. -/
theorem peak_exact :
    type_of% (_root_.Shor.PTP.ptp_peak_qubits_exact _root_.PTPPolicySubmission.policy) :=
  _root_.Shor.PTP.ptp_peak_qubits_exact _root_.PTPPolicySubmission.policy

end PTPPolicySubmission
