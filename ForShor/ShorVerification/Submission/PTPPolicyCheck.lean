import ForShor.ShorVerification.Submission.PTPPolicyTemplate
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.PTPLeafRule
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Main
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.ShiftCertificate
import ForShor.ShorVerification.Framework.OverflowMode
import ForShor.ShorVerification.Submission.PTPShave
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Proofs
import ForShor.ShorVerification.Submission.PTPPilotBound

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
* `grow_shift_check`: exact grow widths at every selected shrinking node through the target
  leave at least three wires in each shifted adder. The shave route has separate obligations.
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

/-! ### The ancilla-free lowering (`submittedOverflow := .shave`)

`resolvedOverflow` defaults to `.grow`, where the shifted-adder gate applies and the shave
board clause is vacuous. At `.shave` the rotation reference is `PTP.AF.lower` (BUILD_SCOPE A §2.1, §9.1), its phase-product
children lowered by `ofPolicyShaved` of the shipped ancilla-free PP ladder (`AfPp2048`, `shavePP`). The
certificate is `correct_shave` (P-AF6 `ptpCorrect`, every premise discharged here), and the qubit bound is
`shave_qubits` (`3n`, P-AF6 `shaved_card`). For `.catalyticB2`, `correct_kick` instead specializes
`ptpKick_diag` to this policy on the covered layout. -/

/-- The overflow mode, or `.grow` when the policy declares none. -/
def resolvedOverflow : _root_.Shor.OverflowMode := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.OverflowMode ``_root_.Shor.OverflowMode.grow
    (Lean.Name.append `PTPPolicySubmission _root_.Shor.OverflowMode.declaration)
    (some `ForShor.ShorVerification.Submission.PTPPolicyTemplate)

#assert_axioms _root_.PTPPolicySubmission.resolvedOverflow

/-- Only grow uses the exact-width census. -/
theorem grow_shift_check :
    (_root_.PTPPolicySubmission.resolvedOverflow == .shave ||
      _root_.PTPPolicySubmission.policy.growShiftCheck _root_.PTPPolicySubmission.target) = true := by
  decide +kernel

theorem grow_shifts_fit (mode : _root_.PTPPolicySubmission.resolvedOverflow = .grow)
    (n : ℕ) (hn : n ≤ _root_.PTPPolicySubmission.target) :
    _root_.PTPPolicySubmission.policy.ShiftsFitX n := by
  have checked := _root_.PTPPolicySubmission.grow_shift_check
  rw [mode] at checked
  have fit := (_root_.PTPPolicySubmission.policy.growShiftCheck_iff
    _root_.PTPPolicySubmission.target).mp checked
  exact fun m hm => fit m (hm.trans hn)

section
open Shor Shor.PTP

/-- Action, workspace and exact primitive census belong to the same standard
grow circuit. This does not price a synthesized or an ancilla-free implementation. -/
theorem grow_circuit (mode : _root_.PTPPolicySubmission.resolvedOverflow = .grow)
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (n : ℕ) (hn : n ≤ _root_.PTPPolicySubmission.target) (X : Fin 3 → ExtReg) (base : ℕ)
    (good : Good X n base) :
    let P := _root_.PTPPolicySubmission.policy
    ∃ (W : List ℕ) (G : Angle → LowGate), PolicyImplX P X n W G ∧
      (∀ q ∈ W, base ≤ q ∧ q < base + ptpWorkspaceX P n) ∧
      (∀ (φ : Angle) (U : PTPPhaseOp qs X φ) (ψ : qs.State), PTPCleanState qs X n W ψ →
        LowerGateClass.evalL (qs := qs) (G φ) ψ = U.op ψ) ∧
      ∀ φ : Angle, let R := LowGate.resources P.resourceModel (G φ)
        R.rz = (ptpResourcesX P n).rz ∧ R.toffoli = (ptpResourcesX P n).toffoli ∧
        R.x = (ptpResourcesX P n).x ∧ R.h = (ptpResourcesX P n).h ∧ R.cnot = ptpCnotFullX P n ∧
        adjToffCount (G φ) = ptpAndDagX P n ∧
        (LowGate.usedQubits (G φ)).card ≤ 3 * n + ptpWorkspaceX P n := by
  obtain ⟨W, G, impl, bound, action, census⟩ := ptp_lowerExact_correct qs
    _root_.PTPPolicySubmission.policy n X base _root_.PTPPolicySubmission.check good
  refine ⟨W, G, impl, bound, action, fun φ => ?_⟩
  obtain ⟨counts, rest⟩ := census φ
  obtain ⟨rz, tof, x, h, cnot⟩ := counts (grow_shifts_fit mode n hn)
  exact ⟨rz, tof, x, h, cnot, rest⟩
end

#assert_axioms _root_.PTPPolicySubmission.grow_shift_check
#assert_axioms _root_.PTPPolicySubmission.grow_shifts_fit
#assert_axioms _root_.PTPPolicySubmission.grow_circuit

theorem shave_primitive :
    _root_.Shor.ShaveRule.shavePrimitivePTP _root_.PTPPolicySubmission.resolvedOverflow
      _root_.PTPPolicySubmission.resolvedPrimitive = true := by
  shave_primitive_ptp_check

theorem shave_leaf :
    _root_.Shor.ShaveRule.shaveLeaf _root_.PTPPolicySubmission.resolvedOverflow
      _root_.PTPPolicySubmission.resolvedPhaseLeaf = true := by
  shave_leaf_check

/-- The board's AF clause: vacuous at `.grow`. -/
theorem shave_board :
    (_root_.PTPPolicySubmission.resolvedOverflow == .grow ||
      _root_.Shor.Board.ptpShaveObligation _root_.PTPPolicySubmission.policy) = true := by
  ptp_shave_board_check

#assert_axioms _root_.PTPPolicySubmission.shave_primitive
#assert_axioms _root_.PTPPolicySubmission.shave_leaf
#assert_axioms _root_.PTPPolicySubmission.shave_board

/-- The PP policy the ancilla-free PTP lowers its phase-product children with. -/
abbrev shavePP : _root_.Shor.ShorLoweringPolicy := _root_.PolicySubmission.Policies.AfPp2048.policy.policy

/-- **The certificate of an ancilla-free PTP submission**: on three pairwise disjoint registers the
circuit is the PTP phase operator on every state. -/
theorem correct_shave (qs : _root_.Shor.QSemantics) [_root_.Shor.RegEncoding qs.Basis]
    [_root_.Shor.GateSemanticsFacts qs] [_root_.Shor.LowerGateClass qs] :
    ∀ (X Y Z : _root_.Shor.Reg), _root_.Shor.PTP.AF.Operands X Y Z →
    ∀ (φ : _root_.Shor.Angle) (U : _root_.Shor.PTP.PTPPhaseOp qs (_root_.Shor.PTP.AF.regs3 X Y Z) φ)
      (ψ : qs.State),
      _root_.Shor.LowerGateClass.evalL (qs := qs)
          (_root_.Shor.PTP.AF.lower _root_.PTPPolicySubmission.policy
            (_root_.Shor.PhaseProductLowerer.ofPolicyShaved _root_.PTPPolicySubmission.shavePP) φ X Y Z) ψ =
        U.op ψ :=
  _root_.Shor.PTP.AF.ptpCorrect qs _root_.PTPPolicySubmission.policy _ _root_.PTPPolicySubmission.check rfl
    _root_.PolicySubmission.Policies.AfPp2048.admissible

/-- The ancilla-free PTP circuit touches at most its three operands (`3n` qubits). -/
theorem shave_qubits (φ : _root_.Shor.Angle) (X Y Z : _root_.Shor.Reg) :
    (_root_.Shor.LowGate.usedQubits (_root_.Shor.PTP.AF.lower _root_.PTPPolicySubmission.policy
        (_root_.Shor.PhaseProductLowerer.ofPolicyShaved _root_.PTPPolicySubmission.shavePP) φ X Y Z)).card ≤
      X.width + Y.width + Z.width :=
  _root_.Shor.PTP.AF.shaved_card _root_.PTPPolicySubmission.shavePP _root_.PTPPolicySubmission.policy φ X Y Z

#assert_axioms _root_.PTPPolicySubmission.correct_shave
#assert_axioms _root_.PTPPolicySubmission.shave_qubits

/-- The submitted policy's realized kick circuit, on the catalyst state with clean transient
and carries. The error is bounded by the allowance of the lowered stream. -/
theorem correct_kick (qs : _root_.Shor.QSemantics) [_root_.Shor.RegEncoding qs.Basis]
    [_root_.Shor.LowerGateClass qs] :
    type_of% (_root_.Shor.PTP.AF.PTPKick.board_diag qs _root_.PTPPolicySubmission.policy
      _root_.PTPPolicySubmission.check) :=
  _root_.Shor.PTP.AF.PTPKick.board_diag qs _root_.PTPPolicySubmission.policy _root_.PTPPolicySubmission.check

#assert_axioms _root_.PTPPolicySubmission.correct_kick

/-- The kick document names the diagonal theorem and gives `correct_kick` as its instance. -/
def certificateName : String :=
  if _root_.PTPPolicySubmission.resolvedOverflow == .shave then
    if _root_.PTPPolicySubmission.resolvedPrimitive == .catalyticB2 then "Shor.PTP.AF.PTPKick.ptpKick_diag"
    else "PTPPolicySubmission.correct_shave"
  else "PTPPolicySubmission.correct_exact"

theorem certificateName_of_grow (h : _root_.PTPPolicySubmission.resolvedOverflow = .grow) :
    _root_.PTPPolicySubmission.certificateName = "PTPPolicySubmission.correct_exact" := by
  unfold certificateName; rw [h]; rfl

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
