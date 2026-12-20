import ForShor.ShorVerification.Submission.PTPPolicyCheck
import ForShor.Emit.Json.Common
import ForShor.Emit.Reflect.AFPTPSymbolic
import ForShor.Emit.Reflect.AFRecords
import ForShor.ShorVerification.Submission.PTPPilotBound
import ForShor.ShorVerification.Submission.Policies.NonDyadicPtp
import ForShor.ShorVerification.Submission.Policies.RefPtp2048

/-!
# PhaseTripleProduct documents for the submission executable and menu pilot

`PTPPolicyCheck` checks the template. A pilot substitution must cite its own policy proofs.
The `.shave` document includes the symbolic rotation IR; a catalytic primitive also prints
the realized circuit's kick census, correctness citation and peak bound.

Exit status: 0 printed; 3 if the `.shave` IR extraction fails.
-/

open Lean (Json)
open Shor

namespace PolicySubmission.Policies.NonDyadicPtp

open Shor.Audit

theorem check : policy.check = true := by decide +kernel

theorem chain_exact : policy.chainContractsTight PTPPolicySubmission.target = true := by decide +kernel

theorem correct_shave (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (PTP.AF.ptpCorrect qs policy (PhaseProductLowerer.ofPolicyShaved PTPPolicySubmission.shavePP)
      check rfl AfPp2048.admissible) :=
  PTP.AF.ptpCorrect qs policy _ check rfl AfPp2048.admissible

theorem correct_kick (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    type_of% (PTP.AF.PTPKick.board_diag qs policy check) :=
  PTP.AF.PTPKick.board_diag qs policy check

#assert_axioms policy
#assert_axioms check
#assert_axioms chain_exact
#assert_axioms correct_shave
#assert_axioms correct_kick
#assert_axioms Shor.PTP.AF.PTPKick.board_peak
#assert_axioms Shor.PTP.AF.PTPKick.ptpKick_diag

end PolicySubmission.Policies.NonDyadicPtp

namespace PTPPolicySubmission

/-- One band, in the PhaseProduct document's spelling. -/
def bandJson (i : ℕ) (b : _root_.Shor.PTP.PTPBand) : Json :=
  Json.mkObj [
    ("index", (i : Json)),
    ("threshold", (b.threshold : Json)),
    ("k", (b.table.k : Json)),
    ("points", Json.arr (b.table.pts.map _root_.Shor.pointJson).toArray),
    ("ops", _root_.Shor.progJson b.table.ops)]

deriving instance DecidableEq for Operations.valid_ops, PTP.PTPTable, PTP.PTPBand, PTP.PTPPolicy

/-- A pilot can substitute a policy without rebuilding the template. Match the whole policy, not
just the point rule, and require both proofs about that very policy before naming their namespace. -/
private def checkedNamespace (P : PTP.PTPPolicy) : Option String :=
  let cite (ns : String) (_ : P.check = true) (_ : P.chainContractsTight target = true) := some ns
  open PolicySubmission.Policies in
  if h : P = policy then cite "PTPPolicySubmission" (h ▸ check) (h ▸ chain_exact)
  else if h : P = NonDyadicPtp.policy then
    cite "PolicySubmission.Policies.NonDyadicPtp" (h ▸ NonDyadicPtp.check) (h ▸ NonDyadicPtp.chain_exact)
  else if h : P = AfPtp2048.policy then
    cite "PolicySubmission.Policies.AfPtp2048" (h ▸ AfPtp2048.check) (h ▸ AfPtp2048.chain_exact)
  else if h : P = RefPtp2048.policy then
    cite "PolicySubmission.Policies.RefPtp2048" (h ▸ RefPtp2048.check) (h ▸ RefPtp2048.chain_exact)
  else none

/-- Only a checked, non-dyadic policy gets the general-point certificate. -/
def boardCheckFields (P : _root_.Shor.PTP.PTPPolicy) : List (String × Json) :=
  if P.allDyadic then [] else
    match checkedNamespace P with
    | none => []
    | some ns => [("board_check", Json.mkObj [
      ("point_rule", Json.str P.pointRuleLabel),
      ("theorem", Json.str s!"{ns}.check"),
      ("statement", Json.str s!"{ns}.policy.check = true"),
      ("checks", Json.str
        s!"{ns}.check and {ns}.chain_exact, by decide +kernel: every table passes the \
         PhaseTripleProduct contract, which names no point (3 k - 2 pairwise distinct points, ordered consumption, no \
         addScaled onto itself, the program returns to the start), and the exact-width threshold rule holds from 2048"),
      ("width", (_root_.PTPPolicySubmission.target : Json))])]

/-- The printed document. -/
def policyDoc (P : _root_.Shor.PTP.PTPPolicy) : Json :=
  let checks := match checkedNamespace P with
    | none => Json.mkObj [("status", Json.str "no kernel citation for this pilot policy")]
    | some ns => Json.mkObj [
      ("check", Json.str s!"kernel-checked at build time ({ns}.check): thresholds strictly decrease and every table passes the PTP contract"),
      ("threshold_rule", Json.str s!"kernel-checked at build time ({ns}.chain_exact): the exact-width threshold rule from 2048"),
      ("axioms", Json.str "propext, Classical.choice, Quot.sound only (#assert_axioms)"),
      ("not_proved", Json.str (if ns == "PTPPolicySubmission" then
        "the T count and the qubit count are counted by the boards' engine and are not proved in Lean (the correctness, the threshold rule and the peak bound are theorems at this policy)"
        else "the counts and the census are not proved by the policy checks"))]
  let doc := Json.mkObj [
    ("schema", Json.str "forshor.ptp-policy-submission/v1"),
    ("negation", _root_.Shor.negationMethodJson P.negation),
    ("bands", Json.arr (P.bands.zipIdx.map (fun p => bandJson p.2 p.1)).toArray),
    ("benchmark", Json.mkObj [("bits", (2048 : Json))]),
    ("checks", checks)]
  match boardCheckFields P with
  | [] => doc
  | fs => doc.mergeObj (Json.mkObj fs)

end PTPPolicySubmission

/-- **The values a PTP template resolves to** (`PTPPolicyCheck.lean`'s `resolved*`), as one record; `PTPCell.shipped`
is the template's own (what `forshor_ptp_policy_submission` runs, `PTPPolicyMain.lean`). -/
structure PTPCell where
  policy : _root_.Shor.PTP.PTPPolicy := _root_.PTPPolicySubmission.policy
  overflow : _root_.Shor.OverflowMode := _root_.PTPPolicySubmission.resolvedOverflow
  primitive : _root_.Shor.PrimitiveSynthesis := _root_.PTPPolicySubmission.resolvedPrimitive
  leaf : _root_.Shor.PhaseLeaf := _root_.PTPPolicySubmission.resolvedPhaseLeaf

/-- The template's own values. -/
def PTPCell.shipped : PTPCell := {}

/-- This proof belongs to the compiled grow template, not to any other pilot
policy or the ancilla-free circuit. It concerns widths, not the board T price. -/
def PTPCell.growShiftCitation (c : PTPCell) : Option String :=
  if c.overflow = .grow ∧ PTPPolicySubmission.resolvedOverflow = .grow ∧
      c.policy = PTPPolicySubmission.policy then some "PTPPolicySubmission.grow_shifts_fit"
  else none

theorem PTPCell.growShiftCitation_sound (c : PTPCell) (name : String)
    (cited : c.growShiftCitation = some name) :
    c.overflow = .grow ∧ c.policy.ShiftsFitX PTPPolicySubmission.target := by
  unfold growShiftCitation at cited
  split at cited
  · rename_i h
    refine ⟨h.1, ?_⟩
    rw [h.2.2]
    exact PTPPolicySubmission.grow_shifts_fit h.2.1 _ le_rfl
  · cases cited

/-- The reference rotations and the realized kick circuit have different correctness theorems. -/
def PTPCell.certificateName (c : PTPCell) : String :=
  match PTPPolicySubmission.checkedNamespace c.policy with
  | none => "none (unchecked pilot)"
  | some ns =>
    if c.overflow == .grow then
      if ns == "PTPPolicySubmission" then "PTPPolicySubmission.correct_exact" else "Shor.PTP.evalPhaseTight_correct"
    else if c.primitive != .rossSelinger then "Shor.PTP.AF.PTPKick.ptpKick_diag"
    else if ns == "PTPPolicySubmission" || ns == "PolicySubmission.Policies.NonDyadicPtp" then ns ++ ".correct_shave"
    else "Shor.PTP.AF.ptpCorrect"

open Shor.PTP.AF.PTPKick

/-- The v2 IR and census describe the rotation reference. The headline and nested figure
describe the realized kick circuit. No inference from the reference's touched-qubit bound. -/
def PTPCell.kickFields (c : PTPCell) (k : Shor.AF.KickDoc.PPKick) (plain : Json) : Json :=
  let ns := PTPPolicySubmission.checkedNamespace c.policy
  let covered := c.overflow == .shave && coversBoard k && ns.isSome &&
    c.primitive == .catalyticB2 && c.leaf == .rotations .rossSelinger
  let label := kickLabel k plain
  let synthesisNote := Json.mkObj [("argument", Json.str "every phase site is kicked; no rotation synthesis ancilla")]
  let label := if covered then label else label.mergeObj (Json.mkObj [
    ("theorem", Json.str "none (derived)"), ("lean_qubits_status", Json.str "derived"),
    ("qubits_status", Json.str "derived")])
  let block := kickJsonPTP c.leaf k
  let block := if covered then block else block.mergeObj (Json.mkObj [
    ("certificate", Json.mkObj [("status", Json.str "not covered by the pilot board specialization")])])
  let qubits := (block.getObjValD "qubits").mergeObj (Json.mkObj [
    ("status", label.getObjValD "lean_qubits_status"), ("theorem", label.getObjValD "theorem"),
    ("specialization", if covered then Json.str "Shor.PTP.AF.PTPKick.board_peak" else Json.null)])
  -- `lowerer` is the v2 IR reader's key for shave_ptp_ir; keep its scope explicit.
  Json.mkObj [
    ("circuit_lowerer", block.getObjValD "lowerer"),
    ("certificate", Json.str (if covered then c.certificateName else "none (uncovered kick)")),
    ("certificate_instance", if !covered then Json.null
      else if ns == some "PTPPolicySubmission" then Json.str "PTPPolicySubmission.correct_kick"
      else if ns == some "PolicySubmission.Policies.NonDyadicPtp" then
        Json.str "PolicySubmission.Policies.NonDyadicPtp.correct_kick"
      else Json.str "Shor.PTP.AF.PTPKick.board_diag"),
    ("lowerer_scope", Json.str "lowerer and pp_lowerer describe only shave_ptp_ir and shave_census (rotation reference); the realized lowerK stream uses shave_kick"),
    ("certificate_scope", if covered then Json.str "ptpKick_diag on catState with clean transient and carries; per-stream allowance, not a census or budget proof" else Json.null),
    ("qubit_label", label.mergeObj (Json.mkObj [
      ("design", Json.str "PhaseTripleProduct (PTPKick.circuitK)"), ("label", qubits.getObjValD "label"),
      ("convention", Json.str "board: a Toffoli takes no extra qubit; kick circuit peak"),
      ("lean_qubits_rule", Json.str "3n + 1 + catalyst + carries"),
      ("synthesis_ancilla", (label.getObjValD "synthesis_ancilla").mergeObj synthesisNote),
      ("mixed_fallback", (label.getObjValD "mixed_fallback").mergeObj synthesisNote),
      ("lowerer", block.getObjValD "lowerer")])),
    ("shave_kick", block.mergeObj (Json.mkObj [("qubits", qubits)]))]

/-- The program of `forshor_ptp_policy_submission`, at `c`. -/
def ptpMainWith (c : PTPCell) : IO UInt32 := do
  let mut doc := _root_.PTPPolicySubmission.policyDoc c.policy
  if let some citation := c.growShiftCitation then
    let checks := (doc.getObjValD "checks").mergeObj (Json.mkObj [
      ("grow_shift_fit", Json.mkObj [
        ("theorem", Json.str citation), ("max_width", (PTPPolicySubmission.target : Json)),
        ("scope", Json.str "exact grow widths, all selected shrinking nodes; no T price")])])
    doc := doc.mergeObj (Json.mkObj [("checks", checks)])
  -- `.shave` adds the ancilla-free keys (`schema`, `lowerer`, `shave_census` at the board's top call, the symbolic
  -- `shave_ptp_ir`, `Reflect/AFPTPSymbolic.lean`);
  -- the grow census has no authority over that IR.
  if c.overflow == .shave then
    match _root_.Shor.AFPTPSym.shaveJsonSym _root_.PTPPolicySubmission.shavePP c.policy
        c.certificateName 2048 with
    | .ok kvs =>
        -- the PTP board's qubit label (`AFRecords.ptpLabel`: at most 3n used qubits; MF + 1, derived)
        let rm := match c.leaf with | .rotations m => m | _ => .rossSelinger
        doc := doc.mergeObj (Json.mkObj (kvs ++ [("qubit_label",
          _root_.Shor.PTP.AF.PTPKick.plainLabel (_root_.Shor.AFSym.ptpLabel rm))]))
        -- a catalytic primitive: the kick-form PTP (`PTP.AF.PTPKick`, lane B), its `shave_kick` block at δ = 1e-2
        if c.primitive != .rossSelinger then
          match _root_.Shor.PTP.AF.PTPKick.ptpKick c.policy _root_.PTPPolicySubmission.shavePP c.primitive c.leaf 2048 with
          | some k => doc := doc.mergeObj (c.kickFields k (doc.getObjValD "qubit_label"))
          | none =>
              IO.eprintln "forshor_ptp_policy_submission: no kick gradient within 64 bits fits the rounding claim at δ = 1e-2 (R:shave-kick-budget)"
              return 3
    | .error e =>
        IO.eprintln s!"forshor_ptp_policy_submission: shave_ptp_ir extraction failed: {e}"
        return 3
  IO.println (_root_.Shor.PhaseLeaf.attestWith c.leaf
    c.primitive .ptp doc).pretty
  return 0
