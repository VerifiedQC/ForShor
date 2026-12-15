import ForShor.ShorVerification.Submission.PolicyCheck
import ForShor.Emit.Json.Common
import ForShor.Emit.Symbolic.ExactWidthJson
import ForShor.Emit.Balanced.Verify
import ForShor.Emit.Reflect.PolicyReadout
import ForShor.Emit.Reflect.AFShorDoc
import ForShor.Emit.Reflect.AFFullDoc
import ForShor.Emit.Reflect.AFLeafCharge
import ForShor.Emit.Reflect.AFQuotient
import ForShor.Emit.Reflect.AFQuotientKick
import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFKickBoardDoc

/-!
# `forshor_policy_submission`: what a policy submission hands over

`PolicyMain.lean` runs `policyMainFull`. `PolicyMainCore.lean` runs the shared path below without the
hybrid extension. The core routes the hybrid and, under `.shave`, J5 drivers and banded QFTs to
`forshor_policy_submission` (exit 2, routing diagnostic on stderr, no document).

Under `.shave` the document is `forshor.shave/v2`. The default `.grow` path prints one
`forshor.policy-submission/v1` JSON document on stdout: the bands
in width order, the IR a resource estimator reads, the fixed precision, and
the trial count the score is multiplied by.

Unlike [`Main.lean`](Main.lean), this executable extracts the IR and runs
the evaluation tier itself, natively, before anything is printed.
Everything else it reports as established was established by
`lake build PolicySubmission`: C1–C4 per band by Lean's kernel on the proofs
in `PolicyTemplate.lean`, the thresholds' strict decrease by `decide`, and the
absence of `native_decide`/`sorry` among them by `#assert_axioms`. So the CI
line is

```bash
lake build PolicySubmission && lake exe forshor_policy_submission > policy.json
```

with `&&`: if any band is inadmissible the build fails and this never runs,
and if the IR is not well formed or the evaluation tier fails this prints
nothing on stdout and exits `1`.

The IR is extracted at run time (compiled, heartbeat limit off) with the same
extractor `PolicyCheck.lean` used to run at build time, which refused `k ≥ 5`
tables and most multi-band policies.

Every document (all flags) also names the policy's negation method (`negation`: `oneQubit`, or `scratch` if
the template sets `negation := .scratch`), the charge of one `Negate` under it (`negate_charge`) and under
each method (`negate_charge_by_method`). The method changes the resource estimate a consumer makes, not
the IR.

## Flags

* none: the policy as submitted, on its width rule (the scan unless the
  template sets `widthRule`), checked by `Shor.Reflect.policySubmissionChecks`.
  The output's `ir` is the document upstream ForShor printed.
* `--exact-widths`: the same bands on the exact width rule
  (`WidthRule.exact`): the compiler grows each level's registers to the least
  width holding every value the table reaches, and the `ir` gains
  `width_rule` (the rule a consumer evaluates `nextWidth` with). The templates
  are the same; the evaluation tier compiles the real circuit at exact widths.
* `--probe-exact`: probe thresholds where the policy's own width rule shrinks
  each table (`policySubmissionChecksOwnRuleProbe`) rather than where the scan
  does. Deeper and much slower; the same checks on the same IR.
* `--probe-scan`: accepted, does nothing (it is the default).
 * `--balanced`: implies `--exact-widths`; also runs the balanced tier, and
   prints the balanced document as `ir` and the policy's own as `ir_unbalanced`.
 * `--readout coherent|semiclassical`: override the saved choice for a local preview.
    With no flag, use `PolicySubmission.submittedDesign` (coherent when omitted).
 * `--readout submitted`: use the saved choice and report it as `submitted_readout`
   for the verifier. This mode and semiclassical readout require `--balanced`.
 * `submittedComparator := .hrsPPHybrid`, `submittedHybridApproxCT` and a non-default
   `submittedScaledCatalyticRoute` (refused at build time until the hybrid is priced) require
   `--balanced --readout submitted`; when declared they are reported as `submitted_comparator`,
   `submitted_hybrid_approx_ct` and `submitted_scaled_catalytic_route`. Omitted, `.scratch`, a
   declaration that cuts nothing, or route A: no key.
   `submittedHybridStep3 := .flagCarry` (only with the hybrid, kernel rule `step3NeedsHybrid`) is
   reported as `submitted_hybrid_step3`; omitted or `.borrowedHelper`: no key.
 * `submittedPhaseLeaf`: a `rotations` leaf other than the default, or a `cma` leaf, requires
   `--balanced --readout submitted` and is reported as `submitted_phase_leaf`
   (`forshor.phase-leaf/v1`); `.uniform` is `submittedPrimitive := .catalyticB2` and prints exactly its
   `submitted_primitive` object; omitted or the default: no key.
* `--width-table`: print the compiler's widths per band on the chosen rule
  (not a submission document; no extraction, no checks).

`extraction` in the output records the rule and the probe tier that ran.

## What the `ir` field holds

One dispatcher per phase-product flavour, one body template per band, and
the shared `qft`/`shor_gate`/`shor`/leaf templates. The dispatcher is the
entry point and carries the policy's own guard chain, so a consumer
instantiates `phase_product` at a width and the document routes it to the
band that covers it.

The width oracles a consumer must supply are **the same ten names, with the
same arities**, as for a single-table document: `Policy.reserveNeed P` is
already a function of the operand widths alone, and `nextWidth` is evaluated
by a band body only where the dispatcher sent it. One index convention does
change, and `IR/README.md` records it: `coeff`'s point index is a position
in the bands' interpolation points *concatenated*, band 0 first, because two
bands with different `k` would otherwise both emit `coeff 0` meaning
different numbers.

The `bands[].shrinks` flag is the advisory check from
[`PolicyDecide.lean`](PolicyDecide.lean), reported per band: `false` marks a
band that is selected but declines to recurse somewhere in its own range.
It is a performance warning and never an admissibility failure, so it is
reported rather than enforced.

Nothing in this file is edited by a submitter; it reads `policy` from
`PolicyTemplate.lean`.
-/

-- `2 ^ 2047` and `2 ^ 2048` are the point of this file, so the elaborator's
-- warning that it declined to evaluate an exponent above 256 is noise here.
set_option exponentiation.threshold 4096

open Lean (Json)
open Shor

namespace PolicySubmission

/-- The representative benchmark modulus, as in `Main.lean`:
`submissionTrialCount` is constant across `[2^2047, 2^2048)`, so one member
of the range stands for all of it. -/
def benchmarkModulus : ℕ := 2 ^ 2047

theorem benchmarkModulus_is2048Bit : Is2048Bit benchmarkModulus :=
  ⟨le_refl _, Nat.pow_lt_pow_right (by norm_num) (by norm_num)⟩

/-- The number of independent runs the score is computed over. Backed by
`Shor.submissionTrialCount_correct`, whose hypothesis
`benchmarkModulus_is2048Bit` discharges. -/
def benchmarkTrialCount : ℕ := _root_.Shor.submissionTrialCount benchmarkModulus

/-- Big naturals go out as strings: `submissionPrecision` is a 46-digit
number and JSON consumers routinely parse numbers as doubles. -/
def natStr (n : ℕ) : Json := Json.str (toString n)

/-- Width range of the `ir.width_rule` tables (covers every phase-product and
QFT width of the 2048-bit reference run; other widths: the rows and formula). -/
def widthTableMax : ℕ := 2560

/-- One band: the width it takes over at, its table, and the advisory shrink
flag for the range it covers. `index` is the band's position in the policy,
which is what `Shor.Policy.bandShrinks` is keyed on. -/
def bandJson (s : ShorPolicySubmission) (i : ℕ) (b : ℕ × ShorLoweringSetup) : Json :=
  Json.mkObj [
    ("index", (i : Json)),
    ("threshold", (b.1 : Json)),
    ("k", (b.2.k : Json)),
    ("points", Json.arr (b.2.pts.map _root_.Shor.pointJson).toArray),
    ("ops", _root_.Shor.progJson b.2.ops),
    ("shrinks", Json.bool (_root_.Shor.Policy.bandShrinks s.policy i))
  ]

/-- The negation method the policy names, the charge of one `Negate` under it, and the charge under each
method (so a consumer can compare, or re-price under the other). `negation` is the field a resource
estimate must be made under; the IR is the same for both methods. -/
def negationFields (s : ShorPolicySubmission) : List (String × Json) :=
  [("negation", _root_.Shor.negationMethodJson s.negation),
   ("negate_charge", _root_.Shor.negateChargeJson s.negation),
   ("negate_charge_by_method", Json.mkObj
      [(_root_.Shor.negationMethodStr .oneQubit, _root_.Shor.negateChargeJson .oneQubit),
       (_root_.Shor.negationMethodStr .scratch, _root_.Shor.negateChargeJson .scratch)])]

/-- For a policy with a point other than `0`, `∞`, `±2^e`, `±1/2^e`: what `board_check`
(`PolicyCheck.lean`) kernel-checked, and the exact ladder it is about (`Shor.Board.ladder` at the
board width). A dyadic policy gets no field, so its document is unchanged. -/
def boardCheckFields (s : ShorPolicySubmission) : List (String × Json) :=
  if _root_.Shor.Board.allDyadic s.policy then [] else
    [("board_check", Json.mkObj [
      ("point_rule", Json.str (_root_.Shor.Board.pointRuleLabel s.policy)),
      ("theorem", Json.str "PolicySubmission.board_check"),
      ("statement", Json.str "Shor.Board.obligation PolicySubmission.policy.policy = true"),
      ("checks", Json.str
        "Shor.Board.generalCheck at the board width, by decide +kernel: every band's table passes STO's \
         per-table contract without validPoint? (Shor.Board.tableCheckGeneral_iff_framework), the \
         exact-width threshold rule holds (Shor.Board.chainContractsTight_iff_reach) and the compiler's \
         exact widths are the board's on the ladder (Shor.Board.widthsAgree)"),
      ("width", (_root_.Shor.Board.boardWidth : Json)),
      ("exact_ladder", Json.arr ((_root_.Shor.Board.ladder s.policy _root_.Shor.Board.boardWidth).map
        fun r => Json.mkObj [("width", (r.1 : Json)),
          ("k", match r.2 with
            | some k => (k : Json)
            | none => Json.null)]).toArray)])]

/-- The document with `boardCheckFields` added; the document itself when there are none. -/
def boardAttest (s : ShorPolicySubmission) (doc : Json) : Json :=
  match boardCheckFields s with
  | [] => doc
  | fs => doc.mergeObj (Json.mkObj fs)

def policySubmissionJson (s : ShorPolicySubmission) (doc : _root_.Shor.IR.Doc) : Json :=
  Json.mkObj <| negationFields s ++ [
    ("schema", Json.str "forshor.policy-submission/v1"),
    ("bands", Json.arr (s.bands.zipIdx.map (fun p => bandJson s p.2 p.1)).toArray),
    ("leaf", Json.str
      s!"widths below the last threshold use the schoolbook leaf; with these bands that is \
         n < {(s.bands.map Prod.fst).getLast?.getD 0}"),
    ("precision", Json.mkObj [
      ("m", natStr _root_.Shor.submissionPrecision),
      ("m_expr", Json.str "2^150 - 3 (Reference.m2048)"),
      ("eta", Json.str "2^-150")
    ]),
    ("benchmark", Json.mkObj [
      ("bits", (2048 : Json)),
      ("modulus_expr", Json.str "2^2047 (representative: trial_count is constant on [2^2047, 2^2048))"),
      ("trial_count", natStr benchmarkTrialCount)
    ]),
    ("score", Json.str
      "trial_count × (single-run gate count of the IR below, as measured by Qualtran). \
       The gate count is not computed in Lean."),
    ("checks", Json.mkObj [
      ("side_conditions", Json.str
        "per band: C1 length, C2 det ≠ 0 (proved from pairwise projective distinctness), \
         C3 ordered point consumption + safe adds, C4 returns to start — all four proved \
         for every band in Submission/PolicyTemplate.lean by the submitter and reduced by \
         Lean's kernel at build time"),
      ("sorted", Json.str
        "ShorPolicySubmission.sorted: the thresholds strictly decrease, closed by decide. \
         This is the only obligation a policy adds on top of its bands' own C1-C4, and it \
         is what makes band i cover [t_i, t_{i-1}) literally"),
      ("axioms", Json.str
        "#assert_axioms _root_.PolicySubmission.policy in Submission/PolicyCheck.lean: fails the \
         build on native_decide (its compiled-evaluator axiom), sorry (sorryAx) or any declared axiom, \
         so every band's side conditions really did go through the kernel"),
      ("correctness", Json.str
        "Shor.policy_submission_correct: proved once, generic in the policy; no \
         per-submission proof. Shor.submission_correct is the one-band case at threshold 0"),
      ("ir_agreement", Json.str
        "Shor.Reflect.policySubmissionChecks (probe design): the document is well formed \
         and its two dispatchers are exactly dispatcherTemplate of this policy (routing proved: \
         Emit/Symbolic/Dispatcher.lean). The sampled checks run on the PROBE submission - the \
         same band setups in the same order (so the same band bodies and coeff offsets) at the \
         smallest strictly decreasing thresholds where each band's table shrinks (a band whose \
         table never shrinks is probed at the leaf) - with the \
         dispatchers rebuilt for it: each band body one level deep at its probe threshold \
         (child calls as the compiler's phase-product leaves, width and capacity arguments \
         checked against the registers passed) = the compiler's one-level step; full-depth \
         instantiate = real compiled circuit at the probe ladder widths within the leaf budget, \
         in both reserve regimes; odd qft widths straddling the lowest probe threshold; the \
         leaves; and the reference Shor instances. Evaluated natively by this executable, which \
         prints this document only if the check is true. Cost depends on the tables only, not on \
         the submission's thresholds."),
      ("ir_not_proved", Json.str
        "the IR is NOT proved equal to the circuit at every width; the line above is \
         evaluation at sampled widths, not a theorem. What IS proved is that the emitted \
         guard chain picks the same band as ShorLoweringPolicy.choose at every width \
         (Shor.IR.dispatcherCallAt_dispatcherTemplate)."),
      ("shrink_advisory", Json.str
        "bands[].shrinks is Shor.Policy.bandShrinks: does this band's table shrink the \
         operand width at every width the band covers? false means the recursion falls \
         through to the schoolbook leaf somewhere in the band's own range, so the band is \
         dead weight there. A performance warning, NOT an admissibility condition - the \
         policy is correct either way")
    ]),
    ("provenance", Json.str
      "extracted by reflection from the named constants in Submission/PolicyTemplate.lean; \
       trusted: translation table and Lean normalisation; checked: instantiate = real term \
       at the listed widths; not a theorem. The dispatcher is built from the policy's own \
       bands rather than extracted, and is proved to agree with ShorLoweringPolicy.choose."),
    ("ir", match s.widthRule with
      | .scan => _root_.Shor.IR.docJson doc
      | .exact => (_root_.Shor.IR.docJson doc).mergeObj
          (Json.mkObj [("width_rule", _root_.Shor.policyWidthRuleJson s widthTableMax)]))
  ]

end PolicySubmission

open Lean Meta in
/-- Constants `isDefEq`/`whnf` must not unfold during run-time extraction.

The extractor translates each of these *by name* into an opaque IR call
(`nextWidth`, `reserveNeed_x/z`, …) before any reduction
(`Emit/Reflect/Extract.lean`, `translateW`). But `Registry.lookupWidth` /
`lookupReg` compare candidate terms by `isDefEq`, and a failing comparison
unfolds them: on a concrete `k = 4..6` table that is a symbolic evaluation of
the width scan over every operation, through `match` reduction (the heartbeat
wall; profiled: `whnfEasyCases`/`reduceMatcher` under `lookupWidth`). Keeping
them folded makes `isDefEq` decide by their arguments, which is what the
by-name translation assumes anyway. -/
def extractOpaqueNames : List Name :=
  [``Shor.scanNeededWidths, ``Shor.scanNeededWidthsAux, ``Shor.nextSignedWidth,
   ``Shor.commonNeededWidth, ``Shor.updateWidthState, ``Shor.mergeNeededWidths,
   ``Shor.RecursivePhaseWorkspace.nextWidth, ``Shor.RecursivePhaseWorkspace.reserveNeed,
   ``Shor.Policy.reserveNeed, ``Shor.neededWidthsBy, ``Shor.nextSignedWidthBy,
   ``Shor.RecursivePhaseWorkspace.nextWidthBy, ``Shor.RecursivePhaseWorkspace.immediateNeedBy]

open Lean Meta in
def extractCanUnfold (cfg : Meta.Config) (info : ConstantInfo) : CoreM Bool := do
  if extractOpaqueNames.contains info.name then return false
  canUnfoldDefault cfg info

open Lean in
/-- The environment of `PolicyCheck` (about 4190 modules), imported by the first extraction and kept for
the rest of the process. An extraction starts from this value each time and never writes back to it, so
a second attempt sees what the first did. -/
initialize policyCheckEnv : IO.Ref (Option Environment) ← IO.mkRef none

open Lean Meta in
/-- The IR, extracted at run time: the same extractor (`Shor.Reflect.buildPolicyDoc`)
`PolicyCheck.lean` used to run at build time, compiled, with the heartbeat
limit off and bounded registry lookups, against the environment of the oleans
`lake build PolicySubmission` produced. It reads the template's policy as
submitted; the templates do not depend on the width rule (only the width
oracles' values do). -/
private unsafe def runPolicyExtraction (extract : Expr → MetaM α) : IO (Except String α) := do
  try
    enableInitializersExecution
    _root_.Shor.Reflect.enableBoundedLookups
    -- imported once per process: the retry at the full lookup budget reads the same environment
    let env ← match ← policyCheckEnv.get with
      | some env => pure env
      | none =>
          initSearchPath (← findSysroot)
          let env ← importModules #[{module := `ForShor.ShorVerification.Submission.PolicyCheck}] {}
            (trustLevel := 0) (loadExts := true)
          policyCheckEnv.set (some env)
          pure env
    let coreCtx : Core.Context :=
      { fileName := "<extract_policy_ir>", fileMap := FileMap.ofString "", maxHeartbeats := 0 }
    let polE := mkApp (mkConst ``_root_.Shor.ShorPolicySubmission.policy)
      (mkConst ``_root_.PolicySubmission.policy)
    let metaCtx : Meta.Context := { customCanUnfoldPredicate? := some extractCanUnfold }
    let (doc, _) ← ((extract polE).run' metaCtx).toIO
      coreCtx { env := env }
    return .ok doc
  catch e =>
    return .error (toString e)

unsafe def extractPolicyDoc : IO (Except String _root_.Shor.IR.Doc) :=
  runPolicyExtraction (_root_.Shor.Reflect.buildPolicyDoc _root_.PolicySubmission.policy)

private unsafe def extractWithReadout (measured : Bool) :
    IO (Except String (_root_.Shor.IR.Doc × Option _root_.Shor.IR.Template)) := do
  if measured then
    runPolicyExtraction fun polE => do
      let doc ← _root_.Shor.Reflect.buildPolicyDoc _root_.PolicySubmission.policy polE
      let round ← _root_.Shor.Reflect.extractPolicyReadoutRound polE
      pure (doc, some round)
  else
    return (← extractPolicyDoc).map (fun doc => (doc, none))

/-- The balanced splice (`Emit/Balanced/`): `ir` := the balanced document
(`shor` retargeted to `balanced_(c)phase_product`), `ir_unbalanced` := the
policy's own document, both carrying `width_rule`; `balanced` := rule,
theorems, the balanced evaluation tier's record. -/
def balancedFields (s : ShorPolicySubmission) (doc : _root_.Shor.IR.Doc)
    (sites : List (Bool × ℕ × ℕ × Bool)) : List (String × Json) :=
  let wr := Json.mkObj [("width_rule", _root_.Shor.policyWidthRuleJson s _root_.PolicySubmission.widthTableMax)]
  let siteJson (r : Bool × ℕ × ℕ × Bool) : Json :=
    Json.mkObj [("agrees", Json.bool r.1), ("xw", (r.2.1 : Json)), ("zw", (r.2.2.1 : Json)),
      ("split_taken", Json.bool r.2.2.2)]
  [("ir", (_root_.Shor.IR.docJson (_root_.Shor.IR.Balanced.balanceDoc doc)).mergeObj wr),
   ("ir_unbalanced", (_root_.Shor.IR.docJson doc).mergeObj wr),
   ("balanced", Json.mkObj [
      ("rule", Json.str "Shor.Balanced.defaultRule: s = min width, L = max width; if s < 2 or L = s: unchanged; if 2L <= 3s: pad the small operand to L (one product at L x L); else B = ceil(L/s) blocks, B-1 low blocks of width s-1 zero-extended to t, top block L-(B-1)(s-1), all products at t = max s top, block i at angle phi*2^(i(s-1)); applied only if fitsB (existing reserves suffice), else the original site"),
      ("correctness", Json.str "Shor.Balanced.Policy.lowerGate_balance_correctness, Shor.Balanced.balancedShorImplementation (kernel-checked, generic in the policy)"),
      ("ir_agreement", Json.str "Shor.Reflect.Balanced.balancedChecks (evaluation, not a theorem)"),
      ("widths", Json.str "the equal-width core runs at the post-balance operand widths, so nextWidth (exact) is evaluated there"),
       ("sites_2048", Json.arr (sites.map siteJson).toArray)])]

private def semiclassicalJson (s : ShorPolicySubmission) (doc : _root_.Shor.IR.Doc)
    (base : Json) : Json :=
  let width := Json.mkObj [("width_rule", _root_.Shor.policyWidthRuleJson s _root_.PolicySubmission.widthTableMax)]
  let checks := (base.getObjVal? "checks").toOption.getD (Json.mkObj [])
  base.mergeObj (Json.mkObj [
    ("schema", Json.str "forshor.policy-submission-semiclassical/v1"),
    ("readout", _root_.Shor.Reflect.Readout.scheduleJson),
    ("ir", (_root_.Shor.IR.docJson doc).mergeObj width),
    ("score", Json.str "trial_count × single-run gate count of the measured schedule and its arithmetic IR; not computed in Lean."),
    ("checks", checks.mergeObj (Json.mkObj [
      ("correctness", Json.str "Shor.policy_submission_correct_semiclassical_balanced; same declared success bound and trial count"),
      ("ir_agreement", Json.str "Shor.Reflect.Readout.check: measured circuit agreement at the reference probes; Shor.Reflect.Balanced.balancedChecks: balanced arithmetic, including shallow 2048-bit probes"),
      ("ir_not_proved", Json.str "Agreement with the emitted measured IR is checked at sampled instances, not proved for all widths.")])),
    ("provenance", Json.str "Arithmetic reflected from the submitted policy; the compact measured schedule is expanded only in the reference probes.")])

/-- `--width-table`: no extraction, no checks; the compiler's own widths on the
submission's width rule, for a consumer's cross-check (NOT a submission
document): per band `nextWidthBy` and the policy's `reserveNeed` on the
diagonal `1..4400`, at `qft`'s split pairs `(v/2+1, v-v/2+1)` for `v ≤ 4400`,
and at the rectangular sites of the 2048-bit reference run. -/
def widthTableJson (s : ShorPolicySubmission) : Json :=
  let rect : List (ℕ × ℕ) := [(2049, 2348), (2348, 2050), (2348, 4399), (2050, 2348), (2348, 2049), (4399, 2348)]
  let qftPairs := (List.range 4400).map fun i => let v := i + 1; (v / 2 + 1, v - v / 2 + 1)
  let diag := (List.range 4400).map fun i => (i + 1, i + 1)
  let row (p : ℕ × ℕ) : Json :=
    let need := Policy.reserveNeed s.policy p.1 p.2
    Json.arr (#[(p.1 : Json), (p.2 : Json)] ++
      (s.bands.map fun b => (RecursivePhaseWorkspace.nextWidthBy s.widthRule b.2.ops p.1 p.2 : Json)).toArray ++
      #[(need.1 : Json), (need.2 : Json)])
  Json.mkObj [("schema", Json.str "forshor.width-table/v1 (not a submission)"),
    ("width_rule", Json.str (match s.widthRule with | .scan => "scan" | .exact => "exact")),
    ("columns", Json.str "xw, zw, nextWidth per band (band order), reserveNeed_x, reserveNeed_z"),
    ("bands", Json.arr (s.bands.map fun b => Json.mkObj [("threshold", (b.1 : Json)), ("k", (b.2.k : Json)),
      ("ops", _root_.Shor.progJson b.2.ops)]).toArray),
    ("rows", Json.arr ((diag ++ qftPairs ++ rect).map row).toArray)]

/-- The `hybrid` block (`ForShor/Extensions/HRSHybrid/`), merged only when the submission declares
`submittedComparator := .hrsPPHybrid`; `none` returns `out` unchanged. -/
def withHybrid (hybrid : Option (ShorPolicySubmission → _root_.Shor.IR.Doc → Bool → IO (Except String Json)))
    (s : ShorPolicySubmission) (ref : _root_.Shor.IR.Doc) (measured : Bool) (out : Json) :
    IO (Except String Json) := do
  match hybrid with
  | none => return .ok out
  | some ext =>
    let t0 ← IO.monoMsNow
    match ← ext s ref measured with
    | .error e => return .error s!"hybrid tier FAILED: {e}"
    | .ok blk =>
      IO.eprintln s!"forshor_policy_submission: hybrid tier passed in {(← IO.monoMsNow) - t0} ms"
      return .ok (out.mergeObj blk)

/-- One attempt at the current `Shor.Reflect.lookupBudget`: extract the IR, check it
(well-formedness, then the evaluation tier; with `--balanced` also the balanced
tier). `.ok` is the document to print; `.error` is why it was refused. Progress
goes to stderr. -/
unsafe def attempt (s : ShorPolicySubmission) (exact balanced probeOwnRule : Bool)
    (measured : Bool := false)
    (hybrid : Option (ShorPolicySubmission → _root_.Shor.IR.Doc → Bool → IO (Except String Json)) := none) :
    IO (Except String Json) := do
  let budget ← _root_.Shor.Reflect.lookupBudget.get
  let t0 ← IO.monoMsNow
  match ← extractWithReadout measured with
  | .error e => return .error s!"IR extraction FAILED: {e}"
  | .ok (doc, round) =>
    let t1 ← IO.monoMsNow
    let nto ← _root_.Shor.Reflect.lookupTimeouts.get
    -- no lookup timed out: no retry can follow (`retryCanHelp`), so do not keep the environment through the tiers
    if nto == 0 then policyCheckEnv.set none
    IO.eprintln s!"forshor_policy_submission: IR extracted at run time in {t1 - t0} ms; bounded registry lookups that timed out: {nto} (budget {budget})"
    if !(_root_.Shor.IR.Doc.wellFormed doc) then
      return .error "extracted IR is NOT well formed"
    let tierOK := if probeOwnRule then _root_.Shor.Reflect.policySubmissionChecksOwnRuleProbe s doc
      else _root_.Shor.Reflect.policySubmissionChecks s doc
    if !tierOK then
      let tier := if probeOwnRule then "policySubmissionChecksOwnRuleProbe" else "policySubmissionChecks"
      return .error s!"evaluation tier FAILED (Shor.Reflect.{tier} policy doc = false)"
    let t2 ← IO.monoMsNow
    IO.eprintln s!"forshor_policy_submission: evaluation tier passed in {t2 - t1} ms"
    let base := (_root_.PolicySubmission.policySubmissionJson s doc).mergeObj (Json.mkObj
        [("extraction", Json.mkObj [("where", Json.str "run time, compiled"),
          ("width_rule", Json.str (if exact then "exact (--exact-widths)" else "scan")),
          ("lookup_timeouts", (nto : Json)),
          ("lookup_budget", (budget : Json)),
          ("probe_thresholds", Json.str (if probeOwnRule then "where the policy's own width rule shrinks each table (--probe-exact)"
             else "where the scan shrinks each table (the default)")),
          ("note", Json.str "a timed-out registry isDefEq counts as no match and falls back to structural translation; the evaluation tier above checked the result")])])
    if balanced then
      let (ok, sites) := _root_.Shor.Reflect.Balanced.balancedChecks s doc
      let t3 ← IO.monoMsNow
      if !ok then
        return .error "balanced tier FAILED"
      IO.eprintln s!"forshor_policy_submission: balanced tier passed in {t3 - t2} ms"
      if let some round := round then
        let measuredDoc := _root_.Shor.Reflect.Readout.arithmeticDoc doc round
        match _root_.Shor.Reflect.Readout.check s measuredDoc with
        | .error e => return .error e
        | .ok () =>
          IO.eprintln "forshor_policy_submission: semiclassical IR agreement passed"
          withHybrid hybrid s measuredDoc true (semiclassicalJson s measuredDoc base)
      else
        withHybrid hybrid s (_root_.Shor.IR.Balanced.balanceDoc doc) false
          (base.mergeObj (Json.mkObj (balancedFields s doc sites)))
    else
      return .ok base

/-- Whether the retry at `lookupDefEqBudgetFull` can end differently from the attempt that failed, given how
many registry comparisons ran out of budget in it. The budget is read only by those comparisons
(`Shor.Reflect.boundedIsDefEq`), and the extraction is deterministic, so with none timed out the retry would
redo the same computation and fail the same way. Pure, so `PolicyTests` can pin it. -/
def retryCanHelp (timedOut : Nat) : Bool := timedOut != 0

/-- The command-line preconditions of the opt-in designs, as `some message` for a refusal (exit 2).
The declaration-only preconditions (`fullRun_attestable`, `fullRun_primitive_exclusive`,
`fullRun_semiclassical`) are already kernel-checked by `PolicyCheck`, so only flags are tested
here. Pure, so `PolicyTests` can pin every refusal. -/
def optInRefusal (fullRun : _root_.Shor.FullRunDesign) (primitive : _root_.Shor.PrimitiveSynthesis)
    (submitted balanced exact widthTable : Bool) : Option String :=
  if fullRun != .reference && (!submitted || !balanced || widthTable) then
    some "full-run synthesis requires saved semiclassical readout and --balanced --readout submitted"
  else if primitive != .rossSelinger && (!exact || widthTable) then
    some "primitive synthesis requires exact widths and a checked policy export"
  else none

/-- The command-line preconditions of the comparator opt-ins, as `some message` for a refusal (exit 2),
like `optInRefusal` and kept separate from it so that its signature and callers are unchanged. The
declaration-only rules (`comparator_*`, `approx_ct_*`) are kernel-checked by `PolicyCheck`. The hybrid
route is the balanced one (exact widths and the balanced tier) and records the saved readout, either
readout. `route` is last and defaulted, so the earlier callers are unchanged. Pure, so `PolicyTests`
can pin every refusal. -/
def comparatorOptInRefusal (comparator : _root_.Shor.ComparatorChoice)
    (approxCT : Option _root_.Shor.HybridApproxCT) (submitted balanced widthTable : Bool)
    (route : _root_.Shor.ScaledCatalyticRoute := .inPlaceMultiply) : Option String :=
  if comparator != .scratch && (!submitted || !balanced || widthTable) then
    some "the HRS-PP-hybrid comparator requires --balanced --readout submitted and cannot be used with --width-table"
  else if approxCT.isSome && (!submitted || !balanced || widthTable) then
    some "the hybrid approximate CT requires --balanced --readout submitted and cannot be used with --width-table"
  else if route != .inPlaceMultiply && (!submitted || !balanced || widthTable) then
    some "the catalytic a = -M route requires --balanced --readout submitted and cannot be used with --width-table"
  else none

/-- The command-line preconditions of the PhaseProduct leaf, as `some message` for a refusal (exit 2). A
`rotations` or `cma` leaf is a choice on the full run, so it is printed on the readout route, as a full-run
design is; `uniform` is `catalyticB2` and is held to the primitive's precondition by `optInRefusal`
(through `PhaseLeaf.effectivePrimitive`). Pure, so `PolicyTests` can pin every refusal. -/
def leafOptInRefusal (leaf : _root_.Shor.PhaseLeaf) (submitted balanced widthTable : Bool) : Option String :=
  if !leaf.isDefault && !leaf.isUniform && (!submitted || !balanced || widthTable) then
    some "a rotations, cma or signedProduct PhaseProduct leaf requires --balanced --readout submitted and cannot be used with --width-table"
  else none

/-- The approximate-QFT driver is priced on the readout route only, as the hybrid is. -/
def aqftOptInRefusal (aqft : Option _root_.Shor.AqftDriver) (submitted balanced widthTable : Bool) :
    Option String :=
  if (_root_.Shor.AqftDriver.canon aqft).isSome && (!submitted || !balanced || widthTable) then
    some "the approximate-QFT driver requires --balanced --readout submitted and cannot be used with --width-table"
  else none

/-- Declare the full-run selection in `doc` (a submitter declaration, not a Lean-certified claim). `reference` is "no design at all": no key, not an
empty design object. A qualified selection names its `profile`; an unqualified one carries its
`design` body. They are alternatives, exactly one, as the consumer requires
(`evaluation/export_v2/full_run_design.py` `design_of`: both at once is `profile-and-design`).
On the coherent readout an exponent-only design carries its body too (`FullRunDesign.coherentBody?`,
the coherent-readout exponent family); `readout` is last and defaulted, so the earlier callers are unchanged.
`besideLeaf` (`PhaseLeaf.keepsRossSelingerSteps`: a declared leaf that names the steps, or the `catalyticB2` primitive) keeps an explicit Ross–Selinger
step in the body, where it is an override of the leaf or of the primitive (`FullRunDesign.bodyBesideLeaf?`); it is last and
defaulted, so without a leaf the document is the one printed before. -/
def attestFullRun (fullRun : _root_.Shor.FullRunDesign) (doc : Json)
    (readout : SubmissionReadout := .semiclassical) (besideLeaf : Bool := false) : Json :=
  let sel (k : String) (v : Json) := doc.mergeObj (Json.mkObj [("submitted_full_run", Json.mkObj [
    ("schema", Json.str "forshor.full-run-selection/v1"), (k, v)])])
  let body := (if besideLeaf then fullRun.bodyBesideLeaf? else fullRun.body?)
    <|> (if readout == .coherent then fullRun.coherentBody? <|> fullRun.coherentSynthesisBody? <|> fullRun.coherentWideBody? else none)
  match fullRun.compiledSelection?, fullRun.label?, body with
  | some _, some profile, _ => sel "profile" (Json.str profile)
  | some _, none, some body => sel "design" body
  | _, _, _ => doc

private inductive ReadoutRequest where
  | saved
  | preview (mode : SubmissionReadout)
  | submitted
  deriving BEq

private def parseReadout : List String → Except String ReadoutRequest
  | [] => .ok .saved
  | "--readout" :: mode :: rest =>
      if rest.any (fun arg => arg == "--readout" || arg.startsWith "--readout=") then
        .error "pass --readout only once"
      else if mode == "coherent" then .ok (.preview .coherent)
      else if mode == "semiclassical" then .ok (.preview .semiclassical)
      else if mode == "submitted" then .ok .submitted
      else .error "expected --readout coherent|semiclassical|submitted"
  | "--readout" :: [] => .error "expected --readout coherent|semiclassical|submitted"
  | arg :: rest =>
      if arg.startsWith "--readout=" then .error "use --readout MODE (two arguments)"
      else parseReadout rest

#guard (parseReadout ["--balanced", "--readout", "coherent"]).toOption == some (.preview .coherent)
#guard (parseReadout ["--readout", "semiclassical", "--balanced"]).toOption == some (.preview .semiclassical)
#guard (parseReadout ["--balanced", "--readout", "submitted"]).toOption == some .submitted
#guard (parseReadout ["--readout", "submitted", "--readout", "coherent"]).toOption.isNone
#guard (parseReadout ["--readout"]).toOption.isNone
#guard (parseReadout ["--readout", "other"]).toOption.isNone
#guard (parseReadout ["--readout", "coherent", "--readout", "semiclassical"]).toOption.isNone

/-- What the hybrid contributes to `policyMain`: `HRSHybrid.extension` (`Extensions/HRSHybrid/Block.lean`), given the
approximate-CT declaration with the approximate-QFT driver's roles merged in (`AqftDriver.mergeInto`) and the Step 3
selection, then the submission, the reference IR and whether the readout is measured. `none` is the executable that
does not carry the hybrid. -/
abbrev PolicyHybridExt : Type :=
  Option _root_.Shor.HybridApproxCT → _root_.Shor.HybridStep3 → ShorPolicySubmission → _root_.Shor.IR.Doc →
    Bool → IO (Except String Lean.Json)

/-- **The values a policy template resolves to** (`PolicyCheck.lean`'s `resolved*`, `by_elab` constants of the
compiled template), as one record. `policyMain` runs at `PolicyCell.shipped` (every field the template's own
constant), so the shipped executables print what they printed before; `forshor_shave_menu_pilot`
(`ShaveMenuPilot.lean`, test only) runs the same `policyMainWith` at a menu cell's values. -/
structure PolicyCell where
  policy : ShorPolicySubmission := _root_.PolicySubmission.policy
  policyExact : ShorPolicySubmission := _root_.PolicySubmission.policyExact
  readout : _root_.Shor.SubmissionReadout := _root_.Shor.SubmissionDesign.resolved.readout
  overflow : _root_.Shor.OverflowMode := _root_.PolicySubmission.resolvedOverflow
  primitive : _root_.Shor.PrimitiveSynthesis := _root_.PolicySubmission.resolvedPrimitive
  leaf : _root_.Shor.PhaseLeaf := _root_.PolicySubmission.resolvedPhaseLeaf
  fullRun : _root_.Shor.FullRunDesign := _root_.PolicySubmission.resolvedFullRun
  comparator : _root_.Shor.ComparatorChoice := _root_.PolicySubmission.resolvedComparator
  approxCT : Option _root_.Shor.HybridApproxCT := _root_.PolicySubmission.resolvedHybridApproxCT
  route : _root_.Shor.ScaledCatalyticRoute := _root_.PolicySubmission.resolvedScaledCatalyticRoute
  step3 : _root_.Shor.HybridStep3 := _root_.PolicySubmission.resolvedHybridStep3
  aqft : Option _root_.Shor.AqftDriver := _root_.PolicySubmission.resolvedAqftDriver

/-- The template's own values. -/
def PolicyCell.shipped : PolicyCell := {}

/-- Upstream #101 beside `.shave`: under the signed-product leaf, the labels count its clean qubits
(`AFSym.LeafCharge.chargeDoc`), read from `d`, the `shave_ir` the document prints. Every other leaf form prints
unchanged. -/
def PolicyCell.leafCharged (c : PolicyCell) (P : ShorLoweringPolicy) (d : _root_.Shor.IR.Doc) (doc : Json) : Json :=
  if c.leaf.isSignedProduct then
    _root_.Shor.AFSym.LeafCharge.chargeDoc P d (c.comparator == .hrsPPHybrid) (c.readout == .semiclassical) doc
  else doc

/-- The selections a `.shave` document names, as the `.grow` document names them (`printOutput` below): the readout
(`submitted_readout`), the full-run design (`attestFullRun`), the leaf (`PhaseLeaf.attestWith`), the comparator and the
hybrid's options. With the template's defaults it adds only `submitted_readout`. -/
def PolicyCell.attestShave (c : PolicyCell) (doc : Json) : Json :=
  let d := doc.mergeObj (Json.mkObj [("submitted_readout", Json.str c.readout.label)])
  let fb := (if c.comparator == .hrsPPHybrid then "hybrid-"
    else if c.fullRun.multiplier == .quotientStream then "quotient-" else "j5-") ++ c.readout.label
  -- COMPAT #24: a declared B route on the hybrid's kick block (declaration-only, as at `.grow`)
  _root_.Shor.AF.KickDoc.attestRoute c.route <|
  -- the kick-form quotient board's figures (lane Q): its `qubit_label` and the kick block's W, g, m* and Q
  _root_.Shor.AF.Quotient.Kick.attest c.policy.policy .bands false c.primitive c.leaf c.fullRun
    (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun) (_root_.Shor.AFSym.scopedMeasured c.fullRun) <|
  -- the kick forms (lane K): `shave_kick` and `shave_kick_full_board`, only when the declarations select one, with
  -- the full board's W, census and Q, which the label states (lane G, `KickBoardDoc`)
  _root_.Shor.AF.KickBoardDoc.attestKick c.policy.policy .bands "pp" fb c.primitive c.leaf c.fullRun
    (plainHybrid := c.step3 == .borrowedHelper && (_root_.Shor.HybridApproxCT.canon c.approxCT).isNone &&
      (_root_.Shor.AqftDriver.canon c.aqft).isNone) (aqft := c.aqft)
    (cuts := (_root_.Shor.HybridApproxCT.canon c.approxCT).isSome) (approxCT := c.approxCT)
    (flag := c.step3 == .flagCarry) (routeA := c.route == .inPlaceMultiply) <|
  _root_.Shor.AqftDriver.attest c.aqft (_root_.Shor.HybridStep3.attest c.step3
    (_root_.Shor.ScaledCatalyticRoute.attest c.route (_root_.Shor.HybridApproxCT.attest c.approxCT
      (_root_.Shor.ComparatorChoice.attest c.comparator
        (_root_.Shor.PhaseLeaf.attestWith c.leaf c.primitive .pp (attestFullRun c.fullRun d c.readout
          (_root_.Shor.PhaseLeaf.keepsRossSelingerSteps c.primitive c.leaf)))))))

/-- **The `.shave` document of the scratch comparator's J5 run** (or the quotient-stream run) under `s`, as the core
executable prints it. -/
def PolicyCell.shaveJ5Doc (c : PolicyCell) (s : ShorPolicySubmission) : Json :=
  let w := _root_.Shor.Board.boardWidth
  let d := if c.fullRun.multiplier == .quotientStream then _root_.Shor.AFSym.Quotient.quotientDoc s.policy
    else _root_.Shor.AFSym.fullDoc s.policy
  c.leafCharged s.policy d <| c.attestShave (_root_.Shor.AFSym.fullBoardDocumentJson s.policy
    [(w, w)] [(w, w)] (c.comparator == .hrsPPHybrid)
    (c.readout == .semiclassical) (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun)
    (some d) (_root_.Shor.AFSym.scopedMeasured c.fullRun)
    (some (_root_.Shor.AFSym.leafMethod c.leaf)) (c.fullRun.multiplier == .quotientStream))

/-- Extract the IR, check it (well-formedness, then the evaluation tier; with
`--balanced` also the balanced tier), and print only a document that passed.
The lookups run at `Shor.Reflect.lookupDefEqBudget`; if anything fails there and a bounded lookup timed out
(`retryCanHelp`), the whole attempt runs once more at `lookupDefEqBudgetFull` (the former budget), so a
policy accepted at the former budget is never refused at the smaller one. With no timed-out lookup the retry
could not end differently and is skipped.
A failing submission prints nothing on stdout and exits 1, so
`lake build PolicySubmission && lake exe forshor_policy_submission > policy.json`
produces a document only for a submission that passed every check. -/
unsafe def policyMainWith (c : PolicyCell) (ext? : Option PolicyHybridExt) (args : List String) : IO UInt32 := do
  let request ← match parseReadout args with
    | .ok req => pure req
    | .error e =>
      IO.eprintln e
      return 2
  let balanced := args.contains "--balanced"
  let exact := balanced || args.contains "--exact-widths"
  -- `--probe-scan` is accepted and does nothing: scan-threshold probes are the default
  let probeOwnRule := args.contains "--probe-exact"
  -- both are top-level constants, so compiled code shares one object per
  -- policy and the evaluation-only memos (keyed on its address) hit
  let s : ShorPolicySubmission :=
    if exact then c.policyExact else c.policy
  let saved := c.readout
  let selected := match request with
    | .preview mode => mode
    | _ => saved
  let measured := selected == .semiclassical
  let primitive := c.primitive
  let leaf := c.leaf
  -- the ancilla-free lowering prints its own document (`forshor.shave/v2`, `Reflect/AFSymbolic.lean`):
  -- the symbolic `shave_ir` (one body per band, `shave_qft`, `shave_using`, `shave_shor`), the census at the board's top call, both
  -- flavours, and the design's Lean qubit label; its build-time check is `PolicySubmission.shave_*`, and its
  -- certificate is the printed circuit's (`AFSym.certificateFor`; not `correct_shave`, which covers the upstream
  -- reference program). The `.grow` path below is unchanged.
  if c.overflow == .shave then
    -- the AF hybrid's document needs the hybrid's templates: `forshor_policy_submission` (`PolicyMain.lean`)
    -- prints it before reaching here, so only the core executable gets here with the hybrid
    if c.comparator == .hrsPPHybrid then
      IO.eprintln "forshor_policy_submission_core: the ancilla-free HRS-PP-hybrid document is printed by forshor_policy_submission (it needs the hybrid's templates)"
      return 2
    -- the approximate-QFT driver beside J5: its document needs ApproxQFT's bound and templates (`forshor_policy_submission`)
    if (_root_.Shor.AqftDriver.canon c.aqft).isSome then
      IO.eprintln "forshor_policy_submission_core: the ancilla-free J5 document with the approximate-QFT driver is printed by forshor_policy_submission (it needs ApproxQFT's bound)"
      return 2
    -- approximate Ross–Selinger families: the banded document needs ApproxQFT's bound (`forshor_policy_submission`)
    if !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then
      IO.eprintln "forshor_policy_submission_core: the ancilla-free document with approximate Ross-Selinger QFT families (the banded AF QFT) is printed by forshor_policy_submission (it needs ApproxQFT's bound)"
      return 2
    if let some msg := _root_.Shor.AF.Quotient.Kick.refusal? s.policy .bands c.primitive c.leaf c.fullRun then
      IO.eprintln msg
      return 2
    IO.println (c.shaveJ5Doc s).compress
    return 0
  let fullRun := c.fullRun
  if let some msg := optInRefusal fullRun (_root_.Shor.PhaseLeaf.effectivePrimitive primitive leaf)
      (request == .submitted) balanced exact (args.contains "--width-table") then
    IO.eprintln msg
    return 2
  if let some msg := leafOptInRefusal leaf (request == .submitted) balanced (args.contains "--width-table") then
    IO.eprintln msg
    return 2
  let comparator := c.comparator
  let approxCT := c.approxCT
  let route := c.route
  let step3 := c.step3
  if let some msg := comparatorOptInRefusal comparator approxCT (request == .submitted) balanced
      (args.contains "--width-table") route then
    IO.eprintln msg
    return 2
  let aqft := c.aqft
  if let some msg := aqftOptInRefusal aqft (request == .submitted) balanced (args.contains "--width-table") then
    IO.eprintln msg
    return 2
  if (measured || request == .submitted) && (!balanced || args.contains "--width-table") then
    IO.eprintln "semiclassical or submitted readout requires --balanced and cannot be used with --width-table"
    return 2
  if args.contains "--width-table" then
    IO.println (widthTableJson s).compress
    return 0
  let printOutput (out : Json) :=
    let doc := if request == .submitted then
      out.mergeObj (Json.mkObj [("submitted_readout", Json.str saved.label)]) else out
    IO.println (_root_.PolicySubmission.boardAttest s (_root_.Shor.AqftDriver.attest aqft
      (_root_.Shor.HybridStep3.attest step3
      (_root_.Shor.ScaledCatalyticRoute.attest route (_root_.Shor.HybridApproxCT.attest approxCT
      (_root_.Shor.ComparatorChoice.attest comparator
        (_root_.Shor.PhaseLeaf.attestWith leaf primitive .pp (attestFullRun fullRun doc saved (_root_.Shor.PhaseLeaf.keepsRossSelingerSteps primitive leaf))))))))).compress
  -- on the hybrid the driver's roles are realised in their slots: the census is emitted with the
  -- submission's cutoffs and the driver's (`AqftDriver.mergeInto`, disjoint by `aqft_not_stacked`)
  if comparator == .hrsPPHybrid && ext?.isNone then
    IO.eprintln "forshor_policy_submission_core: this submission declares submittedComparator := .hrsPPHybrid, which needs the HRS hybrid; use forshor_policy_submission"
    return 2
  let hybrid := if comparator == .hrsPPHybrid then
      ext?.map fun ext => ext (_root_.Shor.AqftDriver.mergeInto aqft approxCT) step3 else none
  match ← attempt s exact balanced probeOwnRule measured hybrid with
  | .ok out =>
    printOutput out
    return 0
  | .error e =>
    if !retryCanHelp (← _root_.Shor.Reflect.lookupTimeouts.get) then
      IO.eprintln s!"forshor_policy_submission: {e}; no registry lookup ran out of budget at {_root_.Shor.Reflect.lookupDefEqBudget}, so a larger budget cannot change the result; no policy.json printed"
      return 1
    IO.eprintln s!"forshor_policy_submission: {e} at lookup budget {_root_.Shor.Reflect.lookupDefEqBudget}; retrying once at {_root_.Shor.Reflect.lookupDefEqBudgetFull}"
    _root_.Shor.Reflect.lookupBudget.set _root_.Shor.Reflect.lookupDefEqBudgetFull
    match ← attempt s exact balanced probeOwnRule measured hybrid with
    | .ok out =>
      printOutput out
      return 0
    | .error e =>
      IO.eprintln s!"forshor_policy_submission: {e}; no policy.json printed"
      return 1

/-- **The shipped entry**: `policyMainWith` at the template's own values. -/
unsafe def policyMain (ext? : Option PolicyHybridExt) (args : List String) : IO UInt32 :=
  policyMainWith PolicyCell.shipped ext? args
