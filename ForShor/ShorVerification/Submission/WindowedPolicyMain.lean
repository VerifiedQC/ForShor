import Lean.Data.Json
import ForShor.ShorVerification.Submission.WindowedPolicyResolve

/-!
# `forshor_windowed_policy_submission`

Prints one canonical `forshor.windowed-policy-submission/v1` JSON document binding:
* exact `submittedWindows` run-length pairs and expanded window widths;
* window count (`152..158`) and exponent width (`4096`);
* exact fixed-point `tvUpperBound` (`≤ 0.005`) and `exactOrderLowerBound` (`≥ 0.0086`)
  matching `ParticipantBudget.comparisonCap` and `M1Recovery.CertifiedCount`;
* exact `AUDITED_DAG` site sizes (`U1: 2048×2048×2106`, `U2: 2106×2049`,
  `U5: 2049×2048×2106`, `catalyst: 33`);
* resolved composable design selectors (`overflow`, `ppProvider`, `ptpProvider`,
  `shiftedAdd`, `synthesis`, `readout`);
* kernel-checked certificate names across all six verified `Windowed/*` proof groups
  and the per-submission checker theorems in `WindowedPolicyCheck.lean`.

This executable is a *printer*, not a checker: every admissibility and recovery claim it
reports was established at build time by `lake build WindowedPolicySubmission`.
-/

open Lean (Json)

namespace Shor.WindowedPolicy

/-- Exact integer numerator of `comparisonCap m` scaled by `10^14`:
    `m * 2.7104e-5 + (3.8107e-4 + 1.265e-8 + 8.63e-12) = (m * 2710400000 + 38108265863) / 10^14`. -/
def tvUpperBoundScaled14 (m : Nat) : Nat :=
  m * 2710400000 + 38108265863

/-- Exact integer numerator of `0.01328 - comparisonCap m` scaled by `10^14`. -/
def exactOrderLowerBoundScaled14 (m : Nat) : Nat :=
  1328000000000 - tvUpperBoundScaled14 m

/-- Format a non-negative integer `v < 10^14` as an exact 14-digit decimal `"0.dddddddddddddd"`. -/
def formatFixed14 (v : Nat) : String :=
  let s := toString v
  let pad := String.ofList (List.replicate (14 - s.toList.length) '0')
  "0." ++ pad ++ s

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

private def optBoolJson : Option Bool → Json
  | none => Json.null
  | some b => Json.bool b

private def optOverflowJson : Option Shor.OverflowMode → Json
  | none => Json.null
  | some o => Json.str (overflowLabel o)

/-- Canonical `forshor.windowed-policy-submission/v1` JSON document for the compiled template. -/
def windowedPolicyDoc : Json :=
  let runs := _root_.WindowedSubmission.submittedWindows
  let widths := expandWindows runs
  let m := widths.length
  let tvStr := formatFixed14 (tvUpperBoundScaled14 m)
  let floorStr := formatFixed14 (exactOrderLowerBoundScaled14 m)
  let sourceModelT := scheduleT widths
  let effOverflow := effectiveOverflow _root_.WindowedSubmission.resolvedOverflow
  let effPP := effectivePPProvider _root_.WindowedSubmission.resolvedPPProvider
  let effPTP := effectivePTPProvider _root_.WindowedSubmission.resolvedPTPProvider
  let effShift := effectiveShiftedAdd _root_.WindowedSubmission.resolvedShiftedAdd
  let effSynth := effectiveSynthesis _root_.WindowedSubmission.resolvedSynthesis
  let effReadout := effectiveReadout _root_.WindowedSubmission.resolvedReadout
  Json.mkObj [
    ("schema", Json.str "forshor.windowed-policy-submission/v1"),
    ("benchmark", Json.mkObj [
      ("bits", (2048 : Json)),
      ("exponentBits", (widths.sum : Json)),
      ("instance", Json.str "if2048-base51"),
      ("base", (51 : Json)),
      ("addressPool", (27 : Json)),
      ("minWindowWidth", (9 : Json)),
      ("maxWindowWidth", (27 : Json)),
      ("certifiedWindowCountMin", (152 : Json)),
      ("certifiedWindowCountMax", (158 : Json))
    ]),
    ("submittedWindows",
      Json.arr (runs.map fun p => Json.arr #[(p.1 : Json), (p.2 : Json)]).toArray),
    ("expandedWidths",
      Json.arr (widths.map fun (w : Nat) => (w : Json)).toArray),
    ("windowCount", (m : Json)),
    ("tvUpperBound", Json.str tvStr),
    ("tvLimit", Json.str "0.005"),
    ("exactOrderLowerBound", Json.str floorStr),
    ("exactOrderTargetFloor", Json.str "0.0086"),
    ("recovery", Json.mkObj [
      ("unconditionalWordAccuracy", Json.bool true),
      ("wordAccuracyDischargedBy", Json.str "WordAccuracyCert.wordAccuracy_proved"),
      ("decoder", Json.str "Shor.VE2.Native.Decoder.execCFDecode"),
      ("event", Json.str "exact-order"),
      ("singleShot", Json.bool true),
      ("tvUpperBound", Json.str tvStr),
      ("tvUpperBoundLimit", Json.str "0.005"),
      ("exactOrderLowerBound", Json.str floorStr),
      ("exactOrderLowerBoundFloor", Json.str "0.0086")
    ]),
    ("auditedDagSites", Json.mkObj [
      ("U1", Json.mkObj [
        ("role", Json.str "PTP"),
        ("shape", Json.str "2048x2048x2106"),
        ("dims", Json.arr #[(2048 : Json), (2048 : Json), (2106 : Json)])
      ]),
      ("U2", Json.mkObj [
        ("role", Json.str "PP"),
        ("shape", Json.str "2106x2049"),
        ("dims", Json.arr #[(2106 : Json), (2049 : Json)])
      ]),
      ("U5", Json.mkObj [
        ("role", Json.str "PTP"),
        ("shape", Json.str "2049x2048x2106"),
        ("dims", Json.arr #[(2049 : Json), (2048 : Json), (2106 : Json)])
      ]),
      ("catalyst", (33 : Json))
    ]),
    ("designSelectors", Json.mkObj [
      ("overflow", Json.str (overflowLabel effOverflow)),
      ("ppProvider", Json.str effPP),
      ("ptpProvider", Json.str effPTP),
      ("shiftedAdd", Json.bool effShift),
      ("synthesis", Json.str effSynth),
      ("readout", Json.str effReadout),
      ("declared", Json.mkObj [
        ("submittedOverflow", optOverflowJson _root_.WindowedSubmission.resolvedOverflow),
        ("submittedPPProvider", optStrJson _root_.WindowedSubmission.resolvedPPProvider),
        ("submittedPTPProvider", optStrJson _root_.WindowedSubmission.resolvedPTPProvider),
        ("submittedShiftedAdd", optBoolJson _root_.WindowedSubmission.resolvedShiftedAdd),
        ("submittedSynthesis", optStrJson _root_.WindowedSubmission.resolvedSynthesis),
        ("submittedReadout", optStrJson _root_.WindowedSubmission.resolvedReadout)
      ])
    ]),
    ("certificates", Json.arr #[
      Json.str "WordAccuracyCert.wordAccuracy_proved",
      Json.str "VariableWindowCert.recovers_with_exec_decoder",
      Json.str "Lookup44Bridge.lookup44_all_certified",
      Json.str "SiblingCleanReturn.sibling_families_semantic_closure",
      Json.str "GeneralLeafContextV2.exactCuts_of_leafChains",
      Json.str "DecoderBinding.ternary_exec_recovery"
    ]),
    ("submissionTheorems", Json.mkObj [
      ("fitsWindows", Json.str "WindowedSubmission.submitted_fits"),
      ("certifiedCount", Json.str "WindowedSubmission.submitted_certified_count"),
      ("countRange", Json.str "WindowedSubmission.submitted_count_range"),
      ("recoversWithExecDecoder", Json.str "WindowedSubmission.submitted_recovers"),
      ("designSelectorsValid", Json.str "WindowedSubmission.submitted_design_valid")
    ]),
    ("certificateConstants", Json.mkObj [
      ("wordAccuracy", Json.str "Shor.VE2.Native.Words.KernelCert.wordAccuracy_proved"),
      ("variableWindowRecovery", Json.str "Shor.VE2.Native.VariableWindow.recovers_with_exec_decoder"),
      ("lookup44", Json.str "Shor.VE2.Native.PrefixLookup.lookup44_all_certified"),
      ("offPathSiblings", Json.str "Shor.VE2.Native.Siblings.sibling_families_semantic_closure"),
      ("generalLeafContext", Json.str "Shor.VE2.Native.GeneralContext.exactCuts_of_leafChains"),
      ("decoderBinding", Json.str "Shor.VE2.Native.Installed.ExecDecoder.ternary_exec_recovery")
    ]),
    ("unrankedSourceModelReference", Json.mkObj [
      ("scheduleT", (sourceModelT : Json)),
      ("ranked", Json.bool false),
      ("note", Json.str
        "Unranked Lean source-model scheduleT reference only; ranked participant T and Q scores come from authenticated Qualtran replay")
    ]),
    ("checks", Json.mkObj [
      ("fits", Json.str
        "kernel-checked at build time (WindowedSubmission.submitted_fits): positive run counts, widths in [9, 27], total exponent bits = 4096"),
      ("certified_count", Json.str
        "kernel-checked at build time (WindowedSubmission.submitted_certified_count): window count in 152..158 (TV <= 0.005, exact-order floor >= 0.0086); rejects 159 and 256x16"),
      ("recovery", Json.str
        "kernel-checked at build time (WindowedSubmission.submitted_recovers): unconditional RecoversWithExecDecoder via WordAccuracyCert.wordAccuracy_proved + Decoder.execCFDecode"),
      ("design_selectors", Json.str
        "kernel-checked at build time (WindowedSubmission.submitted_design_valid): valid overflow, provider ids, shiftedAdd, synthesis backend, and readout mode"),
      ("foundation", Json.str
        "propext, Classical.choice, Quot.sound only (#assert_axioms and #print axioms)"),
      ("not_proved", Json.str
        "authenticated Qualtran T/Q pricing and external AUDITED_DAG JSON-to-Lean provenance sit outside Lean's kernel")
    ])
  ]

end Shor.WindowedPolicy

def main (args : List String) : IO UInt32 := do
  let doc := _root_.Shor.WindowedPolicy.windowedPolicyDoc
  if args.contains "--compact" then
    IO.println doc.compress
  else
    IO.println doc.pretty
  return 0
