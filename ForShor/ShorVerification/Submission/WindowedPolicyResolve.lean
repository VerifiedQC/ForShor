import ForShor.ShorVerification.Submission.WindowedPolicyTemplate
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Framework.OverflowMode

/-!
# Zero-Mathlib resolution & source-model helpers for windowed submissions (`WindowedPolicyResolve.lean`)

Imported by both:
* [`WindowedPolicyCheck.lean`](WindowedPolicyCheck.lean) (`lean_lib WindowedPolicySubmission`,
  which runs the full Mathlib-backed kernel recovery proofs as `.olean`s without C codegen), and
* [`WindowedPolicyMain.lean`](WindowedPolicyMain.lean) (`lean_exe forshor_windowed_policy_submission`,
  which imports **zero** Mathlib modules so native linking compiles only ~6 small `.c.o` files
  instead of thousands of Mathlib proof modules).
-/

namespace Shor.WindowedPolicy

/-- Expand run-length encoded `(count, width)` pairs into the ordered list of window widths. -/
def expandWindows : List (Nat × Nat) → List Nat
  | [] => []
  | (k, w) :: rest => List.replicate k w ++ expandWindows rest

/-- Total exponent bits covered by a run-length encoded schedule. -/
def runSum : List (Nat × Nat) → Nat
  | [] => 0
  | (k, w) :: rest => k * w + runSum rest

/-- Total window count of a run-length encoded schedule. -/
def runCount : List (Nat × Nat) → Nat
  | [] => 0
  | (k, _) :: rest => k + runCount rest

/-- Per-run admissibility predicate: positive repetition count and width in `[9, 27]`. -/
def runsValid : List (Nat × Nat) → Bool
  | [] => true
  | (k, w) :: rest => decide (0 < k ∧ 9 ≤ w ∧ w ≤ 27) && runsValid rest

/-- Pure `Nat` source-model per-window T count (proved definitionally equal to
    `Shor.VE2.Native.compactWindowT` in `WindowedPolicyCheck.lean`). -/
def compactWindowT (c : Nat) : Nat :=
  48202928 + 4 * (2 ^ (c - 7) - 2) + 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4)

/-- Pure `Nat` unranked source-model schedule T count (proved definitionally equal to
    `Shor.VE2.Native.scheduleT` in `WindowedPolicyCheck.lean`). -/
def scheduleT (ws : List Nat) : Nat :=
  3917 + ((ws.map compactWindowT).sum + 12119450) + 3917

/-! ### Optional composable design selector resolver and defaults -/

open Lean Elab Term in
/-- Resolve an optional selector from `WindowedPolicyTemplate` by exact environment name.
    Accepts omission (`Option.none`), `Option ty`, or bare `ty` (wrapped in `Option.some`),
    rejects `private` decoys or mismatched types, and reduces to a closed kernel term so
    compiled executables cannot diverge from what Lean's kernel checked. -/
def resolveWindowedOption (ty name : Name) (sourceModule : Option Name := none) :
    TermElabM Expr := do
  let env ← getEnv
  if (env.setExporting false).contains
      (mkPrivateNameCore (sourceModule.getD env.mainModule) name) then
    throwError "optional declaration '{name}' must be public; remove 'private' to opt in"
  let tyExpr := Lean.mkConst ty
  let optTy := mkApp (Lean.mkConst ``Option [Level.zero]) tyExpr
  let some info := env.find? name | return mkApp (Lean.mkConst ``Option.none [Level.zero]) tyExpr
  if info.levelParams.isEmpty && (← Meta.isDefEq info.type optTy) then
    Meta.withTransparency .all (Meta.reduce (Lean.mkConst name) (skipProofs := true) (skipTypes := true))
  else if info.levelParams.isEmpty && (← Meta.isDefEq info.type tyExpr) then
    let val ← Meta.withTransparency .all
      (Meta.reduce (Lean.mkConst name) (skipProofs := true) (skipTypes := true))
    return mkApp2 (Lean.mkConst ``Option.some [Level.zero]) tyExpr val
  else
    throwError "optional declaration '{name}' must have type Option {ty} or {ty}"

/-- Safe default PP (`U2`) provider identifier. -/
def defaultPPProvider : String := "native-u2-2106x2049"

/-- Safe default PTP (`U1`/`U5`) provider identifier. -/
def defaultPTPProvider : String := "native-u1u5-2049x2048x2106"

/-- Safe default shifted-add setting (`false` matches the unshifted native `7,950,409,068 T`
    baseline; setting `true` enables `OD-2026-12-16-01` shifted-add savings). -/
def defaultShiftedAdd : Bool := false

/-- Safe default rotation synthesis backend. -/
def defaultSynthesis : String := "ross_selinger"

/-- Safe default readout mode. -/
def defaultReadout : String := "semiclassical"

def effectiveOverflow (o : Option Shor.OverflowMode) : Shor.OverflowMode :=
  o.getD .grow

def overflowLabel : Shor.OverflowMode → String
  | .grow => "grow"
  | .shave => "shave"

def effectivePPProvider (p : Option String) : String :=
  p.getD defaultPPProvider

def effectivePTPProvider (p : Option String) : String :=
  p.getD defaultPTPProvider

def effectiveShiftedAdd (b : Option Bool) : Bool :=
  b.getD defaultShiftedAdd

def effectiveSynthesis (s : Option String) : String :=
  s.getD defaultSynthesis

def effectiveReadout (r : Option String) : String :=
  r.getD defaultReadout

/-- Kernel-native string equality using Lean 4's built-in `BEq String` (`String.decEq`). -/
def strEqK (a b : String) : Bool :=
  a == b

/-- Admissible PhaseProduct (`U2: 2106×2049`) provider identifiers. -/
def validPPProvider (p : String) : Bool :=
  strEqK p "native-u2-2106x2049" || strEqK p "shaved-pp" || strEqK p "shaved-tree-pp"

/-- Admissible PhaseTripleProduct (`U1: 2048×2048×2106`, `U5: 2049×2048×2106`) provider identifiers. -/
def validPTPProvider (p : String) : Bool :=
  strEqK p "native-u1u5-2049x2048x2106" || strEqK p "ptp21" || strEqK p "p01-roster"

/-- Admissible single-qubit rotation synthesis backend names. -/
def validSynthesis (s : String) : Bool :=
  strEqK s "ross_selinger" || strEqK s "fallback" || strEqK s "mixed_fallback"

/-- Admissible readout mode names. -/
def validReadout (r : String) : Bool :=
  strEqK r "semiclassical" || strEqK r "coherent"

/-- Combined kernel-decidable admissibility check for all composable design selectors. -/
def designSelectorsValid
    (ppProvider ptpProvider synthesis readout : Option String) : Bool :=
  validPPProvider (effectivePPProvider ppProvider) &&
  validPTPProvider (effectivePTPProvider ptpProvider) &&
  validSynthesis (effectiveSynthesis synthesis) &&
  validReadout (effectiveReadout readout)

open Lean Elab Term in
elab "windowed_opt_overflow%" : term =>
  resolveWindowedOption
    ``_root_.Shor.OverflowMode `WindowedSubmission.submittedOverflow
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

open Lean Elab Term in
elab "windowed_opt_pp%" : term =>
  resolveWindowedOption
    ``_root_.String `WindowedSubmission.submittedPPProvider
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

open Lean Elab Term in
elab "windowed_opt_ptp%" : term =>
  resolveWindowedOption
    ``_root_.String `WindowedSubmission.submittedPTPProvider
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

open Lean Elab Term in
elab "windowed_opt_shifted_add%" : term =>
  resolveWindowedOption
    ``_root_.Bool `WindowedSubmission.submittedShiftedAdd
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

open Lean Elab Term in
elab "windowed_opt_synthesis%" : term =>
  resolveWindowedOption
    ``_root_.String `WindowedSubmission.submittedSynthesis
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

open Lean Elab Term in
elab "windowed_opt_readout%" : term =>
  resolveWindowedOption
    ``_root_.String `WindowedSubmission.submittedReadout
    (some `ForShor.ShorVerification.Submission.WindowedPolicyTemplate)

end Shor.WindowedPolicy

namespace WindowedSubmission

open Shor.Audit

#assert_axioms _root_.WindowedSubmission.submittedWindows

/-- Resolved overflow mode (absent or `none` defaults to `.grow`). -/
def resolvedOverflow : Option _root_.Shor.OverflowMode := windowed_opt_overflow%

/-- Resolved PhaseProduct (`U2`) provider (absent or `none` defaults to `"native-u2-2106x2049"`). -/
def resolvedPPProvider : Option _root_.String := windowed_opt_pp%

/-- Resolved PhaseTripleProduct (`U1`/`U5`) provider
    (absent or `none` defaults to `"native-u1u5-2049x2048x2106"`). -/
def resolvedPTPProvider : Option _root_.String := windowed_opt_ptp%

/-- Resolved shifted-add flag (absent or `none` defaults to `false`). -/
def resolvedShiftedAdd : Option _root_.Bool := windowed_opt_shifted_add%

/-- Resolved synthesis backend (absent or `none` defaults to `"ross_selinger"`). -/
def resolvedSynthesis : Option _root_.String := windowed_opt_synthesis%

/-- Resolved readout mode (absent or `none` defaults to `"semiclassical"`). -/
def resolvedReadout : Option _root_.String := windowed_opt_readout%

#assert_axioms _root_.WindowedSubmission.resolvedOverflow
#assert_axioms _root_.WindowedSubmission.resolvedPPProvider
#assert_axioms _root_.WindowedSubmission.resolvedPTPProvider
#assert_axioms _root_.WindowedSubmission.resolvedShiftedAdd
#assert_axioms _root_.WindowedSubmission.resolvedSynthesis
#assert_axioms _root_.WindowedSubmission.resolvedReadout

end WindowedSubmission
