import ForShor.ShorVerification.Framework.OverflowMode

/-!
# The file a windowed order-finding submitter owns (`WindowedPolicyTemplate.lean`)

A `WindowedSubmission` chooses an ordered run-length encoded list of window widths
`submittedWindows : List (Nat × Nat)` covering all `4096` exponent bits with each width
in `[9, 27]` and total window count in `152..158` (certified `TV ≤ 0.005` and exact-order
recovery probability `≥ 0.0086` under the executable Euclidean continued-fraction decoder,
with `Words.WordAccuracy Model.qs` discharged unconditionally in Lean's kernel).

## Backward compatibility
Pure `submittedWindows`-only submissions need **no imports** and **no optional selectors**:

```lean
namespace WindowedSubmission

def submittedWindows : List (Nat × Nat) := [(14, 27), (143, 26)]

end WindowedSubmission
```

Any omitted optional selector resolves cleanly to its safe default in
[`WindowedPolicyCheck.lean`](WindowedPolicyCheck.lean).

Do not use `#`-commands, compiled-code attributes, `set_option debug`, or metaprogramming:
`scripts/check_template_lexical.sh` refuses them before any build, and `#assert_axioms`
refuses every non-standard foundation assumption.
-/

namespace WindowedSubmission

/-- Alias for `Shor.OverflowMode` (`.grow` | `.shave`). -/
abbrev Overflow := Shor.OverflowMode

/-- Ordered `(count, width)` window runs covering 4096 exponent bits (`9 ≤ width ≤ 27`,
    `152 ≤ total windows ≤ 158`). Shipped default: 157-window reference schedule. -/
def submittedWindows : List (Nat × Nat) := [(14, 27), (143, 26)]

/-! ### Optional composable design selectors (safe defaults when `none` or omitted) -/

/-- Overflow mode (`some .grow` or `some .shave`; default `none` → `"grow"`). -/
def submittedOverflow : Option Overflow := none

/-- PhaseProduct (`U2`, `2106×2049`) provider identifier
    (`"native-u2-2106x2049"`, `"shaved-pp"`, `"shaved-tree-pp"`;
     default `none` → `"native-u2-2106x2049"`). -/
def submittedPPProvider : Option String := none

/-- PhaseTripleProduct (`U1`/`U5`, `2048×2048×2106` / `2049×2048×2106`) provider identifier
    (`"native-u1u5-2049x2048x2106"`, `"ptp21"`, `"p01-roster"`;
     default `none` → `"native-u1u5-2049x2048x2106"`). -/
def submittedPTPProvider : Option String := none

/-- Optional shifted-add optimization toggle per `OD-2026-12-16-01`
    (default `none` → `false`, matching the native `7,950,409,068 T` baseline). -/
def submittedShiftedAdd : Option Bool := none

/-- Single-qubit Z-rotation synthesis backend
    (`"ross_selinger"`, `"fallback"`, `"mixed_fallback"`;
     default `none` → `"ross_selinger"`). -/
def submittedSynthesis : Option String := none

/-- Order-finding readout mode (`"semiclassical"` or `"coherent"`;
    default `none` → `"semiclassical"`). -/
def submittedReadout : Option String := none

end WindowedSubmission
