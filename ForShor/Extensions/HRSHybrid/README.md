# `Extensions/HRSHybrid/`: the HRS-PP hybrid comparator's IR emission (local inclusion, not upstream)

A self-contained modular inclusion: nothing of this
moves into the official ForShor repository). It prints a `hybrid` block (`forshor.hybrid/v1`) beside the
unchanged reference `ir` of `forshor_policy_submission`, **only** when the submission declares
`submittedComparator := .hrsPPHybrid`. With the comparator omitted or `.scratch` every executable output
is byte-identical to the pre-inclusion one.

| file | role |
|---|---|
| `Vendor/…` (36 modules), `Vendor.lean` | the hybrid's construction definitions, verbatim excerpts of forshor-hrs-hybrid at the recorded commit (`Vendor/MANIFEST.json`) |
| `Vendor/Namespaces.lean` | declares (empty) the namespaces a kept `open` line names whose members are not vendored |
| `Templates.lean` | the built templates: `scaled_qft`, `approx_qft`, `leading_qft`, `phase_gradient`, `hybrid_core`, `hybrid_round`, `shor_hybrid` |
| `Census.lean` | the symbolic census walk and its comparison with the vendored `Hybrid.hybridRows` |
| `Verify.lean` | the evaluation tier: `instantiate` = the vendored terms at sampled widths and odd reference instances |
| `Block.lean` | the 2048-bit census, pools and balanced-split record; the JSON block; `extension` (what `PolicyMain` calls) |
| `Tests.lean` | build-time positive controls and mutants (`lake build ForShor.Extensions.HRSHybrid.Tests`) |
| `tools/` | `regenerate.sh` / `vendor.py` (vendoring), `crosscheck_vendor.py` (text and `--semantic` check), Lean templates they instantiate |

Touch point outside this directory: `Submission/PolicyMain.lean` (one import; `withHybrid`; an optional
`hybrid` argument of `attempt`, `none` by default; `main` passes it only for `.hrsPPHybrid`).
No lakefile, manifest or toolchain change: `ForShor.Extensions.*` modules belong to the `ForShor` library
by its root prefix.

Checks:

```bash
python3 ForShor/Extensions/HRSHybrid/tools/crosscheck_vendor.py ../forshor-hrs-hybrid --semantic
lake build ForShor.Extensions.HRSHybrid.Tests
```

Selectors read by the block (`Block.shapeOf`): `submittedHybridApproxCT`'s `t1`/`t2`/`t5` cutoffs pick each
`work`/`data` slot's template (`.truncated t` → `approx_qft`, `.leadingBit t` → `leading_qft`, none → `qft`).
The comparator member cutoffs (`wide`, `carry`, `accum`, `low`) pick the template of the
comparator's four `a = 1` members (`cmpWide` ×4, `cmpCarry` ×2, `cmpAccum` ×4, `cmpLow` ×2 per round):
`some t` → `approx_qft(t)` (the vendored `SiteProvider.withCmp` with `approxCTWith (policyMiddle P pl) t`),
none → `qft`. The `a = −M` member (`cmpLowM`, `scaled_qft` ×2) has no cutoff and stays exact.
`Block.selectionCheck` re-reads the declarations directly and refuses a census whose slots do not carry
them (a cut the selector dropped is refused by name, not emitted as exact). The catalytic a = −M route
(`submittedScaledCatalyticRoute`) changes no template: it is printed as its own top-level key for the
consumer's overlay.

Block keys added by the comparator-member cuts (nothing renamed): `families.cmpWide`, `cmpCarry`, `cmpAccum`, `cmpLow`
(`{"template": "qft" | "approx_qft", "t"?}`, the shape of `qft1`), `families.cmpLowM`
(`{"template": "scaled_qft"}`), `checks.selection`. `families.comparator` keeps its string (its text names
the member keys when a member is cut); `provider` keeps its meaning (`stacked` iff a `work`/`data` slot is
cut; member cuts are read from the member keys and the census).

The hybrid declaration itself is accepted at build time: the temporary rule `Shor.OptIn.comparatorPriced`
(`R:cmp-unpriced`) was removed once the consumer side prices the block.

`submittedHybridStep3 := .flagCarry` selects the flag-carry Step 3
(forshor-hrs-hybrid `Hybrid.Step3.step3FlagG`, `SiteProvider.coreForFlag`, `integration/ProviderStep3Flag.lean`).
`Shape.step3Flag` switches `hybrid_core`'s Step 3 to `Fw ;; G ;; Fw†` on `dataCarry ++ [flag]`, `Fd ;; P3(+N) ;; Fd†`,
`X flag`; the census is the vendored `Hybrid.hybridRowsFlag` (24 sites: `cmpWide` ×2), the skeleton one phase gradient
and no CNOT, `selectionCheck` reads the declaration (`cmpWide` ×2), and the tier compares `hybrid_core` with the
vendored `coreForFlag` and the walk with `siteListFlag`. Block keys added only under the declaration:
`families.step3` (`{"form": "flag_carry", "construction"}`); `census.ops.phase_gradient[0].calls` is 1. Without the
declaration the block is the one printed before (sample shapes unchanged; only `checks.vendored_from.commit` moves
with the re-vendor).
