# `Extensions/HRSHybrid/`: the HRS-PP hybrid comparator's IR emission

It prints a `hybrid` block (`forshor.hybrid/v1`) beside the unchanged reference `ir` of
`forshor_policy_submission`, **only** when the submission declares `submittedComparator := .hrsPPHybrid`.
With the comparator omitted or `.scratch` every executable output is byte-identical to the one without the
extension. The hybrid's constructions and theorems are the in-tree libraries under `hybrid/`
(`hybrid/README.md`); this directory imports their modules directly.

| file | role |
|---|---|
| `Templates.lean` | the built templates: `scaled_qft`, `approx_qft`, `leading_qft`, `phase_gradient`, `hybrid_core`, `hybrid_round`, `shor_hybrid`, and `classic_qft` when a slot uses it |
| `Census.lean` | the symbolic census walk and its comparison with `Hybrid.hybridRows`; imports the `hybrid/` modules the block reads |
| `Verify.lean` | the evaluation tier: `instantiate` = the hybrid's terms at sampled widths and odd reference instances |
| `Block.lean` | the 2048-bit census, pools and balanced-split record; the JSON block; `extension` (what `PolicyMain` calls) |
| `Tests.lean` | build-time positive controls and mutants, the pinned band block, and the tree block of a tree that mixes band tables and recursive nodes (`lake build ForShor.Extensions.HRSHybrid.Tests`) |
| `TreeTests.lean` | the theorems a tree's block cites exist and apply at `PhaseProductLowerer.ofTree P t` for every `P` and `t` (`lake build ForShor.Extensions.HRSHybrid.TreeTests`) |

Touch point outside this directory: `Submission/PolicyMain.lean` (one import; `withHybrid`; an optional
`hybrid` argument of `attempt`, `none` by default; `main` passes it only for `.hrsPPHybrid`). Since the executable was
split, `Submission/PolicyMainShared.lean` holds `withHybrid`, `attempt` and `policyMain` (which takes the hybrid as an
argument), `PolicyMain.lean` is the one module that imports `Block` and passes `extension`, and
`PolicyMainCore.lean` (`forshor_policy_submission_core`) passes none and refuses `.hrsPPHybrid`; the tree executable is
split the same way (`TreePolicyMainShared`, `TreePolicyMain`, `TreePolicyMainCore`).
`ForShor.Extensions.*` modules belong to the `ForShor` library by its root prefix; the `hybrid/` modules
they import belong to the hybrid's own `lean_lib`s, so `forshor_policy_submission` builds the import closure
of those modules (not the whole of `hybrid/`).

Checks:

```bash
lake build ForShor.Extensions.HRSHybrid.Tests
lake build ApproxQFT Shared Hybrid Integration IntegrationAll PeakLemma PolicyIntegration
```

Selectors read by the block (`Block.shapeOf`): `submittedHybridApproxCT`'s `t1`/`t2`/`t5` cutoffs pick each
`work`/`data` slot's template (`.truncated t` → `approx_qft`, `.leadingBit t` → `leading_qft`, `.classic m` → `classic_qft` (`lowerPlan (truncPlan r m)`), none → `qft`).
The comparator member cutoffs (`wide`, `carry`, `accum`, `low`) pick the template of the
comparator's four `a = 1` members (`cmpWide` ×4, `cmpCarry` ×2, `cmpAccum` ×4, `cmpLow` ×2 per round):
`some t` → `approx_qft(t)` (the hybrid's `SiteProvider.withCmp` with `approxCTWith (policyMiddle P pl) t`),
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
(`hybrid/`: `Hybrid.Step3.step3FlagG`, `SiteProvider.coreForFlag`, `integration/ProviderStep3Flag.lean`).
`Shape.step3Flag` switches `hybrid_core`'s Step 3 to `Fw ;; G ;; Fw†` on `dataCarry ++ [flag]`, `Fd ;; P3(+N) ;; Fd†`,
`X flag`; the census is `Hybrid.hybridRowsFlag` (24 sites: `cmpWide` ×2), the skeleton one phase gradient
and no CNOT, `selectionCheck` reads the declaration (`cmpWide` ×2), and the tier compares `hybrid_core` with
`coreForFlag` and the walk with `siteListFlag`. Block keys added only under the declaration:
`families.step3` (`{"form": "flag_carry", "construction"}`); `census.ops.phase_gradient[0].calls` is 1. Without the
declaration the block is the one printed before (sample shapes unchanged).

`checks.definitions_from` names where the compared definitions live (`hybrid/` of this repository, the
seven libraries); it replaced the earlier `checks.vendored_from` (a source commit of a separate repository and
a manifest), which no consumer reads.

## Trees

`forshor_tree_policy_submission` prints the same block for a tree submission that declares
`submittedComparator := .hrsPPHybrid`, for every tree: the census, pools and selection check are computed on the
tree's own reserve function and reference layout (`lowererExtension` at `PhaseProductLowerer.ofTree`), whatever mix of
band tables and recursive nodes the palette has. Its `lowerer` record names the hybrid's theorems, which quantify over
any `PhaseProductLowerer`, as read at the tree (`ofTreeFacts`, `treeObligations`, `ofTree_angleFree`); under a declared
approximate-QFT driver it names the driver's theorems too. The IR agreement tier compares an extracted IR document
with the hybrid's terms and runs only where such a document exists, so a tree's block says it was not run.
