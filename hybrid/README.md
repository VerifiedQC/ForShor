# `hybrid/`: the HRS-PP hybrid comparator and the approximate-QFT driver

A modular multiplier for ForShor's order-finding circuits in which the comparator of Steps 3 and 4 is a streamed
comparator built from phase products and Cooley–Tukey transforms, so that it needs no scratch register, together
with the approximate-QFT driver (a `FourierChoice` per Fourier role of the multiplication). Everything is stated
against ForShor's own semantics (`LowGate`, `Model.qs`, `ShorLoweringPolicy`) and imports ForShor's modules
directly; module names are those of this tree (`srcDir` in `lakefile.lean`).

| library | source | content |
|---|---|---|
| `ApproxQFT` | `ApproxQFT/` | approximate Cooley–Tukey and truncated QFT plans, their lowering, error bounds, phase censuses and table forms |
| `Shared` | `shared/` | the physical PhaseProduct layer (`PhaseProduct.*`: circuits, adders, KMY and grid providers, loans and authority), `Primitive`, `Phased`, `StreamedComparator.StreamMath` |
| `Hybrid` | `Hybrid/` | the comparator, Steps 3 and 4 (borrowed-helper and flag-carry forms), the site provider and its slots, layouts, census of the core |
| `Integration`, `IntegrationAll` | `integration/` | the hybrid core substituted into ForShor's modular multiplication: exact and approximate cores, reduced (scratch-free) forms, fixtures and exports |
| `PeakLemma` | `integration/` | the qubit peak of the core on ForShor's walk |
| `PolicyIntegration` | `integration/` | the core with the submission's policy products, the whole measured and coherent circuits, 2048-bit instances, census tables, the comparator-member cuts, the flag-carry Step 3 and the approximate-QFT driver |

What is proved (every theorem below is in `scripts/AxiomCheck.lean`, which checks it uses only `propext`,
`Classical.choice` and `Quot.sound`):

* **The core.** `Hybrid.largestSquareCore_eval`: the hybrid core's evaluator equals ForShor's approximate
  arithmetic gate on the core's input code; `Hybrid.hybridCore_error`: its distance to the ideal multiplier;
  `Hybrid.largestSquareCore_support`, `Hybrid.largestSquareCore_reduced`: its used qubits lie in the core's own
  registers (`coreOwned`, no scratch allocation) and it intertwines the reduced, scratch-free state space; `Hybrid.approxReducedCore_intertwines`, `Hybrid.approxReducedCore_error`:
  the same with approximate Cooley–Tukey transforms, with the transform allowance added to the error.
* **Whole circuits at 2048 bits.** `Hybrid.measuredHybrid2048_success`, `Hybrid.approxMeasuredHybrid2048_success_standard`
  (measured readout) and `Hybrid.approxCoherentHybrid2048_success_standard` (coherent readout): ForShor's
  order-finding success bound with the hybrid core in every controlled multiplication, at every odd 2048-bit
  modulus (any admissible policy whose width-only fit the reserves hold, or `standardPolicy2` at the measured
  cutoffs); `Hybrid.measuredHybrid2048_peak_standard`, `Hybrid.coherentHybrid2048_peak_standard`: their qubit
  peaks on ForShor's walk; `Hybrid.measured_side_by_side_2048`, `Hybrid.coherent_side_by_side_2048`,
  `Hybrid.StaticLayout.static_side_by_side_2048`: the same quantities beside ForShor's reference circuit;
  `Hybrid.balancedMeasured_summary_2048`, `Hybrid.balancedCoherent_summary_2048` and the `cmpStacked*` summaries:
  the balanced and fully stacked providers at the board's exact width rule.
* **Census.** `Hybrid.siteList_rows`, `Hybrid.census_coreFor`, `Hybrid.census_coreSkeleton`, `Hybrid.siteList_forShor`,
  `Hybrid.census_scaledQFTLowering`, `Hybrid.scaledCT_policy_eq_scaledQFTLowering`: the core's sites per round in
  closed form, which `ForShor/Extensions/HRSHybrid` compares with the emitted templates; the 2048-bit tables
  `Hybrid.cmpStackedCensus_2347` / `_2153` and `Hybrid.classicCensus_2347` / `_2153` are kernel-checked.
* **Flag-carry Step 3.** `Hybrid.Step3.step3FlagG_upstream_on_code`, `Hybrid.Step3.step3FlagG_error`,
  `Hybrid.SiteProvider.coreFlag_eq_core`, `Hybrid.siteListFlag_rows`, `Hybrid.census_coreForFlag`,
  `Hybrid.siteListFlag_forShor`.
* **Approximate-QFT driver.** `Hybrid.aqftMeasured_dist`, `Hybrid.aqftCoherent_dist` and the peaks
  `Hybrid.AqftPeak.aqftMeasured_factAll`, `Hybrid.AqftPeak.aqftCoherent_factAll` on the reference core;
  `Hybrid.aqftHybridMeasured_dist`, `Hybrid.aqftHybridCoherent_dist`, `Hybrid.aqftHybridCore_peak` on the hybrid;
  `Hybrid.AqftPeak.reserveFits_arith_iff`: the reserve premise of `arithmeticCT t` is a width-only inequality
  (`ForShor/ShorVerification/Submission/README.md` lists it as an unchecked premise).

Not claimed here: a synthesized Clifford+T implementation, or that the 2048-bit census equals a literal 2048-bit
export (the census theorems are about the closed form; `Extensions/HRSHybrid` compares the emitted templates with
it, at sampled widths and by the census walk).

The emitted-block tier of `ForShor/Extensions/HRSHybrid` takes the hybrid's terms at a lowerer
(`PhaseProductLowerer`): a band policy is the lowerer `PhaseProductLowerer.ofPolicy P` and its block is the one
printed before. The terms in this directory still lower their phase products by a band policy
(`Hybrid.PolicyRoot`, `Hybrid.policyMiddle`), so for a tree submission (no extracted IR document, a table chosen
per call) the block carries the census, the pools and the selection check on the lowerer's own reserves and
layout, and states that the IR agreement tier is not run; that tier compares instantiated documents with these
terms and applies to band policies only.

Build and check:

```bash
lake build ApproxQFT Shared Hybrid Integration IntegrationAll PeakLemma PolicyIntegration
lake env lean scripts/AxiomCheck.lean
```

The modules print their own axiom audits (`#print axioms`) as build information.
