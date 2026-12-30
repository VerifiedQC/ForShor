# Submission

A submission is a Toom-Cook table: an arithmetic program over `k` limb registers, the interpolation points it evaluates at, and a proof that the pair satisfies four decidable side conditions (C1–C4). Everything else, the circuit, its correctness proof, the precision and the trial count, is fixed by this repository and is the same for every submission. A *policy* submission is a list of such tables indexed by operand width, so a wide table can be used at the top of the recursion and narrower ones below it.

This folder holds what a submitter writes, the check that accepts it, and the executable that prints what the resource estimator reads.

## The files

**`Template.lean`** is the file a submitter copies and edits. It holds `k`, the points, the table, and the four side-condition proofs. Each proof is a one-liner, because the conditions are decidable.

**`PolicyTemplate.lean`** is the same for a policy: the bands, each with its own table and proofs, the thresholds at which they take over, and the policy's negation method.

**`Decide.lean`** makes the four side conditions decidable, so `decide +kernel` closes them and Lean's kernel is what checks a submission, not a parser or the compiled evaluator.

**`Audit.lean`** defines `#assert_axioms`, a command that fails the build unless a declaration depends only on Lean's three standard axioms. It is what stops a submitter closing a side condition with `native_decide`, `sorry` or an axiom of their own.

**`Check.lean`** is the acceptance check: building it is the check. It runs `#assert_axioms` on the submitted table and states the certificate the table gets. Nothing in it is edited by a submitter. **`PolicyCheck.lean`** is the same for a policy, plus the check that the thresholds strictly decrease.

**`BoardCheck.lean`** is the PhaseProduct board's check of a policy for any interpolation points. The board's own checker (STO's mirror) admits only `0`, `∞` and signed powers of two and their reciprocals; for a policy with any other point (`3`, `1/3`, `5`, ...), `PolicyCheck.lean`'s `board_check` decides `Shor.Board.obligation` by `decide +kernel`: every band's table passes STO's per-table contract without its point clause (`tableCheckGeneral_iff_framework`), the exact-width threshold rule holds at width 2048 (`chainContractsTight_iff_reach`), and the compiler's exact widths are the board's on the ladder (`widthsAgree`). For a dyadic policy it is `true` outright and the document is unchanged; otherwise `forshor_policy_submission` adds `board_check` (the theorem, the width, the exact ladder). `PolicyBoardLadder.lean` (`lean_lib PolicyBoardLadder`) pins that ladder to a literal the kernel checks; the submissions verifier writes it for such a policy. `BoardCheckTests.lean` has worked instances.

**`PolicyDecide.lean`** is an advisory check, not an admissibility condition: it reports whether each band's table actually recurses on the widths the band covers, so a submitter can spot a band that is dead weight.

**`Correct.lean`** is the certificate: the reference construction's correctness theorem, which is generic in the table, restated at the precision fixed for every submission. There is no per-submission proof to write; passing the side conditions is the whole acceptance test.

**`Score.lean`** fixes the two factors of the score once, for every submission: the declared success bound at that precision, and the trial count that amplifies it to 99% on 2048-bit moduli. The gate count itself is measured outside Lean, on the emitted IR.

**`Main.lean`** is the executable `forshor_submission`, which prints the submitted table, its IR, the precision and the trial count as one JSON document. It is a printer, not a checker: everything it reports was established by the build. **`PolicyMain.lean`** is `forshor_policy_submission`, the same for a policy; it also extracts the IR at run time and checks it against the real circuit before printing.

## The negation option

A policy may choose how a negation (`valid_ops.negate`, wherever the recursion reaches one) is built and priced, with one field next to its bands: `negation := .oneQubit` (the default, if the field is left out) or `negation := .scratch`. The two are a qubit against gate-count trade. `oneQubit` uses Gidney's single-ancilla increment: one clean qubit and about `12 w` Toffolis for a `w`-bit register. `scratch` adds against a clean register of ones as wide as the operand: `w + 1` clean qubits and `2 w - 3` Toffolis. The tables, the proofs C1–C4, the thresholds, the correctness certificate and the IR are the same either way, so the field is not an admissibility condition; what changes is the resource estimate. `forshor_policy_submission` prints the method as `negation`, the charge of one negation under it as `negate_charge`, and the charge under each method as `negate_charge_by_method`; `forshor_submission` prints `negation` (always `oneQubit`: a table submission has no such option) and its charge. A resource estimator must price the IR under the method the document names.

## Running it

```bash
lake build Submission && lake exe forshor_submission > ir.json
```

```bash
lake build PolicySubmission && lake exe forshor_policy_submission > policy.json
```

The `&&` matters: if the table is inadmissible the build fails and nothing is printed.

### Order-finding readout

```bash
lake exe forshor_policy_submission --balanced --readout coherent
lake exe forshor_policy_submission --balanced --readout semiclassical
```

Coherent is the default. In the local opt-in verifier, leave the `policy` record unchanged
and add this public definition inside `namespace PolicySubmission` in the same file:

```lean
def submittedDesign : Shor.SubmissionDesign where
  readout := .semiclassical
```

Omit `submittedDesign` or use `readout := .coherent` to keep coherent readout. The
verifier checks the declaration's type and axiom dependencies before extracting IR.
This does not enable the option in hosted intake. `--readout coherent` and `--readout semiclassical`
are local preview overrides. A trusted verifier uses `--balanced --readout submitted`:
there is no override in that mode, and its output records the compiled `submitted_readout`.
Neither choice changes the arithmetic policy, declared single-run success bound or trial
count. The semiclassical document (`forshor.policy-submission-semiclassical/v1`)
contains a fixed measurement schedule (`forshor.readout-loop/v1`) and one balanced controlled
multiplication template, `ir.entry = readout_round`. Run `initY1` and then the listed steps for
`j = 0, …, referenceXWidth inst - 1` with `rounds = referenceXWidth inst`, the same
`referenceControl` in every round, and the reference arithmetic registers. Only the sample
agreement checks unroll the rounds. Use a consumer that explicitly supports this schema;
the legacy coherent IR pricer is not a measured-readout pricer.
The guarded balanced arithmetic uses the existing templates. On the reference layout its
circuit equals the every-site-split version (`balancedUSemiclassicalProgramAt_circuit_eq`,
`Balanced.referenceFits_default`), which is the version used by the width-only peak formula.

### Synthesis opt-ins

Two more optional, public declarations go inside `namespace PolicySubmission` in the same file, read
by exact name like `submittedDesign` (absent chooses the default; a `private` one, one of another
type, or one that depends on an axiom outside the allowlist is an error):

```lean
def submittedPrimitive : Shor.PrimitiveSynthesis := .catalyticB2   -- or .adaptiveB3; default .rossSelinger
def submittedFullRunDesign : Shor.FullRunDesign := Shor.FullRunDesign.quotientCatalytic   -- default .reference
```

What `lake build PolicySubmission` refuses, as kernel-checked theorems in `PolicyCheck.lean`:
a full-run design that is neither one of the eight qualified profiles (`FullRunDesign.qualified`) nor a
design body on the reference topology (the QFT backend axis, catalytic phase-product steps
`stepN := some (.catalytic ceiling)`, or synthesis methods); a full-run design with a coherent saved readout,
each with a message naming the rule. Either primitive is accepted beside a full-run design and beside the
HRS-PP-hybrid comparator (`exclusive` and `comparatorExclusive` are discharged for every pair) and priced on the
full board sharing the run's one phase gradient: `.catalyticB2` at its deterministic worst case, `.adaptiveB3` at
its expected T, which the row labels as an expectation; what can still refuse `.adaptiveB3` there is its atlas's
certified loss over the run's probe sites, not opt-in. On an ancilla-free (`.shave`) full run `.adaptiveB3` kicks
every scope the design leaves unowned in AF-B3, as on the PhaseProduct board (`AF.KickLower.KScopes.ofDecl`,
`KScopes.ofDecl_b3_full`): the product, the hybrid site, every unset step and every unset or Ross–Selinger QFT
family; the design's catalytic steps and families keep their own forms, and a step set to another backend stays plain. The `exponent` family and its rotation backend are accepted only with `readout := .coherent` in `submittedDesign`: a full
run on the semiclassical readout has no exponent register. On the coherent readout the exponent register's inverse QFT is a
site of the run, and the design may set the exponent family or its rotation backend beside the other QFT families, catalytic
phase-product steps and synthesis methods (`FullRunDesign.coherentWideOnly`, `FullRunDesign.coherentSynthesisOnly`). With
`submittedComparator := .hrsPPHybrid` the coherent readout also takes a methods-only design (`FullRunDesign.methodsOnly`: the global method, the
data, work and comparator rotations, and the Step 1, 2, 4 and 5 methods; no QFT family, no catalytic or kick step, no
exponent rotations); the exponent register's inverse QFT is then priced from the global method. A ceiling is compared
as a number and printed in lowest terms: `250e-6` is `25e-5`. What the executable refuses, because it depends on flags: a full-run
design needs `--balanced --readout submitted`; a non-default primitive needs `--balanced` or `--exact-widths`;
neither works with `--width-table`.

**Synthesis methods.** Every synthesised rotation has a method, `Shor.RotationBackend` (also named
`Shor.SynthesisMethod`): `rossSelinger` (the board formula, the default), `fallback` (KLMPP fallback
synthesis), `mixedFallback` (KLMPP mixed fallback) or `direct` (a certified Ross–Selinger word per
angle). A full-run design sets them with the global `synthesis` field, per QFT family with
`dataRotations`/`workRotations`/`scratchRotations`/`comparatorRotations`, and per step with
`step1`/`step2`/`step4`/`step5`; a per-site field overrides the global one. For example:

```lean
def submittedFullRunDesign : Shor.FullRunDesign := { synthesis := some .mixedFallback, step2 := some .direct }
```

Such a design is declared as its body (`FullRunDesign.jsonWithSynthesis`): `rotation_backend` inside a
family object, `phase_product.<step>.backend` and `synthesis.global`. Refused at build time: a method on
`exponentRotations` (the semiclassical full run has no exponent QFT), a method on a catalytic family
(no synthesised rotation), a selective kick or a catalytic step beside a method, and any multiplier
topology other than the reference one. Beside the HRS-PP-hybrid every method is offered at the hybrid's
own sites: the global method, the families' methods (the comparator family included) and the steps'
methods, which there name the hybrid's own Step 1, 2, 4 and 5 phase products. The consumer prices
`fallback` and `mixedFallback` by the engine's KLMPP mean-T laws and `direct` by its measured mean T per
angle (upper 95%); the two fallback methods add one measured ancilla to the peak, and mixed fallback
needs fresh random draws at every site on every shot.

Each optional declaration is read as its kernel value, not by name, so a compiled-code attribute cannot make
the printed selection differ from the one the build-time rules judged.

The output then carries `submitted_full_run` (`profile`, or `design` for a body, never both) and
`submitted_primitive`. These are **declarations**, not Lean-certified claims: this repository attests
the typed choice, and the circuit and its price are checked by the consumer (the results engine), which
refuses any combination it cannot price. PhaseTripleProduct policies take `submittedPrimitive` and a `rotations` `submittedPhaseLeaf`;
`PTPPolicyCheck.lean` refuses `submittedFullRunDesign`, and a `uniform` or `cma` leaf, at build time.

### Comparator opt-in (declared; refused as unpriced for now)

Three more optional, public declarations, after `import ForShor.ShorVerification.Framework.ComparatorChoice`,
read the same way:

```lean
def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid   -- default .scratch
-- absent (or `{}`) = exact CT; one optional cutoff per retained transform
def submittedHybridApproxCT : Shor.HybridApproxCT :=
  { t1 := some (.truncated 85), t5 := some (.truncated 85),   -- work: Steps 1, 5
    t2 := some (.leadingBit 85),                              -- data: Step 2, ApproxQFT's leading-bit plan
    wide := some 85, carry := some 85, accum := some 85, low := some 85 }  -- comparator a = 1 members
-- only with a catalytic `comparator` family: how its a = -M transform is built (default route A)
def submittedScaledCatalyticRoute : Shor.ScaledCatalyticRoute := .extendedHalf   -- A | B-Y | B-ext | B-pp
-- only with the hybrid: the flag-carry Step 3 (default .borrowedHelper, the hybrid as built)
def submittedHybridStep3 : Shor.HybridStep3 := .flagCarry
```

`.scratch` is the existing Step 3/4 comparator on the scratch register, and omitting the declaration and
declaring `.scratch` are the same submission: every rule below passes for it, and the printed document
gains no key; likewise a `HybridApproxCT` that cuts nothing and route A (`.inPlaceMultiply`).
`.hrsPPHybrid` ("HRS-PP-hybrid") is the streamed PhaseProduct/CT comparator, which removes the
scratch register and takes every phase product from the policy. `FullRunDesign` has a `comparator` QFT
family (default `none`, serialized only when set) for the hybrid's comparator transforms.

A `work`/`data` cutoff is a `HybridCut`: `.truncated t` is the hybrid's leading-bit truncated CT with
the policy middle (`approx_qft`), `.leadingBit t` is ApproxQFT's leading-bit plan (`leading_qft`). Neither
is a `QftChoice`'s `.approximate` target, which keeps its band meaning. The comparator's a = -M transform
has no cutoff: it is exact only.

`PhaseBackend.selectiveKick` is the research route (definition A): kicks into a shared phase gradient at
the short-dyadic product-bit turns of the uncontrolled Step 2 and Step 4 products. It carries
`{ maxGradientBits : Nat := 32, shell : KickShell := .signedProduct }`, so `.selectiveKick` is
`.selectiveKick {}` and the qualified `split-step4-kicks*` profiles are unchanged. A kick on Step 2 or Step 4 with `maxGradientBits` from 4 to 32, beside synthesis methods and the QFT families on the reference topology, is declared as a design body: `"phase_product": {"step4": {"backend": "selective_kick", "max_gradient_bits": 8}}` (`FullRunDesign.jsonWithKicks`). A kick beside a catalytic step, a multiplier topology or the exponent family has no body.

What `lake build PolicySubmission` refuses, each by its own kernel-checked rule in `PolicyCheck.lean`
(`Shor.OptIn`, `OptIn.lean`), with a message naming the rule:

| Rule | Refuses |
|---|---|
| `comparatorScratchFamily` | `.hrsPPHybrid` with any `scratch` or `scratchRotations` value, exact Ross-Selinger included |
| `comparatorFamilyNeedsHybrid` | a `comparator` QFT family with the scratch comparator |
| `comparatorFamilyExactOn` | an approximate target on the `comparator` family with `.hrsPPHybrid` and a route other than the default A (B-Y, B-ext and B-pp build the a = -M member from the family, which is exact only); with the scratch comparator the family itself is refused by `comparatorFamilyNeedsHybrid` |
| `comparatorMultiplier` | `.hrsPPHybrid` with `quotientStream` or `splitCompare` (and every profile that sets one) |
| `comparatorNegation` | `.hrsPPHybrid` with `negation := .scratch` |
| `comparatorExclusive` | nothing: discharged for every pair. Either primitive (`catalyticB2` or `adaptiveB3`) is priced on the hybrid's phase-product sites |
| `comparatorSelectiveKick` | `.hrsPPHybrid` with a Step 2 or Step 4 `selectiveKick` (a synthesis method is taken there) |
| `selectiveKickSteps` | a `selectiveKick` on Step 1 or Step 5, with any comparator |
| `selectiveKickGradientBits` | a `selectiveKick` whose `maxGradientBits` is outside 4..32, with any comparator |
| `approxCTNeedsHybrid` | `submittedHybridApproxCT` that cuts something, with the scratch comparator |
| `approxCTNotStacked` | a cutoff on a family together with an approximate `QftChoice` on the same family (`t1`/`t5`: `work`; `t2`: `data`; `wide`/`carry`/`accum`/`low`: `comparator`); an exact choice, Ross-Selinger or catalytic, and a choice on another family combine with the cutoff |
| `scaledRouteOn` | with the scratch comparator, a non-default `submittedScaledCatalyticRoute` without a catalytic `comparator` family; with `.hrsPPHybrid` every route is named |
| `step3NeedsHybrid` | `submittedHybridStep3 := .flagCarry` with the scratch comparator |
| `comparatorCatalyticStep` | nothing: discharged for every pair. Beside `.hrsPPHybrid` a catalytic step kicks the hybrid's own Step 1, 2, 4 or 5 products on the run's one gradient, so the two are priced as one run |
| `catalyticStepPrimitive` | nothing: discharged for every pair. A catalytic step takes its own step's leaves and a primitive (`catalyticB2` or `adaptiveB3`) every leaf rotation left, so the two are priced as one run |
| `primitiveGlobalSynthesis` | nothing: discharged for every pair. A primitive (`catalyticB2`, the `uniform` and `cma` leaves, or `adaptiveB3`) takes the phase-product leaf rotations and the global `synthesis` method every other rotation, so the two partition the run's rotation sites and are priced as one run |

The executable refuses any of the three without `--balanced --readout submitted`, or with
`--width-table`, and prints them as `submitted_comparator` (`"HRS-PP-hybrid"`),
`submitted_hybrid_approx_ct` (`forshor.hybrid-approx-ct/v2`) and `submitted_scaled_catalytic_route`
only when they are not the default. `PTPPolicyCheck.lean` refuses all three.

`submittedHybridStep3 := .flagCarry` (opt-in) selects the flag-carry Step 3 of the
hybrid (`hybrid/`: `Hybrid.Step3.step3FlagG`, `SiteProvider.coreForFlag`): two `comparator`
transforms of width d+2 per Step 3 instead of four, one phase gradient, no helper CNOT; the same qubits.
It is printed as `submitted_hybrid_step3: "flag_carry"`; omitted or `.borrowedHelper` prints nothing and
the hybrid is the one built before. `PTPPolicyCheck.lean` refuses it.
### Approximate-QFT driver opt-in (local draft)

forshor_aqft's `FourierChoice`, one per Fourier role of the multiplication, after
`import ForShor.ShorVerification.Framework.AqftDriver`:

```lean
def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .classic 60 }
```

Roles: `work` (Steps 1 and 5), `dataCarry` (Step 2), `scratch` (Step 4); each `.exact` (default), `.classic m`,
`.directCT t` or `.arithmeticCT t`. Omitting it and declaring `{ }` are the same submission. It is printed as
`submitted_aqft_driver` (`forshor.aqft-driver/v1`, approximated roles only) and requires `--balanced --readout submitted`.
On the hybrid the roles are realised in the hybrid's slots (`directCT` as `leading_bit`, `arithmeticCT` as `truncated`,
`classic` as `classic` (template `classic_qft`, ApproxQFT's `truncPlan`), `work` in t1 and t5, `dataCarry` in t2), and the
hybrid block is emitted with those cuts. On the reference multiplication a full-run QFT design on the other families is priced beside the driver
with one division of the pool (both ledgers carved; `aqftNotStacked` refuses a design family on a driver role).

**Unchecked premise.** `arithmeticCT t` on any role is proved (`Hybrid.AqftPeak.aqftCore_factAll`,
`Hybrid.aqftLowSpec`) **given** forshor_aqft's `ReserveFits`: the role's table (`tableWorkspaceNeed P t width`, both
sides) fits its register's reserve on the reference layout. Neither this repository nor the pricer checks that
premise; a submission that violates it is still built and priced. (The premise is width-only:
`Hybrid.AqftPeak.reserveFits_arith_iff`.) The driver's theorems are in `hybrid/` (`hybrid/integration/AqftDriver.lean`,
`AqftReferencePeak.lean`, `AqftArithScratch.lean`): CI builds them, and `scripts/AxiomCheck.lean` checks that each one
depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Rule | Refuses |
|---|---|
| `aqftParameter` | a `classic`, `directCT` or `arithmeticCT` choice with parameter 0 |
| `aqftMultiplier` | a driver with `quotientStream` or `splitCompare` |
| `aqftNotStacked` | a driver role together with a catalytic or approximate `QftChoice` on its family, or a hybrid cutoff on its slots |
| `aqftHybridScratch` | an approximate `scratch` role with `.hrsPPHybrid` (no scratch register) |
| `aqftExclusive` | nothing: discharged for every pair. The driver rebuilds its roles' transforms and a primitive (`catalyticB2` or `adaptiveB3`) takes every other phase site, so the two are priced as one run |
| `aqftCatalyticStep` | nothing: discharged for every pair. A driver and a catalytic phase-product step are built on disjoint ledgers, and the step's allowance and the driver's are claims on one synthesis pool, the ledger closing at δ/2 |
| `aqftSynthesis` | nothing: discharged for every pair. A synthesis method (global, on a QFT family, the family the driver rebuilds included, or on a step) re-synthesises the rotation sites left after the driver's transforms, at the per-rotation budget of the one pool, with either comparator |

### The PhaseProduct leaf (`submittedPhaseLeaf`)

One optional declaration chooses how every PhaseProduct leaf phase of the run is realised
(`Framework/PhaseLeaf.lean`):

```lean
def submittedPhaseLeaf : Shor.PhaseLeaf := .rotations .fallback   -- or .mixedFallback, .direct; .rotations = the default
def submittedPhaseLeaf : Shor.PhaseLeaf := .uniform               -- catalyticB2's rule
def submittedPhaseLeaf : Shor.PhaseLeaf := .cma ⟨25, 5, by decide, by decide, by decide⟩ (some 24) .fallback
def submittedPhaseLeaf : Shor.PhaseLeaf := .signedProduct          -- the signed-product leaf: fewer T per leaf, more qubits (below)
```

* `.rotations m`: the leaves are synthesised rotations by the method `m` (`Shor.RotationBackend`).
  `.rotations` (`.rossSelinger`) is the default, the same submission as omitting the declaration.
* `.uniform`: `catalyticB2`'s rule (an automatic gradient width, worst-case carry). It is the same submission
  as `submittedPrimitive := .catalyticB2`, decided by the same rules and printed as the same document.
* `.cma ceiling maxLeafBits rest`: constant-multiply-accumulate leaves within the absolute error `ceiling`
  (an `ErrorCeiling`, compared as a number). With `maxLeafBits := some k` only leaves of at most `k` bits are
  catalytic, and the wider ones keep rotations synthesised by `rest` (default `.rossSelinger`).

The leaf applies to every PhaseProduct call of the run: the reference multiplier's Step 1, 2, 4 and 5 products,
the native QFT twiddle products and the HRS-PP-hybrid's product rows. A step that `submittedFullRunDesign` sets
(`stepN := some …`) overrides it on that step. `FullRunDesign.withLeaf` states that inheritance (the effective
design a pricer reads: the leaf on every step the design leaves unset), and the tests exercise it; the rules do
not evaluate it. Every rule above keeps deciding the *declared* declarations, overrides included, exactly as
without a leaf, and the leaf adds its own rules below on its own sites. So the declared design is still held to
`fullRun_attestable` and the readout rule, and the leaf alone takes either readout. Beside the HRS-PP-hybrid the
leaf covers the hybrid's own products, Step 4 included, as the global `synthesis` method does;
`leafHybridStep4Field` keeps applying to the `step4` field. The document carries `submitted_phase_leaf` for a `rotations` leaf other than the default and
for a `cma` leaf:

```json
{"form": "rotations", "method": "fallback", "schema": "forshor.phase-leaf/v1"}
{"form": "cma", "max_error": "25e-5", "max_leaf_bits": 24, "rest": "fallback", "schema": "forshor.phase-leaf/v1"}
```

`method` and `rest` are the full-run design's method labels, `max_error` the catalytic step's exact form in
lowest terms; `max_leaf_bits` and a default `rest` are omitted. `.uniform` prints the `submitted_primitive`
object `.catalyticB2` prints, and no `submitted_phase_leaf`; the default prints nothing. A leaf takes either readout: its own sites are not a declared full-run design (`semiclassicalOnly`
reads the declared design). A `rotations` or `cma`
leaf requires `--balanced --readout submitted` (`leafOptInRefusal`); `.uniform` takes the primitive's
precondition. A PhaseTripleProduct policy takes the default and `rotations` leaves, printed through the same `PhaseLeaf.attestWith` with the `ptp` scope; `PTPPolicyCheck.lean` refuses a `uniform` or `cma` leaf (`R:leaf-ptp`, `Shor.OptIn.ptpLeafForm`) and a leaf beside a non-default `submittedPrimitive` (`R:leaf-twice`, `Shor.OptIn.ptpLeafTwice`).

| Rule | Refuses |
|---|---|
| `leafTwice` (`R:leaf-twice`) | a non-default `submittedPrimitive` together with a `submittedPhaseLeaf` other than the default (declaring the default is omission) |
| `leafRest` (`R:leaf-rest`) | a `cma` leaf with a `rest` other than the default and no `maxLeafBits` |
| `leafMaxLeafBits` (`R:leaf-max-leaf-bits`) | a `cma` leaf with `maxLeafBits := some 0` |
| `leafUniformCmaStep` | nothing: a `uniform` or `cma` leaf and a catalytic step override name disjoint leaves and are priced together |
| `leafAttestable` (`R:leaf-design`) | a `rotations` or `cma` leaf beside a multiplier topology (and every qualified profile that sets one). Every step backend (a method, `.catalytic`, an explicit `.rossSelinger`, a `selectiveKick` on Step 2 or Step 4) and every QFT family's rotation backend overrides the leaf on its own sites; the declared design is still held to the rules above |
| `leafHybridStep4Field` (`R:leaf-design`) | a `rotations` or `cma` leaf beside `.hrsPPHybrid` with a catalytic or kick `step4` (a `step4` that names a synthesis method, an explicit Ross-Selinger one included, overrides the leaf on the hybrid's own Step 4 products) |
| `primitiveDefaultStep` (`R:primitive-default-step`) | nothing: beside `.uniform` or `submittedPrimitive := .catalyticB2` an explicit `stepN := some .rossSelinger` is kept in the document as an override |
| `leafDeclaredSemiclassical` (`R:semiclassical`) | beside a `rotations` or `cma` leaf, a declared full-run design on a readout `semiclassicalOnly` refuses it on; the message says the declared design, not the leaf, is what the readout rule refuses |
| `leafAqft` (`R:leaf-aqft`) | nothing: the driver's cutoffs and the leaf's phase-product leaves are disjoint ledgers, and `aqftExclusive` is discharged for every primitive |
| `leafAqftSynthesis` (`R:leaf-aqft`) | nothing: a `rotations` leaf beside the driver is accepted on both routes |
| `signedProductAqft` (`R:signed-product-aqft`) | a `signedProduct` leaf beside an approximate-QFT driver (every other leaf is unaffected) |
| `signedProductDesign` (`R:signed-product-design`) | a `signedProduct` leaf beside a multiplier topology or a catalytic phase-product step (every other leaf is unaffected); beside a non-default `submittedPrimitive` it is refused by `leafTwice`, and on a PhaseTripleProduct policy by `ptpLeafForm` (`R:leaf-ptp`) |

`.signedProduct` builds every leaf product by the signed-product arithmetic: the same unitary, rotations and error budget, no phase-gradient register and no method or ceiling. The document carries `{"form": "signed_product", "schema": "forshor.phase-leaf/v1"}`. It holds `shellQubitsTotal lx lz = 2(lx+lz) + 2 lz + 1` qubits on an `lx x lz` leaf against the board leaf's `boardLeafQubits lx lz = 4 max(lx, lz)`; the charge `shellQubitCharge` (`2w+1` on a `w x w` leaf, `0` where the board's leaf holds more) is what an order-finding peak pays for it (`Framework/PhaseLeafQubits.lean`, `Implementation/QubitCount/LeafPeak.lean`).

## PhaseTripleProduct policy submissions

A PhaseTripleProduct policy (a width-indexed list of `Shor.PTP.PTPTable`s, each `k` within the range the table contract admits) is submitted the same way as
a PhaseProduct policy, with its own three files:

| File | Owner | What |
|---|---|---|
| `PTPPolicyTemplate.lean` | the submitter | the tables (`k`, `3 k - 2` points, the program), their point counts (`by decide`) and `PTPPolicySubmission.policy : PTP.PTPPolicy` |
| `PTPPolicyCheck.lean` | this repository | `lean_lib PTPPolicySubmission` is rooted here: `PTPPolicy.check` (thresholds strictly decrease, every table passes the contract) and `chainContractsTight 2048` (the exact-width threshold rule) by `decide +kernel`, an axiom audit, and `correct_exact`, `thresholds_at_target`, `peak_exact` stated at the policy |
| `PolicyMainShared.lean`, `PolicyMain.lean`, `PolicyMainCore.lean` | this repository | `forshor_policy_submission_core` and `forshor_tree_policy_submission_core` use the shared printers. For the HRS hybrid and, under `.shave`, J5 drivers and banded QFTs, they exit 2 with a routing diagnostic and no document. Retry those diagnostics with `forshor_policy_submission` or `forshor_tree_policy_submission` respectively. |
| `PTPPolicyMain.lean` | this repository | `lean_exe forshor_ptp_policy_submission` prints the bands (`threshold`, `k`, `points`, `ops`, in the PhaseProduct document's spelling), the negation method and the benchmark width, and `submitted_phase_leaf` for a `rotations` leaf other than the default; for a policy with a point other than `0`, `∞` and signed powers of two and their reciprocals it adds `board_check` (the theorem, the width), and the document of a policy on those points is unchanged |
| `PTPPolicyBoardLadder.lean` | the submissions verifier, for a policy with such a point | `lean_lib PTPPolicyBoardLadder`: the policy's exact ladder at the benchmark width as a literal, equal to `PTPPolicy.ladderX` by `decide +kernel`; the shipped file is the shipped template's ladder |

```bash
bash scripts/check_template_lexical.sh ForShor/ShorVerification/Submission/PTPPolicyTemplate.lean   # the lexical gate, step 1
lake build PTPPolicySubmission forshor_ptp_policy_submission && lake exe forshor_ptp_policy_submission > policy.json
```

The lexical gate is the one the PhaseProduct template uses, unchanged. It reads the file as tokens, with comments
blanked, and refuses a forbidden attribute or command wherever it sits (stacked after another attribute, after
`open … in`, in a multi-line attribute list, on a line with `namespace`), not only at the start of a line;
`scripts/test_check_template_lexical.sh` pins both what it refuses and what it lets through. It refuses compiled-code attributes
(`implemented_by`, `extern`, `csimp`) and the metaprogramming surface, which a PTP table could otherwise use to be
kernel-checked as one thing and printed as another. Nothing in a `PTPTable` or a `PTPPolicy` is a proof, so
the build's kernel checks and `#assert_axioms` are the whole of the acceptance.

What differs from the PhaseProduct submission: there is no IR, no `--balanced` and no agreement tier, since a
PhaseTripleProduct policy has no ForShor emitter; the boards count its T and qubits in the results engine
(Python, Qualtran) at exact widths. The executable does not evaluate the exact-width ladder at run time: the
compiled evaluation of that recursion takes many minutes at a `k = 8` band, and the kernel proves the same
rule in seconds at build time. Measured: a policy with bands `k = 8` and `k = 4` builds and passes in about
25 seconds; a one-band `k = 4` policy (the shipped template) in under 20.

## Tree submissions

A tree submission is a policy's bands plus a `ShorLoweringTree` that chooses a band per call of the recursion,
not per width (`Framework/Policy.lean`; the README's "The third kind: a tree"). A node of a band whose table has
arity `k` has `2k − 1` children, one per checkpoint, and each child is a tree of its own: siblings may name bands
of different arity, stop (`.leaf`) or defer to the thresholds (`.bands`).

| File | Owner | What |
|---|---|---|
| `TreePolicyTemplate.lean` | the submitter | the bands as in `PolicyTemplate.lean`, the tree, and `TreePolicySubmission.policy : ShorTreeSubmission` with `wellFormed := by decide +kernel` |
| `TreePolicyCheck.lean` | this repository | `lean_lib TreePolicySubmission` is rooted here: `#assert_axioms` on the policy, the design selectors resolved and held to the rules of `OptIn.lean`, and `correct`, `ccorrect`, `preserves_clean`, `cpreserves_clean`, `orderFinding_correct`, `orderFinding_correct_balanced` (and their semiclassical forms) stated at the submission |
| `TreeDocument.lean`, `TreePolicyMain.lean` | this repository | `lean_exe forshor_tree_policy_submission` prints the submission as data (`raw`: bands, options, the tree in preorder), its node count and depth, and the Lean-model price at the widths it is given (`p<n>` and `m<n>` also walk the plan and the built circuit, as cross-checks) |
| `TreeCorrect.lean` | this repository | `Shor.tree_submission_correct`, the counterpart of `policy_submission_correct` |
| `TreeCorrectBalanced.lean` | this repository | `Shor.tree_submission_correct_balanced` and `…_semiclassical_balanced`: the balanced circuits the full board prices, as for a band policy |
| `TreeTests.lean` | this repository | `lean_lib TreeTests`: worked examples on the shipped tree, including siblings of different arity |

```bash
lake build TreePolicySubmission forshor_tree_policy_submission && lake exe forshor_tree_policy_submission 2048 > tree.json
```

The printed document is evaluation. A checker binds it to the submitted object by building a generated module
that proves `Shor.TreeDoc.raw TreePolicySubmission.policy = <the printed data>` by `decide +kernel`, and proves the
ranked qubit count from `Shor.Tree.signedPhaseProductQubitsF` at the board width in another (both modules import
only `TreePolicyTemplate`, `TreeDocument` and `TreeQubitsFast`, all built by `lake build TreePolicySubmission`).
A third generated module, `TreePolicyWidths.lean`, proves `TreePolicyWidths.widths`: the widths every call of the
tree is handed, as `Shor.Tree.widthCodeF` evaluates them, by `decide +kernel`. The document also carries
`board_tables`: `TreePolicySubmission.board_tables` proves the board's per-table contract on every band
(`Shor.Board.tableObligation`, `BoardCheck.lean`), for a palette on dyadic points as for any other. A tree is never
held to the band ladder's threshold rule (STO's mirror), which has no role for a tree. Beyond the interface, a consumer of a tree reads the lowered products' footprint
and the controlled product's peak; both hold for every tree (`Shor.PhaseProductLowerer.treeObligations`,
`Implementation/Lowerer/Facts.lean`).
A tree adds one obligation to a policy's, `wellFormed`. A malformed node would still lower correctly (as a leaf);
the check is there so that the tree that is priced is the tree that was submitted.

A tree is one implementation of the PhaseProduct interface (`Implementation/Lowerer/Statement.lean`), so a tree
submission takes every design selector a policy submission takes (`submittedDesign`, `submittedFullRunDesign`,
`submittedPrimitive`, `submittedComparator`, `submittedHybridApproxCT`, `submittedScaledCatalyticRoute`,
`submittedHybridStep3`, `submittedAqftDriver`, `submittedPhaseLeaf`), declared in `TreePolicyTemplate.lean` under `TreePolicySubmission`. `TreePolicyCheck.lean`
resolves them as `PolicyCheck.lean` does and decides the same rules (`OptIn.lean`, shared by both), with the same
messages; `TreePolicyMain.lean` appends the selections to the document in the keys a policy's export uses, and with
the HRS-PP-hybrid comparator the `hybrid` block, whose census and pools are on the tree's own reserve function
(`Extensions/HRSHybrid/Block.lean`, `lowererExtension`). Nothing in either file is specific to trees.

Three further facts are proved for every lowerer built from a policy, a tree or a forest of trees, so a
consumer of the interface need not restrict itself to bands. The semiclassical circuit lowered through a lowerer
returns to its base set and peaks at its size plus one modular multiplication's peak, plain, balanced, and
balanced with every site split (`Shor.PhaseProductLowerer.semiclassical_peak_eq`, `…_balanced`, `…_U`,
`Implementation/Lowerer/Readout/Peak.lean`); at a band policy these are upstream's statements
(`ofPolicy_semiclassical_peak_eq`). On the balanced reference layout over a lowerer every site fits the default
rule (`Shor.PhaseProductLowerer.Balanced.reference_fitsL`). And the lowered signed phase product, controlled or
not, has the same shape whatever its angle (`Shor.PhaseProductLowerer.AngleFree`, instances `ofPolicy_angleFree`,
`ofTree_angleFree`, `ofForest_angleFree`), so every angle-blind count of it, such as a gate census, does not
read the angle.
