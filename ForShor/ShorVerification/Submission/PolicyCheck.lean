import ForShor.ShorVerification.Submission.PolicyTemplate
import ForShor.ShorVerification.Submission.PolicyDecide
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.ComparatorChoice
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.ShorVerification.Submission.Correct
import ForShor.ShorVerification.Submission.Score
import ForShor.Emit.Reflect.Driver
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.Emit.IR.Json

/-!
# The acceptance check for a policy submission

`lean_lib PolicySubmission` is rooted here, so **building this file is the
check**. Nothing in it is edited by a submitter; everything it touches comes
from [`PolicyTemplate.lean`](PolicyTemplate.lean), which is the file a policy
submitter owns.

What the build establishes, and — as with the single-table check — it is
worth being precise about which is which.

## Kernel-checked, and audited

`PolicySubmission.policy` carries, per band, proofs of C1–C4 for that band's
table, written in `PolicyTemplate.lean` and reduced by Lean's kernel; and one
proof that the thresholds strictly decrease. `#assert_axioms` then reads the
axioms the finished term actually depends on and fails unless they lie inside
`propext`, `Classical.choice`, `Quot.sound` — so `native_decide`
(its compiled-evaluator axiom), `sorry` (`sorryAx`) and a submitter's own `axiom` are
all rejected by name. See [`Audit.lean`](Audit.lean).

Passing those obligations is not evidence that the policy is admissible, it
*is* admissibility: `Shor.policy_submission_correct` is generic in the
policy, so it applies to `policy` with no further work and gives the same
proved success bound every other submission gets. A table submission is the
one-band policy at threshold `0`
(`Shor.ShorPolicySubmission.ofSetup`), and `Shor.submission_correct` is
literally a corollary of the policy theorem.

The policy's `negation` option (how a negation is built and priced, `oneQubit` unless the template says
`scratch`) is not an obligation: it changes the resource estimate and nothing the kernel checks here
(`Shor.ShorLoweringPolicy.withNegation_admissible`; the certificate below is generic in the policy,
negation included).

## Checked by evaluation, at sampled widths

`Shor.Reflect.buildPolicyDoc` (run by the executable) builds the IR a resource estimator reads: one
dispatcher per phase-product flavour, one body template per band, and the
shared `qft`/`shor_gate`/`shor`/leaf templates.
`Shor.Reflect.policySubmissionChecks` then compares it against the real
compiled circuit. The document's two dispatchers must be exactly
`dispatcherTemplate` of this policy, whose routing is proved. The sampled
checks run on the *probe submission*: the same band setups in the same
order, so the same band bodies and `coeff` offsets, at the smallest strictly
decreasing thresholds where each band's table shrinks (a band whose table
never shrinks is probed at the leaf, as the compiler treats it), with the
dispatchers rebuilt for it. There, the first band of each distinct table has its body
instantiated **one level deep** at its probe threshold, with child calls
treated as the phase-product leaves the compiler emits there (and each call's
width and capacity arguments checked against the registers it passes), and
compared with the compiler's one-level step on the real layout; every later
band with the same table must be that body with its `coeff` indices shifted.
Then the document is instantiated at **full depth** at the widths reaching
one, two and three levels of the probe's own recursion, provided they fit
a leaf budget (`policyFullDepthLeafBudget`). Then `qft` at odd widths where
the split straddles the lowest probe threshold, the leaves, and the
reference Shor instances. The cost depends on the distinct tables only, not
on the submission's thresholds.

Instantiating the entry template exercises the whole stack at once: the
dispatcher's guard chain, the band body it routes to, and the recursion back
through the dispatcher. A width at the top of the policy therefore covers
every band the chain descends through.

**This tier is evaluation, not proof**, exactly as for a single table: the
IR is not proved equal to the circuit at every width. One part of it *is*
proved, and is worth naming — `IR.dispatcherCallAt_dispatcherTemplate` shows
the emitted guard chain picks the same band as `ShorLoweringPolicy.choose`
at every width, so which body a width routes to is not something the
sampling has to establish.
-/

namespace Shor.SubmissionDesign

/-- Read a declaration by its exact environment name, not by namespace resolution.
Only an absent declaration chooses the legacy design. -/
def resolveDeclaration (name : Lean.Name) (sourceModule : Option Lean.Name := none) : Lean.Elab.Term.TermElabM Lean.Expr :=
  _root_.Shor.resolveOptional ``Shor.SubmissionDesign ``Shor.SubmissionDesign.legacy name sourceModule

/-- Selected once at build time from the same template as `PolicySubmission.policy`. -/
def resolved : SubmissionDesign := by_elab
  resolveDeclaration `PolicySubmission.submittedDesign
    (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.Shor.SubmissionDesign.resolved

end Shor.SubmissionDesign

/-! The opt-in rules are defined before the policy namespace, so the names below cannot be shadowed by a
submission. -/

namespace Shor.OptIn

/-- A full-run design is attestable: a qualified profile, or a design body the consumer can read
(QFT backend axis with catalytic phase-product steps or synthesis methods, on the reference topology).
Anything else is refused, never priced. -/
def attestable (d : _root_.Shor.FullRunDesign) : Bool := d.label?.isSome || d.body?.isSome

/-- `attestable`, and on the coherent readout also an exponent-only design: there the
exponent register's inverse QFT is a site of the run, and its body is `FullRunDesign.coherentBody?`.
On the semiclassical readout this is `attestable` exactly (`attestableOn_semiclassical`), so the
exponent family stays refused there (`R:exponent-measured`). -/
def attestableOn (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout) : Bool :=
  attestable d || (r == .coherent && d.exponentOnly)

/-- `R:exclusive`, narrowed to `adaptiveB3`. `catalyticB2` has a deterministic
worst-case T, so it is priced on the full order-finding board beside a full-run design, sharing the
run's one phase gradient. `adaptiveB3`'s T is an expected count, which no ranked board takes: it stays
a standalone-board primitive and is refused together with a full-run design. Every pair the earlier
rule (`d == .reference || p == .rossSelinger`) accepted is still accepted (`exclusive_of_legacy`). -/
def exclusive (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  d == .reference || p != .adaptiveB3

/-- A full-run design is priced on the semiclassical readout, except an exponent-only design, which
names the coherent readout's exponent QFT (`attestableOn` refuses it on the semiclassical one). -/
def semiclassicalOnly (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout) : Bool :=
  d == .reference || r == .semiclassical || d.exponentOnly

open Lean Elab Tactic in
elab "full_run_attestable_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with either catalytic phase-product steps or synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), on the reference multiplier topology: remove the multiplier topology, selective kicks, synthesis methods beside a catalytic step, and the exponent family and its rotations (a full run has no exponent register), or use a qualified profile. On the coherent readout the exponent family alone is offered: a design that sets `exponent` and nothing else."

open Lean Elab Tactic in
elab "full_run_exclusive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign and submittedPrimitive := .adaptiveB3 are both set, and that pair is not qualified (Shor.OptIn.exclusive): adaptiveB3's T is an expected count, and the full order-finding board ranks deterministic T only. Use .catalyticB2 (deterministic worst case), or remove one of them."

open Lean Elab Tactic in
elab "full_run_semiclassical_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused: a full run is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign. On the coherent readout only the exponent QFT family is offered: a design that sets `exponent` and nothing else."

/-! ### The comparator choice

Each rule is one refusal class, true for the defaults (`.scratch`, exact CT, route A, no selective
kick: so a policy that omits `submittedComparator` or declares `.scratch` passes every one of them
exactly as before), and each
names one cause, so that two causes never share a message. The hybrid itself is accepted: it is
priced by the consumer's comparator overlay, and every rule below refuses only a combination it
cannot take. -/

/-- `R:cmp-scratch-family`. The hybrid has no scratch register, so no `scratch` family value names a
site, the all-exact Ross–Selinger value included. -/
def comparatorScratchFamily (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || (d.scratch.isNone && d.scratchRotations.isNone)

/-- `R:cmp-family-without-hybrid`. The `comparator` QFT family names the hybrid's comparator
transforms; the scratch comparator has none (its transform is the `scratch` family). -/
def comparatorFamilyNeedsHybrid (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .hrsPPHybrid || (d.comparator.isNone && d.comparatorRotations.isNone)

/-- `R:cmp-approx-inside`, the `a = −M` member only. A `QftChoice` on the `comparator` family applies
to every comparator member, the `a = −M` transform on lowWork included, and that member is exact only
(an approximate `a = −M` transform drops a phase factor). The `a = 1` members are approximated by
`submittedHybridApproxCT`'s comparator cutoffs instead. -/
def comparatorFamilyExact (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || d.comparator.all (fun q => q.target == .exact)

/-- `R:cmp-multiplier`. The hybrid replaces the reference multiplier's Steps 3 and 4; it is a
different construction from `quotientStream` and from `splitCompare`. -/
def comparatorMultiplier (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || d.multiplier == .reference

/-- `R:cmp-negation`. The hybrid route prices the default negation only; the `scratch` negation
method adds to the very register the hybrid removes. -/
def comparatorNegation (c : _root_.Shor.ComparatorChoice) (n : _root_.Shor.NegationMethod) : Bool :=
  c == .scratch || n == .oneQubit

/-- `R:exclusive`, the comparator form, narrowed to `adaptiveB3`. `catalyticB2` is
priced on the hybrid's phase-product sites, sharing the run's one phase gradient; `adaptiveB3`'s
expected-count T is taken by no ranked board. Every pair the earlier rule
(`c == .scratch || p == .rossSelinger`) accepted is still accepted (`comparatorExclusive_of_legacy`). -/
def comparatorExclusive (c : _root_.Shor.ComparatorChoice) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  c == .scratch || p != .adaptiveB3

/-! The narrowing, as theorems: each rule only admits more than before, admits `catalyticB2`
with every design and comparator, and still refuses `adaptiveB3` off the defaults. -/

theorem exclusive_of_legacy (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (h : (d == .reference || p == .rossSelinger) = true) : exclusive d p = true := by
  unfold exclusive; revert h; generalize (d == _root_.Shor.FullRunDesign.reference) = b
  cases b <;> cases p <;> decide

theorem exclusive_catalyticB2 (d : _root_.Shor.FullRunDesign) : exclusive d .catalyticB2 = true := by
  unfold exclusive; generalize (d == _root_.Shor.FullRunDesign.reference) = b; cases b <;> decide

theorem exclusive_reference (p : _root_.Shor.PrimitiveSynthesis) : exclusive .reference p = true := by
  have h : (_root_.Shor.FullRunDesign.reference == _root_.Shor.FullRunDesign.reference) = true := by decide
  unfold exclusive; rw [h]; rfl

theorem exclusive_adaptiveB3 (d : _root_.Shor.FullRunDesign) (h : (d == .reference) = false) :
    exclusive d .adaptiveB3 = false := by
  unfold exclusive; rw [h]; rfl

theorem comparatorExclusive_of_legacy (c : _root_.Shor.ComparatorChoice) (p : _root_.Shor.PrimitiveSynthesis)
    (h : (c == .scratch || p == .rossSelinger) = true) : comparatorExclusive c p = true := by
  revert h; cases c <;> cases p <;> decide

theorem comparatorExclusive_catalyticB2 (c : _root_.Shor.ComparatorChoice) :
    comparatorExclusive c .catalyticB2 = true := by
  cases c <;> decide

theorem comparatorExclusive_adaptiveB3 : comparatorExclusive .hrsPPHybrid .adaptiveB3 = false := by decide

#assert_axioms _root_.Shor.OptIn.exclusive_of_legacy
#assert_axioms _root_.Shor.OptIn.exclusive_catalyticB2
#assert_axioms _root_.Shor.OptIn.exclusive_reference
#assert_axioms _root_.Shor.OptIn.exclusive_adaptiveB3
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_of_legacy
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_catalyticB2
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_adaptiveB3

/-- `R:cmp-selective-kick`. `selectiveKick` (definition A) on the hybrid's Step 2 and Step 4 products
(root R2, P4a/P4b) is not priced yet: it is wired after the phase-step catalysis (CMA) plumbing.
Steps 1 and 5 are `R:kick-step`, for every comparator. Temporary. -/
def comparatorSelectiveKick (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || !(_root_.Shor.PhaseBackend.isSelectiveKick d.step2 || _root_.Shor.PhaseBackend.isSelectiveKick d.step4)

/-- `R:kick-step`. `selectiveKick` acts on the uncontrolled, fixed-coefficient products of Steps 2 and 4
only; Steps 1 and 5 are controlled, with round-dependent angles (definition A). -/
def selectiveKickSteps (d : _root_.Shor.FullRunDesign) : Bool :=
  !(_root_.Shor.PhaseBackend.isSelectiveKick d.step1 || _root_.Shor.PhaseBackend.isSelectiveKick d.step5)

/-- `R:kick-gradient-bits`. Every selective kick's `maxGradientBits` lies in 4..32 (the research
contract). -/
def selectiveKickGradientBits (d : _root_.Shor.FullRunDesign) : Bool :=
  [d.step1, d.step2, d.step4, d.step5].all _root_.Shor.PhaseBackend.kickBitsOffered

/-- `R:cmp-approx-ct-without-hybrid`. The cutoffs name the hybrid's own transforms (Steps 1, 2, 5 and
the comparator members); the scratch comparator's core has no such transform. `a` is canonical
(`HybridApproxCT.canon`): a declaration that cuts nothing is omission. -/
def approxCTNeedsHybrid (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.HybridApproxCT) : Bool :=
  c == .hrsPPHybrid || a.isNone

/-- A family's `QftChoice` that leaves the family as built: absent, or Ross–Selinger exact (which
collapses to the default). -/
def leavesFamily (q : Option _root_.Shor.QftChoice) : Bool :=
  q.all fun q => q.backend == .rossSelinger && q.target == .exact

/-- `R:cmp-approx-stacked`, within one family only. A family whose transforms carry a
cutoff is built by that cutoff, so a catalytic or approximate `QftChoice` on the same family would be a
second construction of the same transforms. Across families (say `t1`/`t5` cut and a `data` choice)
the two are priced together and admitted. -/
def approxCTNotStacked (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.HybridApproxCT)
    (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || a.all fun a =>
    (!a.cutsWork || leavesFamily d.work) && (!a.cutsData || leavesFamily d.data) &&
      (!a.cutsComparator || leavesFamily d.comparator)

/-- `R:cmp-route-without-catalytic`. The route builds the comparator's `a = −M` transform under a
catalytic `comparator` family; without one it names nothing. -/
def scaledRouteNeedsCatalytic (r : _root_.Shor.ScaledCatalyticRoute) (d : _root_.Shor.FullRunDesign) : Bool :=
  r == .inPlaceMultiply || d.comparator.any (·.backend == .catalytic)

/-! ### The synthesis methods

A synthesis method (`RotationBackend`: `fallback`, `mixedFallback`, `direct`) re-synthesises the
rotations of the site it names: a QFT family, a phase-product step, or every site (the global
`synthesis` field, which beside the HRS-PP-hybrid reaches the comparator's own rotations too). A
step's method names that step's phase products on whichever multiplier the run has: the reference
multiplier's Step 1, 2, 4 or 5 product, or beside the HRS-PP-hybrid the hybrid's own Step 1, 2 and 5
products (Step 4: `comparatorStep4Method`). The rules below refuse what a method cannot name. Each holds for the defaults and
for every qualified profile, so nothing that was accepted before is refused. -/

/-- `R:fallback-exponent`. A full run is priced on the semiclassical readout, which has no exponent
QFT, so an exponent rotation method names no rotation. -/
def fallbackExponent (d : _root_.Shor.FullRunDesign) : Bool :=
  d.label?.isSome || !_root_.Shor.RotationBackend.isMethod d.exponentRotations

/-- `R:fallback-catalytic`. A catalytic family's kept phases are exact additions into the shared
gradient, so the family has no synthesised rotation for a synthesis method to synthesise. -/
def fallbackNotCatalytic (d : _root_.Shor.FullRunDesign) : Bool :=
  d.rotationFamilies.all fun (_, q, r) =>
    !(_root_.Shor.RotationBackend.isMethod r && q.any (·.backend == .catalytic))

/-- `R:cmp-step4-method`. A synthesis method on Step 4 beside the HRS-PP-hybrid. The hybrid removes the
scratch comparator's work x scratch product, which is the Step 4 phase product a step method names on the
reference multiplier; the hybrid's own Step 4 products (the streamed comparator's two halves) are a
different inventory, and wave 1 offers step methods beside the hybrid on Steps 1, 2 and 5 only. The
explicit Ross-Selinger default is accepted; the global `synthesis` field and the QFT families' rotation
fields are not step fields and are unaffected. -/
def comparatorStep4Method (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || !_root_.Shor.RotationBackend.isMethod (d.step4.bind _root_.Shor.PhaseBackend.method?)

open Lean Elab Tactic in
elab "comparator_step4_method_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a synthesis method on `step4` (Shor.OptIn.comparatorStep4Method): a Step 4 method names the scratch comparator's work x scratch product, which the hybrid removes, and the hybrid's own Step 4 products are a different inventory. Beside the hybrid, step methods take Steps 1, 2 and 5; the QFT families' rotations and the global `synthesis` field take a method too."

open Lean Elab Tactic in
elab "fallback_exponent_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.fallbackExponent): a full run is priced on the semiclassical readout, which has no exponent QFT, so a synthesis method on `exponentRotations` names no rotation. Remove it."

open Lean Elab Tactic in
elab "fallback_catalytic_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.fallbackNotCatalytic): a catalytic QFT family applies its kept phases as exact additions into the shared phase gradient, so it has no synthesised rotation for a synthesis method. Drop that family's rotation backend, or use the Ross-Selinger backend for the family."
/-- `R:step3-without-hybrid`. The flag-carry Step 3 is a Step 3 of the HRS-PP-hybrid; the scratch
comparator has no such step. -/
def step3NeedsHybrid (c : _root_.Shor.ComparatorChoice) (s : _root_.Shor.HybridStep3) : Bool :=
  c == .hrsPPHybrid || s == .borrowedHelper

/-! ### Catalytic phase-product steps beside the other opt-ins

A catalytic step (`PhaseBackend.catalytic`) is priced on the reference multiplier's own Step 1/2/4/5
products, with the semiclassical readout and the QFT families on one catalyst register. The two rules
below refuse the two opt-ins that act on those same products and are not composed with it. Each holds
for the defaults and for every qualified profile (no profile has a catalytic step). -/

/-- `R:cmp-catalytic-step`. The HRS-PP-hybrid builds its own Step 1, 2, 4 and 5 phase products; a
catalytic step names the reference multiplier's products, which the hybrid does not run. -/
def comparatorCatalyticStep (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || !d.anyCatalyticStep

/-- `R:catalytic-step-primitive`. `catalyticB2` re-synthesises every phase-product leaf rotation of the
run, and a catalytic step replaces those same leaves of its step by constant-multiply-accumulate
leaves; the two are not priced together. -/
def catalyticStepPrimitive (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  p == .rossSelinger || !d.anyCatalyticStep

/-- `R:primitive-global-synthesis`. `catalyticB2` re-synthesises every phase-product leaf rotation of
the run as a kick into its phase gradient, and the global `synthesis` method names every other rotation
of the run; the two are not priced together. A method on a QFT family or a phase-product step stays
admitted: its sites stay Ross-Selinger rotations of the primitive's projection. -/
def primitiveGlobalSynthesis (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  p == .rossSelinger || !_root_.Shor.RotationBackend.isMethod d.synthesis

open Lean Elab Tactic in
elab "comparator_catalytic_step_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a catalytic phase-product step (Shor.OptIn.comparatorCatalyticStep): a catalytic step is priced on the reference multiplier's Step 1, 2, 4 and 5 products, and the HRS streamed comparator builds its own. Remove the catalytic step from submittedFullRunDesign, or keep the scratch comparator."

open Lean Elab Tactic in
elab "catalytic_step_primitive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedPrimitive is refused together with a catalytic phase-product step (Shor.OptIn.catalyticStepPrimitive): the primitive re-synthesises the phase-product leaf rotations that the catalytic step replaces, and the two are not priced together. Remove submittedPrimitive, or the catalytic step."

open Lean Elab Tactic in
elab "primitive_global_synthesis_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedPrimitive is refused together with a global synthesis method (Shor.OptIn.primitiveGlobalSynthesis): the primitive re-synthesises every phase-product leaf rotation of the run, and the global `synthesis` field names every other rotation, so the two are not priced together. Name the QFT families and phase-product steps instead, or remove submittedPrimitive."

open Lean Elab Tactic in
elab "comparator_scratch_family_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a scratch QFT family (Shor.OptIn.comparatorScratchFamily): the hybrid has no scratch register, so no `scratch` or `scratchRotations` value names a site, the exact Ross-Selinger value included. Remove the scratch family from submittedFullRunDesign."

open Lean Elab Tactic in
elab "comparator_family_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyNeedsHybrid): the `comparator` QFT family names the HRS-PP-hybrid comparator transforms, and this policy keeps the scratch comparator, whose transform is the `scratch` family. Remove the comparator family, or select submittedComparator := .hrsPPHybrid."

open Lean Elab Tactic in
elab "comparator_family_exact_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyExact): a QftChoice on the `comparator` family applies to every comparator member, including the a = -M transform on lowWork, which is exact only. Use `target := .exact` on the comparator family, and approximate the a = 1 members with submittedHybridApproxCT's cutoffs wide, carry, accum and low."

open Lean Elab Tactic in
elab "comparator_multiplier_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a multiplier topology (Shor.OptIn.comparatorMultiplier): the hybrid replaces Steps 3 and 4 of the reference multiplier and is a different construction from quotientStream and splitCompare. Remove the multiplier topology (and every profile that sets one) from submittedFullRunDesign."

open Lean Elab Tactic in
elab "comparator_negation_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with `negation := .scratch` (Shor.OptIn.comparatorNegation): the hybrid route takes the default negation only. Set `negation := .oneQubit` or delete the line."

open Lean Elab Tactic in
elab "comparator_exclusive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid and submittedPrimitive := .adaptiveB3 are both set, and that pair is not qualified (Shor.OptIn.comparatorExclusive): adaptiveB3's T is an expected count, and the hybrid is priced on ranked boards, which take deterministic T only. Use .catalyticB2 (deterministic worst case), or remove one of them."

open Lean Elab Tactic in
elab "comparator_selective_kick_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): selectiveKick on the hybrid's Step 2 and Step 4 products is not priced yet; it is wired after the phase-step catalysis (CMA) plumbing. Remove it from submittedFullRunDesign."

open Lean Elab Tactic in
elab "selective_kick_steps_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.selectiveKickSteps): selectiveKick acts on the uncontrolled, fixed-coefficient phase products of Steps 2 and 4 only; Steps 1 and 5 are controlled, with angles that depend on the round. Remove selectiveKick from step1 and step5."

open Lean Elab Tactic in
elab "selective_kick_gradient_bits_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.selectiveKickGradientBits): a selectiveKick's maxGradientBits must lie in 4..32 (default 32)."

open Lean Elab Tactic in
elab "approx_ct_hybrid_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedHybridApproxCT is refused (Shor.OptIn.approxCTNeedsHybrid): its cutoffs name the HRS-PP-hybrid's own transforms (Steps 1, 2, 5 and the comparator members), and this policy keeps the scratch comparator. Remove submittedHybridApproxCT, or select submittedComparator := .hrsPPHybrid."

open Lean Elab Tactic in
elab "approx_ct_stacked_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedHybridApproxCT is refused together with a QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so a catalytic or approximate QftChoice on the same family would build them twice. Drop that family's QftChoice (or make it Ross-Selinger exact), or its cutoffs; across families the two combine."

open Lean Elab Tactic in
elab "scaled_route_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteNeedsCatalytic): it chooses how the comparator's a = -M transform is built under a catalytic `comparator` QFT family, and this design has none. Remove submittedScaledCatalyticRoute (route A is the default), or set the comparator family's backend to `.catalytic`."

open Lean Elab Tactic in
elab "step3_hybrid_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedHybridStep3 := .flagCarry is refused (Shor.OptIn.step3NeedsHybrid): the flag-carry Step 3 is a Step 3 of the HRS-PP-hybrid comparator, and this policy keeps the scratch comparator. Remove submittedHybridStep3, or select submittedComparator := .hrsPPHybrid."

/-! ### The approximate-QFT driver (`submittedAqftDriver`)

One rule per refusal class, each true for omission and for the all-exact driver (`AqftDriver.canon`),
so a policy that declares nothing is decided exactly as before. -/

/-- The driver's roles that are approximated, after canonicalisation. -/
def aqftRoles (a : Option _root_.Shor.AqftDriver) : List (String × _root_.Shor.AqftChoice) :=
  match _root_.Shor.AqftDriver.canon a with
  | none => []
  | some a => a.roles.filter fun (_, c) => !c.isExact

/-- `R:aqft-parameter`. forshor_aqft's `ParameterOK`: a classic cutoff or a CT retention is positive. -/
def aqftParameter (a : Option _root_.Shor.AqftDriver) : Bool :=
  (aqftRoles a).all fun (_, c) => c.parameterOK

/-- `R:aqft-multiplier`. The driver's roles are the reference multiplication's (or the hybrid's)
transforms; `quotientStream` and `splitCompare` are other constructions. -/
def aqftMultiplier (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign) : Bool :=
  (aqftRoles a).isEmpty || d.multiplier == .reference

/-- `R:aqft-stacked`. A role the driver approximates is built by the driver, so a catalytic or
approximate `QftChoice` on its family (`work`, `data`, `scratch`), or a hybrid cutoff on one of its
slots (`t1`/`t5`: work; `t2`: dataCarry), would build the same transforms twice. Across families
they combine. -/
def aqftNotStacked (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign)
    (ct : Option _root_.Shor.HybridApproxCT) : Bool :=
  (aqftRoles a).all fun (role, _) =>
    if role == "work" then leavesFamily d.work && ct.all (fun c => !c.cutsWork)
    else if role == "dataCarry" then leavesFamily d.data && ct.all (fun c => !c.cutsData)
    else leavesFamily d.scratch

/-- `R:aqft-hybrid-scratch`. The hybrid has no scratch register, so the `scratch` role names no
transform there. -/
def aqftHybridScratch (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) : Bool :=
  c == .scratch || (aqftRoles a).all fun (role, _) => role != "scratch"

/-- `R:exclusive`, the driver form: a standalone primitive is a separate, non-publishing route. -/
def aqftExclusive (a : Option _root_.Shor.AqftDriver) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  (aqftRoles a).isEmpty || p == .rossSelinger

/-- The design names a synthesis method somewhere: the global `synthesis` field, a QFT family's
rotation field, or a step's method (the explicit Ross-Selinger default is not a method). -/
def anySynthesisMethod (d : _root_.Shor.FullRunDesign) : Bool :=
  _root_.Shor.RotationBackend.isMethod d.synthesis
    || d.rotationFamilies.any (fun (_, _, r) => _root_.Shor.RotationBackend.isMethod r)
    || d.steps.any (fun (_, b) => _root_.Shor.RotationBackend.isMethod (b.bind _root_.Shor.PhaseBackend.method?))

/-- `R:aqft-catalytic-step`. A catalytic phase-product step is priced with the semiclassical readout
and the QFT families' designs out of one division of the synthesis pool, on the reference census;
the driver rebuilds the work, dataCarry and scratch transforms and is priced by its own rule. The two
divide the same pool by different rules and are not priced together. -/
def aqftCatalyticStep (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign) : Bool :=
  (aqftRoles a).isEmpty || !d.anyCatalyticStep

/-- `R:aqft-synthesis`. A synthesis method re-synthesises the run's rotation sites at the run's
per-rotation budget; the driver's transforms have their own rotation inventory, priced at the
Ross-Selinger rate inside the driver's own division of the pool. The two are not priced together. -/
def aqftSynthesis (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign) : Bool :=
  (aqftRoles a).isEmpty || !anySynthesisMethod d

open Lean Elab Tactic in
elab "aqft_parameter_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused (Shor.OptIn.aqftParameter): a `classic m`, `directCT t` or `arithmeticCT t` choice needs a positive cutoff or retention (forshor_aqft's ParameterOK)."

open Lean Elab Tactic in
elab "aqft_multiplier_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused together with a multiplier topology (Shor.OptIn.aqftMultiplier): the driver chooses the reference multiplication's Fourier transforms, and quotientStream and splitCompare are other constructions. Remove the multiplier topology from submittedFullRunDesign."

open Lean Elab Tactic in
elab "aqft_stacked_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused together with another construction of a role it approximates (Shor.OptIn.aqftNotStacked): a catalytic or approximate QftChoice on that role's family (work, data, scratch), or a submittedHybridApproxCT cutoff on its slots (t1, t5: work; t2: dataCarry), would build the same transforms twice. Keep one of them; across families they combine."

open Lean Elab Tactic in
elab "aqft_hybrid_scratch_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused together with submittedComparator := .hrsPPHybrid (Shor.OptIn.aqftHybridScratch): the hybrid has no scratch register, so the `scratch` role names no transform. Set `scratch := .exact` (or omit it)."

open Lean Elab Tactic in
elab "aqft_exclusive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.aqftExclusive): remove one of them."

open Lean Elab Tactic in
elab "aqft_catalytic_step_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused together with a catalytic phase-product step (Shor.OptIn.aqftCatalyticStep): the catalytic step and the driver each divide the run's synthesis pool by their own rule, and the two are not priced together. Remove the catalytic step, or the driver."

open Lean Elab Tactic in
elab "aqft_synthesis_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver is refused together with a synthesis method (Shor.OptIn.aqftSynthesis): a method (fallback, mixedFallback or direct, on the global `synthesis` field, a QFT family's rotations or a step) re-synthesises the run's rotation sites, and the driver's transforms have their own rotation inventory and division of the pool; the two are not priced together. Remove the methods, or the driver."

end Shor.OptIn

namespace PolicySubmission

open Shor Operations Shor.Audit

/-! ## The audit

Every per-band side condition and the sortedness proof, reduced by the kernel
and by nothing else. This line is what makes "kernel-checked" a checked claim
rather than a documented intention.

Every repo-owned name below is written with `_root_.`, for the reason given
in `Check.lean`: inside `namespace PolicySubmission` a partly qualified name
resolves one namespace deeper first, where a submitter could place a decoy.
-/

#assert_axioms _root_.PolicySubmission.policy

def resolvedPrimitive : _root_.Shor.PrimitiveSynthesis := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PrimitiveSynthesis ``_root_.Shor.PrimitiveSynthesis.rossSelinger
    `PolicySubmission.submittedPrimitive (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedPrimitive

/-- The submitted full-run design, or `reference` when the policy declares none. -/
def resolvedFullRun : _root_.Shor.FullRunDesign := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.FullRunDesign ``_root_.Shor.FullRunDesign.reference
    `PolicySubmission.submittedFullRunDesign (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedFullRun

/-- The submitted comparator, or `scratch` when the policy declares none. -/
def resolvedComparator : _root_.Shor.ComparatorChoice := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.ComparatorChoice ``_root_.Shor.ComparatorChoice.scratch
    `PolicySubmission.submittedComparator (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedComparator

/-- The hybrid's approximate-CT cutoffs, or `none` (exact CT) when the policy declares none or declares
one that cuts nothing (`HybridApproxCT.canon`). -/
def resolvedHybridApproxCT : Option _root_.Shor.HybridApproxCT := _root_.Shor.HybridApproxCT.canon (by_elab
  _root_.Shor.resolveOptionalSome ``_root_.Shor.HybridApproxCT
    `PolicySubmission.submittedHybridApproxCT (some `ForShor.ShorVerification.Submission.PolicyTemplate))

#assert_axioms _root_.PolicySubmission.resolvedHybridApproxCT

/-- The route of the comparator's `a = −M` transform under a catalytic comparator family, or route A
when the policy declares none. -/
def resolvedScaledCatalyticRoute : _root_.Shor.ScaledCatalyticRoute := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.ScaledCatalyticRoute ``_root_.Shor.ScaledCatalyticRoute.inPlaceMultiply
    `PolicySubmission.submittedScaledCatalyticRoute (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedScaledCatalyticRoute

/-- The hybrid's Step 3, or `borrowedHelper` (the hybrid as built) when the policy declares none. -/
def resolvedHybridStep3 : _root_.Shor.HybridStep3 := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.HybridStep3 ``_root_.Shor.HybridStep3.borrowedHelper
    `PolicySubmission.submittedHybridStep3 (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedHybridStep3
/-- The approximate-QFT driver, or `none` when the policy declares none or declares the all-exact
driver (`AqftDriver.canon`). -/
def resolvedAqftDriver : Option _root_.Shor.AqftDriver := _root_.Shor.AqftDriver.canon (by_elab
  _root_.Shor.resolveOptionalSome ``_root_.Shor.AqftDriver
    `PolicySubmission.submittedAqftDriver (some `ForShor.ShorVerification.Submission.PolicyTemplate))

#assert_axioms _root_.PolicySubmission.resolvedAqftDriver

/-! ### Opt-in combinations, refused at build time

These are properties of the declarations alone, so the kernel decides them here, as PTP's
`check` is decided, and `lake build PolicySubmission` fails for a policy that breaks one, with a
message that says which rule. Only the checks that depend on command-line flags stay in
`PolicyMain.lean`. The rules are plain `Bool`s so that `PolicyTests` can pin each refusal. -/

theorem fullRun_attestable :
    _root_.Shor.OptIn.attestableOn _root_.PolicySubmission.resolvedFullRun
      _root_.Shor.SubmissionDesign.resolved.readout = true := by
  full_run_attestable_check

theorem fullRun_primitive_exclusive :
    _root_.Shor.OptIn.exclusive _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPrimitive = true := by
  full_run_exclusive_check

theorem fullRun_semiclassical :
    _root_.Shor.OptIn.semiclassicalOnly _root_.PolicySubmission.resolvedFullRun
      _root_.Shor.SubmissionDesign.resolved.readout = true := by
  full_run_semiclassical_check

#assert_axioms _root_.PolicySubmission.fullRun_attestable
#assert_axioms _root_.PolicySubmission.fullRun_primitive_exclusive
#assert_axioms _root_.PolicySubmission.fullRun_semiclassical

/-! The synthesis-method rules. Each holds for `reference` and for every qualified profile. -/

theorem fallback_exponent :
    _root_.Shor.OptIn.fallbackExponent _root_.PolicySubmission.resolvedFullRun = true := by
  fallback_exponent_check

theorem fallback_not_catalytic :
    _root_.Shor.OptIn.fallbackNotCatalytic _root_.PolicySubmission.resolvedFullRun = true := by
  fallback_catalytic_check

theorem comparator_step4_method :
    _root_.Shor.OptIn.comparatorStep4Method _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_step4_method_check

#assert_axioms _root_.PolicySubmission.fallback_exponent
#assert_axioms _root_.PolicySubmission.fallback_not_catalytic
#assert_axioms _root_.PolicySubmission.comparator_step4_method

/-! The comparator rules. Each holds for the defaults (`.scratch` by its first disjunct; exact CT,
route A and a design with no selective kick by their own first clause), so the policies that declared
nothing before are decided exactly as before. -/

theorem comparator_scratch_family :
    _root_.Shor.OptIn.comparatorScratchFamily _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_scratch_family_check

theorem comparator_family :
    _root_.Shor.OptIn.comparatorFamilyNeedsHybrid _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_family_check

theorem comparator_family_exact :
    _root_.Shor.OptIn.comparatorFamilyExact _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_family_exact_check

theorem comparator_multiplier :
    _root_.Shor.OptIn.comparatorMultiplier _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_multiplier_check

theorem comparator_negation :
    _root_.Shor.OptIn.comparatorNegation _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.policy.negation = true := by
  comparator_negation_check

theorem comparator_primitive_exclusive :
    _root_.Shor.OptIn.comparatorExclusive _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedPrimitive = true := by
  comparator_exclusive_check

theorem comparator_selective_kick :
    _root_.Shor.OptIn.comparatorSelectiveKick _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_selective_kick_check

theorem approx_ct_hybrid :
    _root_.Shor.OptIn.approxCTNeedsHybrid _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedHybridApproxCT = true := by
  approx_ct_hybrid_check

theorem approx_ct_not_stacked :
    _root_.Shor.OptIn.approxCTNotStacked _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedHybridApproxCT _root_.PolicySubmission.resolvedFullRun = true := by
  approx_ct_stacked_check

theorem scaled_route_catalytic :
    _root_.Shor.OptIn.scaledRouteNeedsCatalytic _root_.PolicySubmission.resolvedScaledCatalyticRoute
      _root_.PolicySubmission.resolvedFullRun = true := by
  scaled_route_check

theorem hybrid_step3_needs_hybrid :
    _root_.Shor.OptIn.step3NeedsHybrid _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedHybridStep3 = true := by
  step3_hybrid_check

theorem selective_kick_steps :
    _root_.Shor.OptIn.selectiveKickSteps _root_.PolicySubmission.resolvedFullRun = true := by
  selective_kick_steps_check

theorem selective_kick_gradient_bits :
    _root_.Shor.OptIn.selectiveKickGradientBits _root_.PolicySubmission.resolvedFullRun = true := by
  selective_kick_gradient_bits_check

theorem comparator_catalytic_step :
    _root_.Shor.OptIn.comparatorCatalyticStep _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_catalytic_step_check

theorem catalytic_step_primitive :
    _root_.Shor.OptIn.catalyticStepPrimitive _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPrimitive = true := by
  catalytic_step_primitive_check

theorem primitive_global_synthesis :
    _root_.Shor.OptIn.primitiveGlobalSynthesis _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPrimitive = true := by
  primitive_global_synthesis_check

#assert_axioms _root_.PolicySubmission.comparator_scratch_family
#assert_axioms _root_.PolicySubmission.comparator_family
#assert_axioms _root_.PolicySubmission.comparator_family_exact
#assert_axioms _root_.PolicySubmission.comparator_multiplier
#assert_axioms _root_.PolicySubmission.comparator_negation
#assert_axioms _root_.PolicySubmission.comparator_primitive_exclusive
#assert_axioms _root_.PolicySubmission.comparator_selective_kick
#assert_axioms _root_.PolicySubmission.approx_ct_hybrid
#assert_axioms _root_.PolicySubmission.approx_ct_not_stacked
#assert_axioms _root_.PolicySubmission.scaled_route_catalytic
#assert_axioms _root_.PolicySubmission.selective_kick_steps
#assert_axioms _root_.PolicySubmission.selective_kick_gradient_bits
#assert_axioms _root_.PolicySubmission.hybrid_step3_needs_hybrid
#assert_axioms _root_.PolicySubmission.comparator_catalytic_step
#assert_axioms _root_.PolicySubmission.catalytic_step_primitive
#assert_axioms _root_.PolicySubmission.primitive_global_synthesis

/-! The driver's rules. Each holds for omission and for the all-exact driver. -/

theorem aqft_parameter :
    _root_.Shor.OptIn.aqftParameter _root_.PolicySubmission.resolvedAqftDriver = true := by
  aqft_parameter_check

theorem aqft_multiplier :
    _root_.Shor.OptIn.aqftMultiplier _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedFullRun = true := by
  aqft_multiplier_check

theorem aqft_not_stacked :
    _root_.Shor.OptIn.aqftNotStacked _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedFullRun _root_.PolicySubmission.resolvedHybridApproxCT = true := by
  aqft_stacked_check

theorem aqft_hybrid_scratch :
    _root_.Shor.OptIn.aqftHybridScratch _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedAqftDriver = true := by
  aqft_hybrid_scratch_check

theorem aqft_primitive_exclusive :
    _root_.Shor.OptIn.aqftExclusive _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedPrimitive = true := by
  aqft_exclusive_check

#assert_axioms _root_.PolicySubmission.aqft_parameter
#assert_axioms _root_.PolicySubmission.aqft_multiplier
#assert_axioms _root_.PolicySubmission.aqft_not_stacked
#assert_axioms _root_.PolicySubmission.aqft_hybrid_scratch
#assert_axioms _root_.PolicySubmission.aqft_primitive_exclusive

theorem aqft_catalytic_step :
    _root_.Shor.OptIn.aqftCatalyticStep _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedFullRun = true := by
  aqft_catalytic_step_check

theorem aqft_synthesis :
    _root_.Shor.OptIn.aqftSynthesis _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedFullRun = true := by
  aqft_synthesis_check

#assert_axioms _root_.PolicySubmission.aqft_catalytic_step
#assert_axioms _root_.PolicySubmission.aqft_synthesis

/-- The policy is admissible, which is exactly its bands being submissions. -/
example : policy.policy.Admissible := policy.policy_admissible

/-! Nothing in this file names the shipped bands or thresholds: this library's
build is the acceptance check, so every line here must hold for any
admissible policy. The worked examples on the shipped template (`choose` at
particular widths, the advisory shrink check firing at threshold `12`) are in
[`PolicyTests.lean`](PolicyTests.lean), built by `lean_lib PolicyTests`. -/

/-! ## The IR, and its agreement with the circuit (at run time)

Upstream extracted the IR here, at build time, with
`extract_policy_ir_doc doc policy` under `maxHeartbeats 4000000`, and pinned
`doc.wellFormed` by `native_decide`. That elaboration-time reflection refused
`k = 5, 6` tables and most multi-band policies (deterministic `whnf` timeout;
`k = 4` alone did not finish in 30 minutes at `4·10⁸`).

Nothing in this library's *proof* content depended on it: `#assert_axioms` is
scoped to `PolicySubmission.policy`, and `correct`/`scored` below are generic.
So `forshor_policy_submission` builds the same `Doc` with the same extractor
(`Shor.Reflect.buildPolicyDoc`), compiled and with the heartbeat limit off (as
`forshor_emit template` already does), and checks well-formedness and the full
evaluation tier before printing (`PolicyMain.lean`). The IR claim stays
evaluation, never proof, and every check is the same. -/

/-! ## The certificate -/

/-- The certificate at this policy submission, as a name the submissions repo
can cite. There is nothing to prove: `Shor.policy_submission_correct` is
generic in the policy, so `policy` existing is the whole argument. -/
theorem correct {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submission_correct (qs := qs) policy) :=
  _root_.Shor.policy_submission_correct (qs := qs) policy

/-- The scored form, with the declared bound named. -/
theorem scored {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policy) :=
  _root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policy

/-- The same bands on the exact width rule (`forshor_policy_submission
--exact-widths`): the policy that run prints. -/
abbrev policyExact : ShorPolicySubmission := { policy with widthRule := .exact }

/-- The certificate on the exact width rule: the same theorem, at the
exact-width copy of the submission. Same hypotheses, same bound. -/
theorem correct_exact {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submission_correct (qs := qs) policyExact) :=
  _root_.Shor.policy_submission_correct (qs := qs) policyExact

/-- The scored form on the exact width rule. -/
theorem scored_exact {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policyExact) :=
  _root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policyExact

end PolicySubmission
