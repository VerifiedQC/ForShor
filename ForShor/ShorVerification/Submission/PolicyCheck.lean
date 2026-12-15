import ForShor.ShorVerification.Submission.PolicyTemplate
import ForShor.ShorVerification.Submission.PolicyDecide
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.OptIn
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.ComparatorChoice
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.Correct
import ForShor.ShorVerification.Submission.BoardCheck
import ForShor.ShorVerification.Submission.Score
import ForShor.Emit.Reflect.Driver
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.Emit.IR.Json
import ForShor.ShorVerification.Framework.OverflowMode
import ForShor.ShorVerification.Submission.ShaveRule
import ForShor.ShorVerification.Submission.ShaveCorrect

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

/-- The PhaseProduct leaf, or the default (Ross–Selinger rotations) when the policy declares none. -/
def resolvedPhaseLeaf : _root_.Shor.PhaseLeaf := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PhaseLeaf ``_root_.Shor.PhaseLeaf.defaultLeaf
    (Lean.Name.append `PolicySubmission _root_.Shor.PhaseLeaf.declaration)
    (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedPhaseLeaf

/-- The overflow mode, or `.grow` (today's lowering) when the policy declares none
(`Framework/OverflowMode.lean`). -/
def resolvedOverflow : _root_.Shor.OverflowMode := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.OverflowMode ``_root_.Shor.OverflowMode.grow
    (Lean.Name.append `PolicySubmission _root_.Shor.OverflowMode.declaration)
    (some `ForShor.ShorVerification.Submission.PolicyTemplate)

#assert_axioms _root_.PolicySubmission.resolvedOverflow

/-! ### Opt-in combinations, refused at build time

These are properties of the declarations alone, so the kernel decides them here, as PTP's
`check` is decided, and `lake build PolicySubmission` fails for a policy that breaks one, with a
message that says which rule. Only the checks that depend on command-line flags stay in
`PolicyMain.lean`. The rules are plain `Bool`s so that `PolicyTests` can pin each refusal. -/

theorem fullRun_attestable :
    _root_.Shor.OptIn.attestableOnWide _root_.PolicySubmission.resolvedFullRun
      _root_.Shor.SubmissionDesign.resolved.readout = true := by
  full_run_attestable_check

theorem fullRun_primitive_exclusive :
    _root_.Shor.OptIn.exclusive _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPrimitive = true := by
  full_run_exclusive_check

theorem fullRun_semiclassical :
    (_root_.Shor.OptIn.semiclassicalOnlyWide _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedFullRun
      _root_.Shor.SubmissionDesign.resolved.readout || _root_.PolicySubmission.resolvedPhaseLeaf.namesSteps) = true := by
  full_run_semiclassical_check

#assert_axioms _root_.PolicySubmission.fullRun_attestable
#assert_axioms _root_.PolicySubmission.fullRun_primitive_exclusive
#assert_axioms _root_.PolicySubmission.fullRun_semiclassical

/-! The synthesis-method rules. Each holds for `reference` and for every qualified profile. -/

theorem fallback_exponent :
    _root_.Shor.OptIn.fallbackExponentOn _root_.PolicySubmission.resolvedFullRun
      _root_.Shor.SubmissionDesign.resolved.readout = true := by
  fallback_exponent_on_check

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
    _root_.Shor.OptIn.comparatorFamilyExactOn _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedScaledCatalyticRoute _root_.PolicySubmission.resolvedFullRun = true := by
  comparator_family_exact_on_check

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
    _root_.Shor.OptIn.scaledRouteOn _root_.PolicySubmission.resolvedComparator _root_.PolicySubmission.resolvedScaledCatalyticRoute
      _root_.PolicySubmission.resolvedFullRun = true := by
  scaled_route_on_check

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
    _root_.Shor.OptIn.aqftSynthesis _root_.PolicySubmission.resolvedComparator
      _root_.PolicySubmission.resolvedAqftDriver _root_.PolicySubmission.resolvedFullRun = true := by
  aqft_synthesis_check

#assert_axioms _root_.PolicySubmission.aqft_catalytic_step
#assert_axioms _root_.PolicySubmission.aqft_synthesis

/-! The PhaseProduct leaf's rules (`Shor.OptIn`, "The PhaseProduct leaf"). Each holds for an omitted leaf and
for the default one (`Shor.OptIn.leafRules_default`), so a policy that declares no leaf is decided exactly as
before. -/

theorem leaf_twice :
    _root_.Shor.OptIn.leafTwice _root_.PolicySubmission.resolvedPrimitive _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_twice_check

theorem leaf_rest : _root_.Shor.OptIn.leafRest _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_rest_check

theorem leaf_max_leaf_bits : _root_.Shor.OptIn.leafMaxLeafBits _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_max_leaf_bits_check

theorem leaf_uniform_cma_step :
    _root_.Shor.OptIn.leafUniformCmaStep _root_.PolicySubmission.resolvedFullRun _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_uniform_cma_step_check

theorem leaf_attestable :
    (leaf_attestable_for% _root_.PolicySubmission.resolvedOverflow)
      _root_.PolicySubmission.resolvedFullRun _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_attestable_check

example : _root_.Shor.ShaveRule.leafAttestableOn _root_.PolicySubmission.resolvedOverflow
    _root_.PolicySubmission.resolvedFullRun _root_.PolicySubmission.resolvedPhaseLeaf = true :=
  _root_.PolicySubmission.leaf_attestable

theorem leaf_aqft :
    _root_.Shor.OptIn.leafAqft _root_.PolicySubmission.resolvedAqftDriver _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_aqft_check

theorem leaf_aqft_synthesis :
    _root_.Shor.OptIn.leafAqftSynthesis _root_.PolicySubmission.resolvedComparator _root_.PolicySubmission.resolvedAqftDriver
      _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_aqft_synthesis_check
#assert_axioms _root_.PolicySubmission.leaf_twice
#assert_axioms _root_.PolicySubmission.leaf_rest
#assert_axioms _root_.PolicySubmission.leaf_max_leaf_bits
#assert_axioms _root_.PolicySubmission.leaf_uniform_cma_step
#assert_axioms _root_.PolicySubmission.leaf_attestable
#assert_axioms _root_.PolicySubmission.leaf_aqft
#assert_axioms _root_.PolicySubmission.leaf_aqft_synthesis

theorem signed_product_aqft :
    _root_.Shor.OptIn.signedProductAqft _root_.PolicySubmission.resolvedAqftDriver _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  signed_product_aqft_check

theorem signed_product_design :
    _root_.Shor.OptIn.signedProductDesign _root_.PolicySubmission.resolvedFullRun _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  signed_product_design_check
#assert_axioms _root_.PolicySubmission.signed_product_aqft
#assert_axioms _root_.PolicySubmission.signed_product_design

theorem leaf_declared_semiclassical :
    _root_.Shor.OptIn.leafDeclaredSemiclassical _root_.PolicySubmission.resolvedComparator _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPhaseLeaf _root_.Shor.SubmissionDesign.resolved.readout = true := by
  leaf_declared_semiclassical_check

theorem leaf_hybrid_step4_field :
    _root_.Shor.OptIn.leafHybridStep4Field _root_.PolicySubmission.resolvedComparator _root_.PolicySubmission.resolvedFullRun
      _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  leaf_hybrid_step4_field_check

theorem primitive_default_step :
    _root_.Shor.OptIn.primitiveDefaultStep _root_.PolicySubmission.resolvedFullRun
      (_root_.Shor.PhaseLeaf.effectivePrimitive _root_.PolicySubmission.resolvedPrimitive _root_.PolicySubmission.resolvedPhaseLeaf) = true := by
  primitive_default_step_check

#assert_axioms _root_.PolicySubmission.leaf_declared_semiclassical
#assert_axioms _root_.PolicySubmission.leaf_hybrid_step4_field
#assert_axioms _root_.PolicySubmission.primitive_default_step

/-! The overflow mode's rules (`ShaveRule.lean`). Each holds at the default `.grow`
(`Shor.ShaveRule.*_of_legacy`), so a policy that declares no mode is decided as before. -/

theorem shave_selective_kick :
    _root_.Shor.ShaveRule.shaveSelectiveKick _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedFullRun = true := by
  shave_selective_kick_check

theorem shave_primitive :
    _root_.Shor.ShaveRule.shavePrimitive _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedPrimitive = true := by
  shave_primitive_check

theorem shave_leaf :
    _root_.Shor.ShaveRule.shaveLeaf _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  shave_leaf_check

/-- The owner's switch for a `cma` leaf's `rest` (`Shor.ShaveRule.cmaRestAccepted`, accepted 2026-12-11). -/
theorem shave_cma_rest :
    _root_.Shor.ShaveRule.shaveCmaRest _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedPhaseLeaf = true := by
  shave_cma_rest_check

#assert_axioms _root_.PolicySubmission.shave_cma_rest
#assert_axioms _root_.PolicySubmission.shave_selective_kick
#assert_axioms _root_.PolicySubmission.shave_primitive
#assert_axioms _root_.PolicySubmission.shave_leaf

theorem shave_full_run :
    _root_.Shor.ShaveRule.shaveFullRun _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedFullRun = true := by
  shave_full_run_check

theorem shave_qft_band :
    _root_.Shor.ShaveRule.shaveQftBand _root_.PolicySubmission.resolvedOverflow (_root_.PolicySubmission.resolvedComparator == .hrsPPHybrid)
      (_root_.Shor.SubmissionDesign.resolved.readout == .semiclassical)
      _root_.PolicySubmission.resolvedFullRun = true := by
  shave_qft_band_check

theorem shave_hybrid_option :
    _root_.Shor.ShaveRule.shaveHybridOption _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedHybridApproxCT _root_.PolicySubmission.resolvedScaledCatalyticRoute
      _root_.PolicySubmission.resolvedHybridStep3 = true := by
  shave_hybrid_option_check

theorem shave_aqft :
    _root_.Shor.ShaveRule.shaveAqftJ5 _root_.PolicySubmission.resolvedOverflow
      _root_.PolicySubmission.resolvedComparator _root_.PolicySubmission.resolvedAqftDriver = true := by
  shave_aqft_j5_check

#assert_axioms _root_.PolicySubmission.shave_full_run
#assert_axioms _root_.PolicySubmission.shave_hybrid_option
#assert_axioms _root_.PolicySubmission.shave_aqft

/-- The policy is admissible, which is exactly its bands being submissions. -/
example : policy.policy.Admissible := policy.policy_admissible

/-! ## The board's check, for any interpolation points

STO's mirror checks a policy whose points are all dyadic (`0`, `∞`, signed powers of two and their
reciprocals) for the boards. For a policy with any other point the board's check is
`Shor.Board.generalCheck` at the board width (`BoardCheck.lean`): STO's per-table contract without its
point clause, the exact-width threshold rule and the agreement of the compiler's exact widths with the
board's. `board_check` decides `Shor.Board.obligation`, which is `true` outright for a dyadic policy and
is that check otherwise, so this build is where a non-dyadic policy's tables and ladder are
kernel-checked; `Shor.Board.generalCheck_of_obligation` and `Shor.Board.generalCheck_iff` say what it
gives. The document records it (`board_check` in `forshor_policy_submission`'s output) for a non-dyadic
policy only. -/
theorem board_check : Shor.Board.obligation policy.policy = true := by decide +kernel

#assert_axioms _root_.PolicySubmission.board_check

/-- The board's AF clause (`Shor.Board.shaveObligation`, `ShaveRule.lean`): a policy declaring
`submittedOverflow := .shave` has every point row shaveable and shaves at the board width. Decided
by the kernel; vacuous at the default `.grow`. -/
theorem shave_board :
    (_root_.PolicySubmission.resolvedOverflow == .grow ||
      Shor.Board.shaveObligation policy.policy) = true := by
  shave_board_check

#assert_axioms _root_.PolicySubmission.shave_board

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

/-! ### The ancilla-free certificates (`submittedOverflow := .shave`)

The same certificate with every phase product lowered through `ofPolicyShaved policy.policy`
(`ShaveCorrect.lean`); generic, so they hold at every policy. They cover the upstream reference program lowered
ancilla-free (macro sites); no `.shave` document prints that circuit, so none names them: the `.shave` document names
the certificate of the circuit it prints (`AFSym.certificateFor`: J5 or the AF hybrid). -/

theorem correct_shave {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_submission_correct (qs := qs) policy) :=
  _root_.Shor.shave_submission_correct (qs := qs) policy

theorem correct_shave_balanced {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_submission_correct_balanced (qs := qs) policy) :=
  _root_.Shor.shave_submission_correct_balanced (qs := qs) policy

theorem correct_shave_semiclassical {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_submission_correct_semiclassical (qs := qs) policy) :=
  _root_.Shor.shave_submission_correct_semiclassical (qs := qs) policy

theorem correct_shave_semiclassical_balanced {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_submission_correct_semiclassical_balanced (qs := qs) policy) :=
  _root_.Shor.shave_submission_correct_semiclassical_balanced (qs := qs) policy

/-- **The certificate switch** of the `.grow` document (`correct`, unchanged). Its `.shave` arm (`correct_shave`) is
not printed: the `.shave` executable path prints `AFSym.fullBoardDocumentJson`, whose `certificate` is
`AFSym.certificateFor`. -/
def certificateName : String :=
  if _root_.PolicySubmission.resolvedOverflow == .shave then "PolicySubmission.correct_shave"
  else "PolicySubmission.correct"

/-- At the default mode the switch names the existing certificate. -/
theorem certificateName_of_grow (h : _root_.PolicySubmission.resolvedOverflow = .grow) :
    certificateName = "PolicySubmission.correct" := by
  unfold certificateName; rw [h]; rfl

/-- The scored form on the exact width rule. -/
theorem scored_exact {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policyExact) :=
  _root_.Shor.policy_submissionSuccessBound_le_success (qs := qs) policyExact

end PolicySubmission
