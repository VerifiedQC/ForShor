import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.TreeDocument
import ForShor.ShorVerification.Implementation.PhaseProduct.Tree
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled
import ForShor.ShorVerification.Submission.TreeCorrect
import ForShor.ShorVerification.Submission.TreeCorrectSemiclassical
import ForShor.ShorVerification.Submission.TreeCorrectBalanced
import ForShor.ShorVerification.Submission.OptIn
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.BoardCheck
import ForShor.ShorVerification.Framework.OverflowMode
import ForShor.ShorVerification.Submission.ShaveRule
import ForShor.ShorVerification.Submission.ShaveCorrect

/-!
# The acceptance check for a tree submission

Building this file is the check. Nothing in it is edited by a submitter;
everything it touches comes from [`TreePolicyTemplate.lean`](TreePolicyTemplate.lean).

## Kernel-checked, and audited

`TreePolicySubmission.policy` carries, per band, proofs of C1–C4 for that
band's table; one proof that the thresholds strictly decrease; and one proof
that the tree is well-formed over those bands. `#assert_axioms` fails the
build unless the finished term depends only on `propext`,
`Classical.choice`, `Quot.sound`.

That is all a submission owes. `Shor.Tree.submission_correct` is generic in
the submission: for every angle, every pair of operand registers and every
state whose reserves are large enough and clean, the circuit the tree lowers
to is the signed phase product. It is proved once in
`Implementation/PhaseProduct/Tree.lean`, with no bound on the operand width
and no hypothesis on the tree. `correct` below is that theorem at this
submission, as a name the submissions repository can cite.

`Shor.Tree.csubmission_correct` (`Implementation/PhaseProduct/TreeControlled.lean`)
is the same statement for the controlled signed phase product, with the
control qubit outside both operands; `ccorrect` is it at this submission.

## The order-finding certificate

`Shor.tree_submission_correct` (`TreeCorrect.lean`) is the tree counterpart
of `Shor.policy_submission_correct`: the reference order-finding program,
with every phase product (the ones inside the QFT included) lowered through
the submission's tree, meets the declared single-run success bound
`referenceSuccessProbabilityAt submissionPrecision N` from the all-zero state,
for every order-finding instance and every complete continued-fraction
search. It is generic in the submission: the correctness chain is proved once
for an arbitrary `Shor.PhaseProductLowerer` whose policy is admissible
(`Implementation/Lowerer/`), and the tree is the instance
`PhaseProductLowerer.ofTree`. `orderFinding_correct` below is that theorem at
this submission. At the policy instance the generic reference program is
upstream's (`Shor.referenceProgramAt_ofPolicy`), so the generic theorem there
is `Shor.policy_submission_correct`.

The reference layout sizes each phase-product site with the larger of the
tree's own reserve need and the balanced-split need of the palette; the bound
and the precision are the ones every policy submission is scored at.

## What this does not establish

- **Gate count.** The `O(n^(2 + ε))` gate-count theorems
  (`Shor.Policy.shorGateCountBound`, `…AtShorPrecision`) are about
  `Policy.lowerGate`, the width-keyed dispatcher. There is no gate-count
  theorem for a circuit lowered through a tree.
- **Qubit count of order finding.** The order-finding qubit-count theorems
  are policy-only. The tree's reference layout is defined and proved large
  enough, but no bound on its size is proved. The live peak of one lowered
  phase product *is* proved for every tree
  (`Shor.Tree.signedPhaseProductQubitsF`, `QubitCount/Proofs/TreeQubitsFast.lean`);
  a checker instantiates it at the submission and the board width in a
  generated module, since the number depends on the width.
- **The price.** The price printed by `TreePolicyMain.lean` is evaluation,
  never proof; no theorem relates it to the circuit `orderFinding_correct` is
  about.
- **Scoring.** `Shor.policy_submissionSuccessBound_le_success` (the coherent
  scored form in `Score.lean`) has no tree counterpart here; the semiclassical
  one does (`Shor.tree_submissionSuccessBound_le_success_semiclassical`, and
  `orderFinding_correct_semiclassical` below).

So a tree submission is a certified order-finding circuit with a proved
success bound, at an uncertified cost.

## The design selectors

A tree submission takes every selector a policy submission takes, resolved from
`TreePolicyTemplate.lean` and decided by the same rules (`Submission/OptIn.lean`)
as `PolicyCheck.lean` decides a policy's, with the same messages. The printed
document carries the selections (`TreePolicyMain.lean`) in the same keys as a
policy's export.
-/

namespace TreePolicySubmission

open Shor Shor.Audit

#assert_axioms _root_.TreePolicySubmission.policy

/-! ## The design selectors

A tree PhaseProduct is one implementation of the PhaseProduct interface, so a tree submission takes every
design selector a policy submission takes (`submittedDesign`, `submittedFullRunDesign`, `submittedPrimitive`,
`submittedComparator`, `submittedHybridApproxCT`, `submittedScaledCatalyticRoute`, `submittedHybridStep3`,
`submittedAqftDriver`, `submittedPhaseLeaf`),
resolved from `TreePolicyTemplate.lean` by the same resolvers and held to the same rules (`Submission/OptIn.lean`),
with the same messages. Nothing here is specific to trees. -/

/-- The submitted readout design, or the legacy (coherent) one when the tree declares none: read from the
tree template by the same resolver a policy submission's is (`Shor.SubmissionDesign.resolveDeclaration`). -/
def resolvedDesign : _root_.Shor.SubmissionDesign := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.SubmissionDesign ``_root_.Shor.SubmissionDesign.legacy
    `TreePolicySubmission.submittedDesign (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedDesign

def resolvedPrimitive : _root_.Shor.PrimitiveSynthesis := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PrimitiveSynthesis ``_root_.Shor.PrimitiveSynthesis.rossSelinger
    `TreePolicySubmission.submittedPrimitive (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedPrimitive

/-- The submitted full-run design, or `reference` when the policy declares none. -/
def resolvedFullRun : _root_.Shor.FullRunDesign := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.FullRunDesign ``_root_.Shor.FullRunDesign.reference
    `TreePolicySubmission.submittedFullRunDesign (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedFullRun

/-- The submitted comparator, or `scratch` when the policy declares none. -/
def resolvedComparator : _root_.Shor.ComparatorChoice := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.ComparatorChoice ``_root_.Shor.ComparatorChoice.scratch
    `TreePolicySubmission.submittedComparator (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedComparator

/-- The hybrid's approximate-CT cutoffs, or `none` (exact CT) when the policy declares none or declares
one that cuts nothing (`HybridApproxCT.canon`). -/
def resolvedHybridApproxCT : Option _root_.Shor.HybridApproxCT := _root_.Shor.HybridApproxCT.canon (by_elab
  _root_.Shor.resolveOptionalSome ``_root_.Shor.HybridApproxCT
    `TreePolicySubmission.submittedHybridApproxCT (some `ForShor.ShorVerification.Submission.TreePolicyTemplate))

#assert_axioms _root_.TreePolicySubmission.resolvedHybridApproxCT

/-- The route of the comparator's `a = −M` transform under a catalytic comparator family, or route A
when the policy declares none. -/
def resolvedScaledCatalyticRoute : _root_.Shor.ScaledCatalyticRoute := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.ScaledCatalyticRoute ``_root_.Shor.ScaledCatalyticRoute.inPlaceMultiply
    `TreePolicySubmission.submittedScaledCatalyticRoute (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedScaledCatalyticRoute

/-- The hybrid's Step 3, or `borrowedHelper` (the hybrid as built) when the policy declares none. -/
def resolvedHybridStep3 : _root_.Shor.HybridStep3 := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.HybridStep3 ``_root_.Shor.HybridStep3.borrowedHelper
    `TreePolicySubmission.submittedHybridStep3 (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedHybridStep3
/-- The approximate-QFT driver, or `none` when the policy declares none or declares the all-exact
driver (`AqftDriver.canon`). -/
def resolvedAqftDriver : Option _root_.Shor.AqftDriver := _root_.Shor.AqftDriver.canon (by_elab
  _root_.Shor.resolveOptionalSome ``_root_.Shor.AqftDriver
    `TreePolicySubmission.submittedAqftDriver (some `ForShor.ShorVerification.Submission.TreePolicyTemplate))

#assert_axioms _root_.TreePolicySubmission.resolvedAqftDriver

/-- The PhaseProduct leaf, or the default (Ross–Selinger rotations) when the tree declares none. -/
def resolvedPhaseLeaf : _root_.Shor.PhaseLeaf := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.PhaseLeaf ``_root_.Shor.PhaseLeaf.defaultLeaf
    (Lean.Name.append `TreePolicySubmission _root_.Shor.PhaseLeaf.declaration)
    (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedPhaseLeaf

/-- The overflow mode, or `.grow` when the tree declares none (`Framework/OverflowMode.lean`). -/
def resolvedOverflow : _root_.Shor.OverflowMode := by_elab
  _root_.Shor.resolveOptional ``_root_.Shor.OverflowMode ``_root_.Shor.OverflowMode.grow
    (Lean.Name.append `TreePolicySubmission _root_.Shor.OverflowMode.declaration)
    (some `ForShor.ShorVerification.Submission.TreePolicyTemplate)

#assert_axioms _root_.TreePolicySubmission.resolvedOverflow

/-! ### Opt-in combinations, refused at build time

These are properties of the declarations alone, so the kernel decides them here, as PTP's
`check` is decided, and `lake build TreePolicySubmission` fails for a policy that breaks one, with a
message that says which rule. Only the checks that depend on command-line flags stay in
`PolicyMain.lean`. The rules are plain `Bool`s so that `PolicyTests` can pin each refusal. -/

theorem fullRun_attestable :
    _root_.Shor.OptIn.attestableOnWide _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedDesign.readout = true := by
  full_run_attestable_check

theorem fullRun_primitive_exclusive :
    _root_.Shor.OptIn.exclusive _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  full_run_exclusive_check

theorem fullRun_semiclassical :
    (_root_.Shor.OptIn.semiclassicalOnlyWide _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedDesign.readout || _root_.TreePolicySubmission.resolvedPhaseLeaf.namesSteps) = true := by
  full_run_semiclassical_check

#assert_axioms _root_.TreePolicySubmission.fullRun_attestable
#assert_axioms _root_.TreePolicySubmission.fullRun_primitive_exclusive
#assert_axioms _root_.TreePolicySubmission.fullRun_semiclassical

/-! The synthesis-method rules. Each holds for `reference` and for every qualified profile. -/

theorem fallback_exponent :
    _root_.Shor.OptIn.fallbackExponentOn _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedDesign.readout = true := by
  fallback_exponent_on_check

theorem fallback_not_catalytic :
    _root_.Shor.OptIn.fallbackNotCatalytic _root_.TreePolicySubmission.resolvedFullRun = true := by
  fallback_catalytic_check

theorem comparator_step4_method :
    _root_.Shor.OptIn.comparatorStep4Method _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_step4_method_check

#assert_axioms _root_.TreePolicySubmission.fallback_exponent
#assert_axioms _root_.TreePolicySubmission.fallback_not_catalytic
#assert_axioms _root_.TreePolicySubmission.comparator_step4_method

/-! The comparator rules. Each holds for the defaults (`.scratch` by its first disjunct; exact CT,
route A and a design with no selective kick by their own first clause), so the policies that declared
nothing before are decided exactly as before. -/

theorem comparator_scratch_family :
    _root_.Shor.OptIn.comparatorScratchFamily _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_scratch_family_check

theorem comparator_family :
    _root_.Shor.OptIn.comparatorFamilyNeedsHybrid _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_family_check

theorem comparator_family_exact :
    _root_.Shor.OptIn.comparatorFamilyExactOn _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedScaledCatalyticRoute _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_family_exact_on_check

theorem comparator_multiplier :
    _root_.Shor.OptIn.comparatorMultiplier _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_multiplier_check

theorem comparator_negation :
    _root_.Shor.OptIn.comparatorNegation _root_.TreePolicySubmission.resolvedComparator
      (_root_.Shor.ShorTreeSubmission.policy _root_.TreePolicySubmission.policy).negation = true := by
  comparator_negation_check

theorem comparator_primitive_exclusive :
    _root_.Shor.OptIn.comparatorExclusive _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  comparator_exclusive_check

theorem comparator_selective_kick :
    _root_.Shor.OptIn.comparatorSelectiveKick _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_selective_kick_check

theorem approx_ct_hybrid :
    _root_.Shor.OptIn.approxCTNeedsHybrid _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedHybridApproxCT = true := by
  approx_ct_hybrid_check

theorem approx_ct_not_stacked :
    _root_.Shor.OptIn.approxCTNotStacked _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedHybridApproxCT _root_.TreePolicySubmission.resolvedFullRun = true := by
  approx_ct_stacked_check

theorem scaled_route_catalytic :
    _root_.Shor.OptIn.scaledRouteOn _root_.TreePolicySubmission.resolvedComparator _root_.TreePolicySubmission.resolvedScaledCatalyticRoute
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  scaled_route_on_check

theorem hybrid_step3_needs_hybrid :
    _root_.Shor.OptIn.step3NeedsHybrid _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedHybridStep3 = true := by
  step3_hybrid_check

theorem selective_kick_steps :
    _root_.Shor.OptIn.selectiveKickSteps _root_.TreePolicySubmission.resolvedFullRun = true := by
  selective_kick_steps_check

theorem selective_kick_gradient_bits :
    _root_.Shor.OptIn.selectiveKickGradientBits _root_.TreePolicySubmission.resolvedFullRun = true := by
  selective_kick_gradient_bits_check

theorem comparator_catalytic_step :
    _root_.Shor.OptIn.comparatorCatalyticStep _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  comparator_catalytic_step_check

theorem catalytic_step_primitive :
    _root_.Shor.OptIn.catalyticStepPrimitive _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  catalytic_step_primitive_check

theorem primitive_global_synthesis :
    _root_.Shor.OptIn.primitiveGlobalSynthesis _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  primitive_global_synthesis_check

#assert_axioms _root_.TreePolicySubmission.comparator_scratch_family
#assert_axioms _root_.TreePolicySubmission.comparator_family
#assert_axioms _root_.TreePolicySubmission.comparator_family_exact
#assert_axioms _root_.TreePolicySubmission.comparator_multiplier
#assert_axioms _root_.TreePolicySubmission.comparator_negation
#assert_axioms _root_.TreePolicySubmission.comparator_primitive_exclusive
#assert_axioms _root_.TreePolicySubmission.comparator_selective_kick
#assert_axioms _root_.TreePolicySubmission.approx_ct_hybrid
#assert_axioms _root_.TreePolicySubmission.approx_ct_not_stacked
#assert_axioms _root_.TreePolicySubmission.scaled_route_catalytic
#assert_axioms _root_.TreePolicySubmission.selective_kick_steps
#assert_axioms _root_.TreePolicySubmission.selective_kick_gradient_bits
#assert_axioms _root_.TreePolicySubmission.hybrid_step3_needs_hybrid
#assert_axioms _root_.TreePolicySubmission.comparator_catalytic_step
#assert_axioms _root_.TreePolicySubmission.catalytic_step_primitive
#assert_axioms _root_.TreePolicySubmission.primitive_global_synthesis

/-! The driver's rules. Each holds for omission and for the all-exact driver. -/

theorem aqft_parameter :
    _root_.Shor.OptIn.aqftParameter _root_.TreePolicySubmission.resolvedAqftDriver = true := by
  aqft_parameter_check

theorem aqft_multiplier :
    _root_.Shor.OptIn.aqftMultiplier _root_.TreePolicySubmission.resolvedAqftDriver
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  aqft_multiplier_check

theorem aqft_not_stacked :
    _root_.Shor.OptIn.aqftNotStacked _root_.TreePolicySubmission.resolvedAqftDriver
      _root_.TreePolicySubmission.resolvedFullRun _root_.TreePolicySubmission.resolvedHybridApproxCT = true := by
  aqft_stacked_check

theorem aqft_hybrid_scratch :
    _root_.Shor.OptIn.aqftHybridScratch _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedAqftDriver = true := by
  aqft_hybrid_scratch_check

theorem aqft_primitive_exclusive :
    _root_.Shor.OptIn.aqftExclusive _root_.TreePolicySubmission.resolvedAqftDriver
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  aqft_exclusive_check

#assert_axioms _root_.TreePolicySubmission.aqft_parameter
#assert_axioms _root_.TreePolicySubmission.aqft_multiplier
#assert_axioms _root_.TreePolicySubmission.aqft_not_stacked
#assert_axioms _root_.TreePolicySubmission.aqft_hybrid_scratch
#assert_axioms _root_.TreePolicySubmission.aqft_primitive_exclusive

theorem aqft_catalytic_step :
    _root_.Shor.OptIn.aqftCatalyticStep _root_.TreePolicySubmission.resolvedAqftDriver
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  aqft_catalytic_step_check

theorem aqft_synthesis :
    _root_.Shor.OptIn.aqftSynthesis _root_.TreePolicySubmission.resolvedComparator
      _root_.TreePolicySubmission.resolvedAqftDriver _root_.TreePolicySubmission.resolvedFullRun = true := by
  aqft_synthesis_check

#assert_axioms _root_.TreePolicySubmission.aqft_catalytic_step
#assert_axioms _root_.TreePolicySubmission.aqft_synthesis

/-! The PhaseProduct leaf's rules (`Shor.OptIn`, "The PhaseProduct leaf"). Each holds for an omitted leaf and
for the default one (`Shor.OptIn.leafRules_default`), so a policy that declares no leaf is decided exactly as
before. -/

theorem leaf_twice :
    _root_.Shor.OptIn.leafTwice _root_.TreePolicySubmission.resolvedPrimitive _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_twice_check

theorem leaf_rest : _root_.Shor.OptIn.leafRest _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_rest_check

theorem leaf_max_leaf_bits : _root_.Shor.OptIn.leafMaxLeafBits _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_max_leaf_bits_check

theorem leaf_uniform_cma_step :
    _root_.Shor.OptIn.leafUniformCmaStep _root_.TreePolicySubmission.resolvedFullRun _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_uniform_cma_step_check

theorem leaf_attestable :
    (leaf_attestable_for% _root_.TreePolicySubmission.resolvedOverflow)
      _root_.TreePolicySubmission.resolvedFullRun _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_attestable_check

example : _root_.Shor.ShaveRule.leafAttestableOn _root_.TreePolicySubmission.resolvedOverflow
    _root_.TreePolicySubmission.resolvedFullRun _root_.TreePolicySubmission.resolvedPhaseLeaf = true :=
  _root_.TreePolicySubmission.leaf_attestable

theorem leaf_aqft :
    _root_.Shor.OptIn.leafAqft _root_.TreePolicySubmission.resolvedAqftDriver _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_aqft_check

theorem leaf_aqft_synthesis :
    _root_.Shor.OptIn.leafAqftSynthesis _root_.TreePolicySubmission.resolvedComparator _root_.TreePolicySubmission.resolvedAqftDriver
      _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_aqft_synthesis_check
#assert_axioms _root_.TreePolicySubmission.leaf_twice
#assert_axioms _root_.TreePolicySubmission.leaf_rest
#assert_axioms _root_.TreePolicySubmission.leaf_max_leaf_bits
#assert_axioms _root_.TreePolicySubmission.leaf_uniform_cma_step
#assert_axioms _root_.TreePolicySubmission.leaf_attestable
#assert_axioms _root_.TreePolicySubmission.leaf_aqft
#assert_axioms _root_.TreePolicySubmission.leaf_aqft_synthesis

theorem signed_product_aqft :
    _root_.Shor.OptIn.signedProductAqft _root_.TreePolicySubmission.resolvedAqftDriver _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  signed_product_aqft_check

theorem signed_product_design :
    _root_.Shor.OptIn.signedProductDesign _root_.TreePolicySubmission.resolvedFullRun _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  signed_product_design_check
#assert_axioms _root_.TreePolicySubmission.signed_product_aqft
#assert_axioms _root_.TreePolicySubmission.signed_product_design

theorem leaf_declared_semiclassical :
    _root_.Shor.OptIn.leafDeclaredSemiclassical _root_.TreePolicySubmission.resolvedComparator _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedPhaseLeaf _root_.TreePolicySubmission.resolvedDesign.readout = true := by
  leaf_declared_semiclassical_check

theorem leaf_hybrid_step4_field :
    _root_.Shor.OptIn.leafHybridStep4Field _root_.TreePolicySubmission.resolvedComparator _root_.TreePolicySubmission.resolvedFullRun
      _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  leaf_hybrid_step4_field_check

theorem primitive_default_step :
    _root_.Shor.OptIn.primitiveDefaultStep _root_.TreePolicySubmission.resolvedFullRun
      (_root_.Shor.PhaseLeaf.effectivePrimitive _root_.TreePolicySubmission.resolvedPrimitive _root_.TreePolicySubmission.resolvedPhaseLeaf) = true := by
  primitive_default_step_check

#assert_axioms _root_.TreePolicySubmission.leaf_declared_semiclassical
#assert_axioms _root_.TreePolicySubmission.leaf_hybrid_step4_field
#assert_axioms _root_.TreePolicySubmission.primitive_default_step

/-! The overflow mode's rules (`ShaveRule.lean`), as for a policy submission. -/

theorem shave_selective_kick :
    _root_.Shor.ShaveRule.shaveSelectiveKick _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  shave_selective_kick_check

theorem shave_primitive :
    _root_.Shor.ShaveRule.shavePrimitive _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedPrimitive = true := by
  shave_primitive_check

theorem shave_leaf :
    _root_.Shor.ShaveRule.shaveLeaf _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  shave_leaf_check

/-- The owner's switch for a `cma` leaf's `rest` (`Shor.ShaveRule.cmaRestAccepted`, accepted 2026-12-11). -/
theorem shave_cma_rest :
    _root_.Shor.ShaveRule.shaveCmaRest _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedPhaseLeaf = true := by
  shave_cma_rest_check

#assert_axioms _root_.TreePolicySubmission.shave_cma_rest
#assert_axioms _root_.TreePolicySubmission.shave_selective_kick
#assert_axioms _root_.TreePolicySubmission.shave_primitive
#assert_axioms _root_.TreePolicySubmission.shave_leaf

theorem shave_full_run :
    _root_.Shor.ShaveRule.shaveFullRun _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  shave_full_run_check

theorem shave_qft_band :
    _root_.Shor.ShaveRule.shaveQftBand _root_.TreePolicySubmission.resolvedOverflow (_root_.TreePolicySubmission.resolvedComparator == .hrsPPHybrid)
      (_root_.TreePolicySubmission.resolvedDesign.readout == .semiclassical)
      _root_.TreePolicySubmission.resolvedFullRun = true := by
  shave_qft_band_check

theorem shave_hybrid_option :
    _root_.Shor.ShaveRule.shaveHybridOption _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedHybridApproxCT _root_.TreePolicySubmission.resolvedScaledCatalyticRoute
      _root_.TreePolicySubmission.resolvedHybridStep3 = true := by
  shave_hybrid_option_check

theorem shave_aqft :
    _root_.Shor.ShaveRule.shaveAqftJ5 _root_.TreePolicySubmission.resolvedOverflow
      _root_.TreePolicySubmission.resolvedComparator _root_.TreePolicySubmission.resolvedAqftDriver = true := by
  shave_aqft_j5_check

#assert_axioms _root_.TreePolicySubmission.shave_full_run
#assert_axioms _root_.TreePolicySubmission.shave_hybrid_option
#assert_axioms _root_.TreePolicySubmission.shave_aqft

/-! ## The palette's tables

A tree has no width-keyed chain, so the board's check of its bands is the per-table part
(`Shor.Board.tableObligation`, `BoardCheck.lean`): STO's per-table contract without its point clause on
every band, dyadic or not (`Shor.Board.tableObligation_iff`, `Shor.Board.tableCheckGeneral_iff_framework`),
decided here. A tree is never held to the band ladder's threshold rule, which has no role for it. The tree's own widths, per call, are
kernel-checked in a generated module (`Shor.Tree.widthCode`). -/
theorem board_tables :
    Shor.Board.tableObligation (_root_.Shor.ShorTreeSubmission.policy _root_.TreePolicySubmission.policy) = true := by
  decide +kernel

#assert_axioms _root_.TreePolicySubmission.board_tables

/-- The board's AF clause for a tree's palette: every band's table has a `±1` entry in every point
row (`Shor.Board.shaveTableCheck`). Vacuous at the default `.grow`. -/
theorem shave_board_tables :
    (_root_.TreePolicySubmission.resolvedOverflow == .grow ||
      (_root_.Shor.ShorTreeSubmission.policy _root_.TreePolicySubmission.policy).bands.all
        (fun b => Shor.Board.shaveTableCheck b.table)) = true := by
  shave_board_check

#assert_axioms _root_.TreePolicySubmission.shave_board_tables

/-- The palette is admissible: exactly its bands being submissions. -/
example : policy.policy.Admissible := policy.policy_admissible

/-- The tree names existing bands and has one child per checkpoint. -/
example : policy.tree.wellFormed policy.policy = true := policy.wellFormed

/-- The certificate at this tree submission. -/
theorem correct {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.WorkspaceStateOK qs policy.policy policy.tree x z ψ) :
    LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerSignedPhaseProd policy.policy policy.tree phi x z) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  _root_.Shor.Tree.submission_correct qs policy phi x z ψ hws

/-- The reserves are left clean, so the circuit composes. -/
theorem preserves_clean {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.WorkspaceStateOK qs policy.policy policy.tree x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerSignedPhaseProd policy.policy policy.tree phi x z) ψ) :=
  _root_.Shor.Tree.lowerSignedPhaseProduct_preserves_clean qs policy.policy policy.policy_admissible
    policy.tree phi x z ψ hws

/-- The controlled certificate at this tree submission. -/
theorem ccorrect {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.CWorkspaceStateOK qs policy.policy policy.tree ctrl x z ψ) :
    LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerCSignedPhaseProd policy.policy policy.tree ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  _root_.Shor.Tree.csubmission_correct qs policy ctrl phi x z ψ hws

/-- The controlled circuit also leaves the reserves clean. -/
theorem cpreserves_clean {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.CWorkspaceStateOK qs policy.policy policy.tree ctrl x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerCSignedPhaseProd policy.policy policy.tree ctrl phi x z) ψ) :=
  _root_.Shor.Tree.lowerCSignedPhaseProduct_preserves_clean qs policy.policy policy.policy_admissible
    policy.tree ctrl phi x z ψ hws

/-- The order-finding certificate at this tree submission: the reference
program with every phase product lowered through the tree meets the declared
success bound. There is nothing to prove: `Shor.tree_submission_correct` is
generic in the submission. -/
theorem orderFinding_correct {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.tree_submission_correct (qs := qs) policy) :=
  _root_.Shor.tree_submission_correct (qs := qs) policy

/-- The semiclassical order-finding certificate at this tree submission: the semiclassical
reference program with every phase product lowered through the tree meets the same declared
success bound (`Shor.tree_submission_correct_semiclassical`, generic in the submission). -/
theorem orderFinding_correct_semiclassical {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.tree_submission_correct_semiclassical (qs := qs) policy) :=
  _root_.Shor.tree_submission_correct_semiclassical (qs := qs) policy

/-- The order-finding certificate of the circuit the full board prices: the reference program with
every phase product balanced through the tree by the default rule meets the declared success bound
(`Shor.tree_submission_correct_balanced`, generic in the submission), as a band policy's balanced
circuit does. -/
theorem orderFinding_correct_balanced {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.tree_submission_correct_balanced (qs := qs) policy) :=
  _root_.Shor.tree_submission_correct_balanced (qs := qs) policy

/-- The same for the semiclassical program, balanced (`Shor.tree_submission_correct_semiclassical_balanced`). -/
theorem orderFinding_correct_semiclassical_balanced {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.tree_submission_correct_semiclassical_balanced (qs := qs) policy) :=
  _root_.Shor.tree_submission_correct_semiclassical_balanced (qs := qs) policy

/-! ### The ancilla-free certificates (`submittedOverflow := .shave`): every phase product lowered
through `ofTreeShaved policy.policy policy.tree` (`ShaveCorrect.lean`). -/

theorem orderFinding_correct_shave {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_tree_submission_correct (qs := qs) policy) :=
  _root_.Shor.shave_tree_submission_correct (qs := qs) policy

theorem orderFinding_correct_semiclassical_shave {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_tree_submission_correct_semiclassical (qs := qs) policy) :=
  _root_.Shor.shave_tree_submission_correct_semiclassical (qs := qs) policy

theorem orderFinding_correct_balanced_shave {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_tree_submission_correct_balanced (qs := qs) policy) :=
  _root_.Shor.shave_tree_submission_correct_balanced (qs := qs) policy

theorem orderFinding_correct_semiclassical_balanced_shave {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.shave_tree_submission_correct_semiclassical_balanced (qs := qs) policy) :=
  _root_.Shor.shave_tree_submission_correct_semiclassical_balanced (qs := qs) policy

/-- **The certificate switch** of a tree submission's `.grow` document. Its `.shave` arm is not printed: the tree's
`.shave` document names the certificate of the product it prints (`AFSym.treeProductCertificate`) and its
`full_board`'s (`AFSym.treeCertificateFor`, `HRSHybrid.Shave.treeCertificateFor`); the balanced reference program
that `orderFinding_correct_balanced_shave` covers is not printed. -/
def certificateName : String :=
  if _root_.TreePolicySubmission.resolvedOverflow == .shave then
    "TreePolicySubmission.orderFinding_correct_balanced_shave"
  else "TreePolicySubmission.orderFinding_correct_balanced"

end TreePolicySubmission

/-! ## The generic theorems this check relies on -/

#assert_axioms _root_.Shor.Tree.lowerSignedPhaseProduct_correct
#assert_axioms _root_.Shor.Tree.lowerSignedPhaseProduct_preserves_clean
#assert_axioms _root_.Shor.Tree.submission_correct
#assert_axioms _root_.Shor.Tree.stepLayout_spec
#assert_axioms _root_.TreePolicySubmission.correct
#assert_axioms _root_.TreePolicySubmission.preserves_clean
#assert_axioms _root_.Shor.Tree.lowerCSignedPhaseProduct_correct
#assert_axioms _root_.Shor.Tree.lowerCSignedPhaseProduct_preserves_clean
#assert_axioms _root_.Shor.Tree.csubmission_correct
#assert_axioms _root_.TreePolicySubmission.ccorrect
#assert_axioms _root_.TreePolicySubmission.cpreserves_clean
#assert_axioms _root_.Shor.tree_submission_correct
#assert_axioms _root_.Shor.referenceProgramAt_ofPolicy
#assert_axioms _root_.TreePolicySubmission.orderFinding_correct
#assert_axioms _root_.Shor.tree_submission_correct_semiclassical
#assert_axioms _root_.Shor.PhaseProductLowerer.Reference.referenceSemiclassicalProgramAt_ofPolicy
#assert_axioms _root_.TreePolicySubmission.orderFinding_correct_semiclassical
#assert_axioms _root_.Shor.tree_submission_correct_balanced
#assert_axioms _root_.TreePolicySubmission.orderFinding_correct_balanced
#assert_axioms _root_.Shor.tree_submission_correct_semiclassical_balanced
#assert_axioms _root_.TreePolicySubmission.orderFinding_correct_semiclassical_balanced

#print axioms Shor.Tree.lowerSignedPhaseProduct_correct
#print axioms Shor.Tree.submission_correct
#print axioms TreePolicySubmission.policy
#print axioms TreePolicySubmission.correct
#print axioms TreePolicySubmission.preserves_clean
#print axioms Shor.Tree.lowerCSignedPhaseProduct_correct
#print axioms Shor.Tree.lowerCSignedPhaseProduct_preserves_clean
#print axioms Shor.Tree.csubmission_correct
#print axioms TreePolicySubmission.ccorrect
#print axioms TreePolicySubmission.cpreserves_clean
#print axioms Shor.tree_submission_correct
#print axioms Shor.referenceProgramAt_ofPolicy
#print axioms TreePolicySubmission.orderFinding_correct
#print axioms Shor.tree_submission_correct_balanced
#print axioms TreePolicySubmission.orderFinding_correct_balanced
#print axioms Shor.tree_submission_correct_semiclassical_balanced
#print axioms TreePolicySubmission.orderFinding_correct_semiclassical_balanced
