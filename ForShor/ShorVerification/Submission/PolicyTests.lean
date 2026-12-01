import ForShor.ShorVerification.Submission.PolicyTemplate
import ForShor.ShorVerification.Submission.PolicyDecide
import ForShor.ShorVerification.Submission.PolicyMain
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel

/-!
# Worked examples on the shipped policy

These are statements about the example policy that `PolicyTemplate.lean`
ships with, not about policies in general. They document how `choose`
routes a width to a band and show that the advisory shrink check can fire.
They live here, in `lean_lib PolicyTests`, and not in `PolicyCheck.lean`,
because `lean_lib PolicySubmission` is the acceptance check: anything in its
root that names the shipped bands or thresholds would reject every other
admissible policy. CI builds this library against the shipped template.
-/

namespace PolicySubmission

open Shor Operations

/-! The bands written in the template are the bands the policy carries, so
the policy `PolicyMain.lean` prints and the policy C1–C4 were proved about
are the same policy. `rfl`, because `policy` is built from them. -/

example : policy.bands = [(40, band0), (14, band1)] := rfl
example : band0.k = band0K := rfl
example : band0.ops = band0Ops := rfl
example : band1.k = band1K := rfl
example : band1.ops = band1Ops := rfl

/-! ## What the shipped policy chooses

One width per band, and one below the last threshold where the schoolbook
leaf takes over. These reduce by `rfl`: `choose` is a `List.find?` over a
literal band list. -/

example : policy.policy.choose 100 = some band0.table := rfl
example : policy.policy.choose 40 = some band0.table := rfl
example : policy.policy.choose 39 = some band1.table := rfl
example : policy.policy.choose 14 = some band1.table := rfl
example : policy.policy.choose 13 = none := rfl

/-! ## The advisory shrink check

Not an admissibility condition (see `PolicyDecide.lean`): a band whose table
does not shrink the width on its own range is dead weight, not unsound.
`PolicyMain` reports it per band (`"shrinks"` in `policy.json`). -/

/-- The check has teeth: dropping band 1's threshold to `12` is still a
perfectly admissible policy, but `bandShrinks` reports it as dead weight,
because this `k = 2` table maps `12 ↦ 12` and `13 ↦ 13` and so declines to
recurse at the bottom two widths of its own band. This is the warning a
submitter is meant to act on by raising the threshold. -/
example :
    _root_.Shor.Policy.bandShrinks
      { bands := [(40, band0), (12, band1)], sorted := by decide : ShorPolicySubmission }.policy 1
      = false := by decide +kernel

/-! ## The negation option

A policy chooses how a negation is built and priced, `oneQubit` unless it says `scratch`
(`ShorPolicySubmission.negation`). It is not an admissibility condition, so a policy that sets it is
accepted exactly as one that does not, and the document it prints (`negationFields`) names the method and
reports its charge. The charges are `Framework/Gatecount/ResourceModel.lean`'s, evaluated by the kernel. -/

/-- The shipped bands, with the field left out, so that it takes its default. -/
def policyNoField : ShorPolicySubmission := { bands := policy.bands, sorted := policy.sorted }

example : Shor.SubmissionDesign.resolved.readout = .coherent := rfl

/-! The pre-opt-in source API accepts positional construction, the original
constructor type, and destructuring as well as named records. -/

private def policyPositional : ShorPolicySubmission :=
  ⟨policy.bands, policy.sorted, policy.widthRule, policy.negation⟩

private def legacyConstructor :
    (bands : List (ℕ × ShorLoweringSetup)) → (bands.map Prod.fst).IsChain (· > ·) →
    WidthRule → NegationMethod → ShorPolicySubmission := @ShorPolicySubmission.mk

private def legacyWidthRule : ShorPolicySubmission → WidthRule
  | ⟨_, _, rule, _⟩ => rule

example : policyPositional.policy = policy.policy := rfl
example : (legacyConstructor policy.bands policy.sorted policy.widthRule policy.negation).policy =
    policy.policy := rfl
example : legacyWidthRule policyPositional = policy.widthRule := rfl

/-- The shipped bands on the scratch method. -/
def policyScratch : ShorPolicySubmission := { policy with negation := .scratch }

example : policyNoField.negation = .oneQubit := rfl
example : policyScratch.negation = .scratch := rfl
-- the shipped template names the default explicitly
example : policy.negation = .oneQubit := rfl

-- the option changes neither the bands nor what `choose` routes to
example : policyScratch.bands = policy.bands := rfl
example : policyScratch.policy.choose 100 = some band0.table := rfl
example : policyScratch.policy.choose 14 = some band1.table := rfl

-- the scratch policy is admissible, and the generic certificate applies to it exactly as to the default
example : policyScratch.policy.Admissible := ShorPolicySubmission.policy_admissible _
example : policyNoField.policy.Admissible := ShorPolicySubmission.policy_admissible _

theorem correct_scratch {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.policy_submission_correct (qs := qs) policyScratch) :=
  _root_.Shor.policy_submission_correct (qs := qs) policyScratch

#assert_axioms _root_.PolicySubmission.policyScratch

-- the policy is priced under the method it names
example : policyScratch.policy.resourceModel = shorGateResourceModelFor .scratch := rfl
example : policyNoField.policy.resourceModel = shorGateResourceModel := rfl

-- the charge each reports, at the benchmark width: scratch `3w-4, 5w-7, 2w-3, w+1`, default `5w-3, 17w-22, 12w-28, 1`
example : negateChargeAt policyScratch.negation 2048 =
    { x := 6140, cnot := 10233, toffoli := 4093, cleanAnc := 2049 } := by decide +kernel
example : negateChargeAt policyNoField.negation 2048 =
    { x := 10237, cnot := 34794, toffoli := 24548, cleanAnc := 1 } := by decide +kernel
example : negateChargeAt policyScratch.negation 2048 ≠ negateChargeAt policyNoField.negation 2048 := by
  decide +kernel

-- The printed fields: a policy without the option reports `oneQubit` and its charge, one with
-- `negation := .scratch` reports `scratch` and the scratch charge.
#eval show IO Unit from do
  let get (j : Lean.Json) (k : String) : String :=
    match j.getObjVal? k with | .ok v => v.compress | .error _ => "<missing>"
  let fields (s : ShorPolicySubmission) : Lean.Json := Lean.Json.mkObj (negationFields s)
  let one := fields policyNoField
  let scr := fields policyScratch
  unless get one "negation" == "\"oneQubit\"" do throw (IO.userError "default policy does not report oneQubit")
  unless get scr "negation" == "\"scratch\"" do throw (IO.userError "scratch policy does not report scratch")
  unless get one "negate_charge" == (_root_.Shor.negateChargeJson .oneQubit).compress do
    throw (IO.userError "default policy reports the wrong charge")
  unless get scr "negate_charge" == (_root_.Shor.negateChargeJson .scratch).compress do
    throw (IO.userError "scratch policy reports the wrong charge")
  unless get one "negate_charge" != get scr "negate_charge" do
    throw (IO.userError "the two methods report the same charge")
  IO.println s!"policy negation fields: default {get one "negation"}, scratch {get scr "negation"}"

end PolicySubmission

namespace Shor.SubmissionDesignTests

def explicitCoherent : SubmissionDesign := { readout := .coherent }
def explicitMeasured : SubmissionDesign := { readout := .semiclassical }

private def omitted : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.absent

private def coherent : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.explicitCoherent

private def measured : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.explicitMeasured

example : omitted = coherent := rfl
example : measured.readout = .semiclassical := rfl

def wrongType : Nat := 1

/-- error: optional declaration 'Shor.SubmissionDesignTests.wrongType' must have type Shor.SubmissionDesign -/
#guard_msgs in
example : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.wrongType

private def hidden : SubmissionDesign := explicitMeasured

/-- error: optional declaration 'Shor.SubmissionDesignTests.hidden' must be public; remove 'private' to opt in -/
#guard_msgs in
example : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.hidden

axiom unchecked : SubmissionDesign

noncomputable def uncheckedDesign : SubmissionDesign := by_elab
  SubmissionDesign.resolveDeclaration `Shor.SubmissionDesignTests.unchecked

/--
error: 'Shor.SubmissionDesignTests.uncheckedDesign' is not kernel-checked. Axioms outside the allowlist (propext, Classical.choice, Quot.sound):
  Shor.SubmissionDesignTests.unchecked  -- declared by the submission
-/
#guard_msgs in
#assert_axioms _root_.Shor.SubmissionDesignTests.uncheckedDesign

end Shor.SubmissionDesignTests

/-! ## The other optional declarations, and the opt-in combinations

The same resolver (`Shor.resolveOptional`) reads `submittedPrimitive` and
`submittedFullRunDesign`, so each is pinned here the way `submittedDesign` is above: absent
chooses the default, a declared value is read, and a private, wrongly typed or unchecked one is an
error. `optInRefusal` and `attestFullRun` are pure, so every refusal and every printed shape is
pinned without building a second policy. -/

namespace Shor.OptInTests

def explicitB2 : PrimitiveSynthesis := .catalyticB2
def explicitFullRun : FullRunDesign := FullRunDesign.quotientExact

private def noPrimitive : PrimitiveSynthesis := by_elab
  resolveOptional ``Shor.PrimitiveSynthesis ``Shor.PrimitiveSynthesis.rossSelinger
    `Shor.OptInTests.absent

private def b2 : PrimitiveSynthesis := by_elab
  resolveOptional ``Shor.PrimitiveSynthesis ``Shor.PrimitiveSynthesis.rossSelinger
    `Shor.OptInTests.explicitB2

example : noPrimitive = .rossSelinger := rfl
example : b2 = .catalyticB2 := rfl

private def noFullRun : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.absent

private def someFullRun : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.explicitFullRun

#guard noFullRun == FullRunDesign.reference
#guard someFullRun == FullRunDesign.quotientExact

def wrongType : Nat := 1

/-- error: optional declaration 'Shor.OptInTests.wrongType' must have type Shor.PrimitiveSynthesis -/
#guard_msgs in
example : PrimitiveSynthesis := by_elab
  resolveOptional ``Shor.PrimitiveSynthesis ``Shor.PrimitiveSynthesis.rossSelinger `Shor.OptInTests.wrongType

/-- error: optional declaration 'Shor.OptInTests.wrongType' must have type Shor.FullRunDesign -/
#guard_msgs in
example : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.wrongType

private def hiddenB2 : PrimitiveSynthesis := .catalyticB2
private def hiddenFullRun : FullRunDesign := FullRunDesign.quotientExact

/-- error: optional declaration 'Shor.OptInTests.hiddenB2' must be public; remove 'private' to opt in -/
#guard_msgs in
example : PrimitiveSynthesis := by_elab
  resolveOptional ``Shor.PrimitiveSynthesis ``Shor.PrimitiveSynthesis.rossSelinger `Shor.OptInTests.hiddenB2

/-- error: optional declaration 'Shor.OptInTests.hiddenFullRun' must be public; remove 'private' to opt in -/
#guard_msgs in
example : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.hiddenFullRun

axiom uncheckedFullRun : FullRunDesign

noncomputable def uncheckedFullRunDesign : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.uncheckedFullRun

/--
error: 'Shor.OptInTests.uncheckedFullRunDesign' is not kernel-checked. Axioms outside the allowlist (propext, Classical.choice, Quot.sound):
  Shor.OptInTests.uncheckedFullRun  -- declared by the submission
-/
#guard_msgs in
#assert_axioms _root_.Shor.OptInTests.uncheckedFullRunDesign

/-! `refuseOptional` is what keeps full-run synthesis off the PhaseTripleProduct board: it fails for
a public or a private declaration and is silent for an absent one. -/

def declared : Nat := 1
private def declaredPrivately : Nat := 1

run_cmd (refuseOptional `Shor.OptInTests.neverDeclared
  `ForShor.ShorVerification.Submission.PolicyTests "refused")

/-- error: refused -/
#guard_msgs in
run_cmd (refuseOptional `Shor.OptInTests.declared
  `ForShor.ShorVerification.Submission.PolicyTests "refused")

/-- error: refused -/
#guard_msgs in
run_cmd (refuseOptional `Shor.OptInTests.declaredPrivately
  `ForShor.ShorVerification.Submission.PolicyTests "refused")

/-! ### `optInRefusal`: every refusal, and the combinations that pass -/

-- args: fullRun primitive submitted balanced exact widthTable
#guard (optInRefusal .reference .rossSelinger false false false false).isNone
#guard (optInRefusal FullRunDesign.quotientExact .rossSelinger true true true false).isNone
#guard (optInRefusal FullRunDesign.quotientExact .rossSelinger false true true false).isSome
#guard (optInRefusal FullRunDesign.quotientExact .rossSelinger true false true false).isSome
#guard (optInRefusal FullRunDesign.quotientExact .rossSelinger true true true true).isSome
#guard (optInRefusal .reference .catalyticB2 false true true false).isNone
#guard (optInRefusal .reference .catalyticB2 false false false false).isSome
#guard (optInRefusal .reference .adaptiveB3 false true true true).isSome

/-! ### `attestFullRun`: the three printed shapes -/

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]

-- `reference` is no design at all: the document is unchanged, no key.
#guard (attestFullRun .reference base).compress == base.compress
-- a qualified selection names its profile, and carries no design body
#guard (attestFullRun FullRunDesign.quotientExact base).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"profile\":\"quotient-exact\","
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
-- an unqualified, body-serializable selection carries its design, and no profile
#guard (attestFullRun { data := some ⟨.catalytic, .exact⟩ } base).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"data\":"
     ++ "{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
-- an unattestable selection adds nothing; `PolicyCheck.fullRun_attestable` refuses it at build time
#guard (attestFullRun { step1 := some .fallback } base).compress == base.compress

/-! ### The resolved value is the kernel value

`@[implemented_by]` makes compiled code differ from the value the kernel checked. A resolver that
returned the declaration's *name* would hand `lake exe` the compiled value, so the build-time rules
below would judge one design while the output named another. The first guard is the control: it
shows the name does follow the compiled code (so the second is not vacuous). -/

def evilDesign : FullRunDesign := { exponent := some ⟨.rossSelinger, .exact⟩ }
@[implemented_by evilDesign] def mismatched : FullRunDesign := FullRunDesign.quotientExact
@[irreducible, implemented_by evilDesign] def mismatchedIrreducible : FullRunDesign :=
  FullRunDesign.quotientExact

private def byName : FullRunDesign := by_elab pure (Lean.mkConst `Shor.OptInTests.mismatched)

private def resolvedMismatch : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference `Shor.OptInTests.mismatched

private def resolvedMismatchIrreducible : FullRunDesign := by_elab
  resolveOptional ``Shor.FullRunDesign ``Shor.FullRunDesign.reference
    `Shor.OptInTests.mismatchedIrreducible

/-- info: none -/
#guard_msgs in
#eval byName.label?

/-- info: some "quotient-exact" -/
#guard_msgs in
#eval resolvedMismatch.label?

/-- info: some "quotient-exact" -/
#guard_msgs in
#eval resolvedMismatchIrreducible.label?

/-! ### The build-time rules: each accepts what it should, and refuses with its own message

`PolicyCheck`'s theorems apply these rules to the submitted declarations. The shipped policy
declares nothing, so the refusals are pinned here on explicit values. -/

open Shor.OptIn

private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩

#guard attestable .reference
#guard attestable FullRunDesign.quotientExact
#guard attestable { data := some ⟨.catalytic, .exact⟩ }
#guard !attestable { exponent := some ⟨.rossSelinger, .exact⟩ }
#guard !attestable { step1 := some .fallback }
#guard !attestable { step4 := some .selectiveKick }
#guard attestable { step2 := some (.catalytic ceil1e3) }
#guard attestable { step2 := some .rossSelinger }
#guard !attestable { multiplier := .splitCompare, step2 := some (.catalytic ceil1e3) }
#guard !attestable { multiplier := .quotientStream, data := some ⟨.catalytic, .exact⟩ }
#guard exclusive FullRunDesign.quotientExact .rossSelinger
#guard exclusive .reference .catalyticB2
#guard !exclusive FullRunDesign.quotientExact .catalyticB2
#guard semiclassicalOnly FullRunDesign.quotientExact .semiclassical
#guard semiclassicalOnly .reference .coherent
#guard !semiclassicalOnly FullRunDesign.quotientExact .coherent

example : attestable FullRunDesign.quotientExact = true := by full_run_attestable_check
example : exclusive .reference .catalyticB2 = true := by full_run_exclusive_check
example : semiclassicalOnly FullRunDesign.quotientExact .semiclassical = true := by
  full_run_semiclassical_check

/-- error: submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices and catalytic phase-product steps on the reference multiplier topology: remove the multiplier topology, rotation backends, non-catalytic phase-product routes and the exponent family (a full run has no exponent register), or use a qualified profile. -/
#guard_msgs in
example : attestable { exponent := some ⟨.rossSelinger, .exact⟩ } = true := by
  full_run_attestable_check

/-- error: submittedFullRunDesign and submittedPrimitive are both set, and that pair is not qualified: remove one of them. -/
#guard_msgs in
example : exclusive FullRunDesign.quotientExact .catalyticB2 = true := by
  full_run_exclusive_check

/-- error: submittedFullRunDesign is refused: a full run is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign. -/
#guard_msgs in
example : semiclassicalOnly FullRunDesign.quotientExact .coherent = true := by
  full_run_semiclassical_check

end Shor.OptInTests

/-! ## The comparator opt-in (`submittedComparator`, `submittedHybridApproxCT`, `submittedScaledCatalyticRoute`)

Read by the same resolver as the other opt-ins, so each is pinned the same way: absent chooses the
default, the explicit default is the same value as omission, a declared value is read, and a
private, wrongly typed or unchecked one is an error. Then the printed shapes (the defaults add no
key, so the document is byte-identical to the one printed before the options existed), the flag
refusals, and every build-time rule with passing examples, at least two refused examples and its
exact message. The rule section is generated from `PolicyCheck.lean`'s messages
(a generator script run once; the pins below are its output). -/

namespace Shor.ComparatorTests

open Shor.OptIn

def explicitScratch : ComparatorChoice := .scratch
def hybridDecl : ComparatorChoice := .hrsPPHybrid
def ct85 : HybridApproxCT := { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) }
def emptyCT : HybridApproxCT := {}
def explicitRouteA : ScaledCatalyticRoute := .inPlaceMultiply
def routeBY : ScaledCatalyticRoute := .leafY
def ceil25e5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

private def omittedC : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.absent

private def scratchC : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.explicitScratch

private def hybridC : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.hybridDecl

-- omission and the explicit default are the same value, so every rule and every printed byte agrees
example : omittedC = scratchC := rfl
example : omittedC = .scratch := rfl
example : hybridC = .hrsPPHybrid := rfl
-- the shipped template declares none of the three
example : PolicySubmission.resolvedComparator = .scratch := rfl
example : PolicySubmission.resolvedHybridApproxCT = none := rfl
example : PolicySubmission.resolvedScaledCatalyticRoute = .inPlaceMultiply := rfl

private def noCT : Option HybridApproxCT := by_elab
  resolveOptionalSome ``Shor.HybridApproxCT `Shor.ComparatorTests.absent

private def someCT : Option HybridApproxCT := by_elab
  resolveOptionalSome ``Shor.HybridApproxCT `Shor.ComparatorTests.ct85

private def emptyDeclCT : Option HybridApproxCT := by_elab
  resolveOptionalSome ``Shor.HybridApproxCT `Shor.ComparatorTests.emptyCT

example : noCT = none := rfl
example : someCT = some ct85 := rfl
-- a declaration that cuts nothing is read, and canonicalises to omission (exact CT)
example : emptyDeclCT = some {} := rfl
example : HybridApproxCT.canon emptyDeclCT = none := rfl
example : HybridApproxCT.canon someCT = some ct85 := rfl
example : HybridApproxCT.canon noCT = none := rfl

private def omittedR : ScaledCatalyticRoute := by_elab
  resolveOptional ``Shor.ScaledCatalyticRoute ``Shor.ScaledCatalyticRoute.inPlaceMultiply `Shor.ComparatorTests.absent

private def explicitR : ScaledCatalyticRoute := by_elab
  resolveOptional ``Shor.ScaledCatalyticRoute ``Shor.ScaledCatalyticRoute.inPlaceMultiply `Shor.ComparatorTests.explicitRouteA

private def declaredR : ScaledCatalyticRoute := by_elab
  resolveOptional ``Shor.ScaledCatalyticRoute ``Shor.ScaledCatalyticRoute.inPlaceMultiply `Shor.ComparatorTests.routeBY

example : omittedR = explicitR := rfl
example : omittedR = .inPlaceMultiply := rfl
example : declaredR = .leafY := rfl

def wrongType : Nat := 1

/-- error: optional declaration 'Shor.ComparatorTests.wrongType' must have type Shor.ComparatorChoice -/
#guard_msgs in
example : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.wrongType

/-- error: optional declaration 'Shor.ComparatorTests.wrongType' must have type Shor.HybridApproxCT -/
#guard_msgs in
example : Option HybridApproxCT := by_elab
  resolveOptionalSome ``Shor.HybridApproxCT `Shor.ComparatorTests.wrongType

/-- error: optional declaration 'Shor.ComparatorTests.wrongType' must have type Shor.ScaledCatalyticRoute -/
#guard_msgs in
example : ScaledCatalyticRoute := by_elab
  resolveOptional ``Shor.ScaledCatalyticRoute ``Shor.ScaledCatalyticRoute.inPlaceMultiply `Shor.ComparatorTests.wrongType

private def hiddenHybrid : ComparatorChoice := .hrsPPHybrid
private def hiddenCT : HybridApproxCT := ct85
private def hiddenRoute : ScaledCatalyticRoute := .extendedHalf

/-- error: optional declaration 'Shor.ComparatorTests.hiddenHybrid' must be public; remove 'private' to opt in -/
#guard_msgs in
example : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.hiddenHybrid

/-- error: optional declaration 'Shor.ComparatorTests.hiddenCT' must be public; remove 'private' to opt in -/
#guard_msgs in
example : Option HybridApproxCT := by_elab
  resolveOptionalSome ``Shor.HybridApproxCT `Shor.ComparatorTests.hiddenCT

/-- error: optional declaration 'Shor.ComparatorTests.hiddenRoute' must be public; remove 'private' to opt in -/
#guard_msgs in
example : ScaledCatalyticRoute := by_elab
  resolveOptional ``Shor.ScaledCatalyticRoute ``Shor.ScaledCatalyticRoute.inPlaceMultiply `Shor.ComparatorTests.hiddenRoute

axiom uncheckedHybrid : ComparatorChoice

noncomputable def uncheckedComparator : ComparatorChoice := by_elab
  resolveOptional ``Shor.ComparatorChoice ``Shor.ComparatorChoice.scratch `Shor.ComparatorTests.uncheckedHybrid

/--
error: 'Shor.ComparatorTests.uncheckedComparator' is not kernel-checked. Axioms outside the allowlist (propext, Classical.choice, Quot.sound):
  Shor.ComparatorTests.uncheckedHybrid  -- declared by the submission
-/
#guard_msgs in
#assert_axioms _root_.Shor.ComparatorTests.uncheckedComparator

/-! ### The printed shapes

The defaults add nothing, for every document, by definition: these are the byte-identity half of
default preservation (`PolicyMain.main` prints `ScaledCatalyticRoute.attest r (HybridApproxCT.attest a
(ComparatorChoice.attest c doc))`, so with the defaults it prints `doc`, the document it printed
before). -/

theorem attest_scratch (out : Lean.Json) : ComparatorChoice.attest .scratch out = out := rfl
theorem attest_exactCT (out : Lean.Json) : HybridApproxCT.attest none out = out := rfl
theorem attest_emptyCT (out : Lean.Json) : HybridApproxCT.attest (some {}) out = out := rfl
theorem attest_routeA (out : Lean.Json) : ScaledCatalyticRoute.attest .inPlaceMultiply out = out := rfl

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]

#guard (HybridApproxCT.attest none (ComparatorChoice.attest omittedC base)).compress == base.compress
#guard (ScaledCatalyticRoute.attest explicitR (HybridApproxCT.attest emptyDeclCT (ComparatorChoice.attest scratchC base))).compress
  == base.compress
#guard (ComparatorChoice.attest .hrsPPHybrid base).compress
  == "{\"schema\":\"base\",\"submitted_comparator\":\"HRS-PP-hybrid\"}"
#guard (HybridApproxCT.attest (some { t1 := some (.truncated 85), t2 := some (.leadingBit 38), low := some 40 }) base).compress
  == "{\"schema\":\"base\",\"submitted_hybrid_approx_ct\":{\"low\":{\"cut\":\"truncated\",\"t\":40},"
     ++ "\"schema\":\"forshor.hybrid-approx-ct/v2\",\"t1\":{\"cut\":\"truncated\",\"t\":85},"
     ++ "\"t2\":{\"cut\":\"leading_bit\",\"t\":38}}}"
-- the leading-bit label is never the Python band's `approximate`
#guard (HybridCut.json (.leadingBit 3)).compress == "{\"cut\":\"leading_bit\",\"t\":3}"
#guard [ScaledCatalyticRoute.leafY, .extendedHalf, .partialProductKicks].map
    (fun r => (ScaledCatalyticRoute.attest r base).compress)
  == ["{\"schema\":\"base\",\"submitted_scaled_catalytic_route\":\"B-Y\"}",
      "{\"schema\":\"base\",\"submitted_scaled_catalytic_route\":\"B-ext\"}",
      "{\"schema\":\"base\",\"submitted_scaled_catalytic_route\":\"B-pp\"}"]
#guard ComparatorChoice.label? .scratch == none
#guard ComparatorChoice.label? .hrsPPHybrid == some "HRS-PP-hybrid"

/-! ### `comparatorOptInRefusal`: every refusal, and the combinations that pass -/

-- args: comparator approxCT submitted balanced widthTable (route)
#guard (comparatorOptInRefusal .scratch none false false false).isNone
#guard (comparatorOptInRefusal .scratch none false false true).isNone
#guard (comparatorOptInRefusal .scratch none false false true .inPlaceMultiply).isNone
#guard (comparatorOptInRefusal .hrsPPHybrid none true true false).isNone
#guard (comparatorOptInRefusal .hrsPPHybrid (some ct85) true true false).isNone
#guard (comparatorOptInRefusal .hrsPPHybrid none true true false .leafY).isNone
#guard comparatorOptInRefusal .hrsPPHybrid none false true false
  == some "the HRS-PP-hybrid comparator requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .hrsPPHybrid none true false false
  == some "the HRS-PP-hybrid comparator requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .hrsPPHybrid none true true true
  == some "the HRS-PP-hybrid comparator requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .scratch (some ct85) false true false
  == some "the hybrid approximate CT requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .scratch (some ct85) true true true
  == some "the hybrid approximate CT requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .scratch none false true false .partialProductKicks
  == some "the catalytic a = -M route requires --balanced --readout submitted and cannot be used with --width-table"
#guard comparatorOptInRefusal .scratch none true true true .leafY
  == some "the catalytic a = -M route requires --balanced --readout submitted and cannot be used with --width-table"
-- the pre-existing flag rule is untouched by the comparator: same answers as before
#guard (optInRefusal .reference .rossSelinger false false false false).isNone

/-! ### The build-time rules

Each rule passes for the defaults whatever else is declared, and each refused example fails with that
rule's own message (no two causes share one). -/

#guard [fun c => comparatorScratchFamily c FullRunDesign.splitStep4Kicks,
        fun c => comparatorMultiplier c FullRunDesign.quotientExact,
        fun c => comparatorNegation c .scratch, fun c => comparatorExclusive c .catalyticB2,
        fun c => comparatorSelectiveKick c FullRunDesign.splitStep4Kicks,
        fun c => comparatorFamilyExact c { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ },
        fun c => approxCTNotStacked c (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }].all
  (· .scratch)
#guard [fun d => scaledRouteNeedsCatalytic .inPlaceMultiply d, selectiveKickSteps, selectiveKickGradientBits].all
  (· .reference)
-- the qualified profiles keep their labels: `.selectiveKick` is `.selectiveKick {}`
#guard FullRunDesign.splitStep4Kicks.step4 == some (.selectiveKick {})
#guard FullRunDesign.qualified.all fun p => selectiveKickSteps p.1 && selectiveKickGradientBits p.1

/-! ### The hybrid itself is accepted

`R:cmp-unpriced` (the temporary rule `comparatorPriced`) was lifted once the consumer's comparator overlay
prices the `hybrid` block. `allRules` is the conjunction of every build-time rule `PolicyCheck`
decides, so the hybrid with the defaults, and every design of the offered hybrid menu, passes them all;
the other refusal classes still bite (the last three guards). -/

def allRules (c : ComparatorChoice) (a : Option HybridApproxCT) (rt : ScaledCatalyticRoute)
    (r : SubmissionReadout) (n : NegationMethod) (p : PrimitiveSynthesis) (d : FullRunDesign) : Bool :=
  attestable d && exclusive d p && semiclassicalOnly d r && comparatorScratchFamily c d &&
    comparatorFamilyNeedsHybrid c d && comparatorFamilyExact c d && comparatorMultiplier c d &&
    comparatorNegation c n && comparatorExclusive c p && comparatorSelectiveKick c d &&
    selectiveKickSteps d && selectiveKickGradientBits d && approxCTNeedsHybrid c a &&
    approxCTNotStacked c a d && scaledRouteNeedsCatalytic rt d

-- the declarations alone, as `PolicyCheck` resolves them
#guard allRules hybridDecl none .inPlaceMultiply .coherent .oneQubit .rossSelinger .reference
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger .reference
#guard allRules .hrsPPHybrid (HybridApproxCT.canon (some ct85)) .inPlaceMultiply .semiclassical .oneQubit
  .rossSelinger .reference
#guard allRules .hrsPPHybrid (HybridApproxCT.canon (some emptyCT)) explicitRouteA .coherent .oneQubit
  .rossSelinger .reference

/-- The offered hybrid menu: 44 designs (approximate CT,
route, readout, full-run design), RS primitive and the default negation. -/
def offeredHybridMenu : List (Option HybridApproxCT × ScaledCatalyticRoute × SubmissionReadout × FullRunDesign) := [
    (none, .inPlaceMultiply, .coherent, FullRunDesign.reference),
    (none, .inPlaceMultiply, .semiclassical, FullRunDesign.reference),
    (none, .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .approximate ceil25e5⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ work := some ⟨.rossSelinger, .approximate ceil25e5⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .approximate ceil25e5⟩, comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    (none, .inPlaceMultiply, .semiclassical, ({ work := some ⟨.catalytic, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    (none, .extendedHalf, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    (none, .extendedHalf, .semiclassical, ({ work := some ⟨.catalytic, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .coherent, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t2 := some (.truncated 85), t5 := some (.truncated 85) })), .extendedHalf, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .coherent, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .approximate ceil25e5⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .approximate ceil25e5⟩, comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })), .extendedHalf, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .coherent, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, ({ work := some ⟨.rossSelinger, .approximate ceil25e5⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .inPlaceMultiply, .semiclassical, ({ work := some ⟨.catalytic, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .extendedHalf, .semiclassical, ({ comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { t2 := some (.leadingBit 85) })), .extendedHalf, .semiclassical, ({ work := some ⟨.catalytic, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .coherent, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, FullRunDesign.reference),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .approximate ceil25e5⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ work := some ⟨.rossSelinger, .approximate ceil25e5⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.catalytic, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign)),
    ((HybridApproxCT.canon (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 })), .inPlaceMultiply, .semiclassical, ({ data := some ⟨.rossSelinger, .approximate ceil25e5⟩, comparator := some ⟨.rossSelinger, .exact⟩ } : FullRunDesign))]

#guard offeredHybridMenu.length == 44
#guard offeredHybridMenu.all fun (a, rt, r, d) => allRules .hrsPPHybrid a rt r .oneQubit .rossSelinger d
-- the guard can fail: off the menu, the remaining rules still refuse the hybrid
#guard !(allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .scratch .rossSelinger .reference)
#guard !(allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 .reference)
#guard !(allRules .hrsPPHybrid none routeBY .semiclassical .oneQubit .rossSelinger .reference)

-- comparator_scratch_family_check
#guard comparatorScratchFamily .scratch { scratch := some ⟨.rossSelinger, .exact⟩ }
example : comparatorScratchFamily .scratch { scratch := some ⟨.rossSelinger, .exact⟩ } = true := by comparator_scratch_family_check
#guard comparatorScratchFamily .hrsPPHybrid { data := some ⟨.rossSelinger, .exact⟩ }
example : comparatorScratchFamily .hrsPPHybrid { data := some ⟨.rossSelinger, .exact⟩ } = true := by comparator_scratch_family_check
#guard !(comparatorScratchFamily .hrsPPHybrid { scratch := some ⟨.rossSelinger, .exact⟩ })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a scratch QFT family (Shor.OptIn.comparatorScratchFamily): the hybrid has no scratch register, so no `scratch` or `scratchRotations` value names a site, the exact Ross-Selinger value included. Remove the scratch family from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorScratchFamily .hrsPPHybrid { scratch := some ⟨.rossSelinger, .exact⟩ } = true := by
  comparator_scratch_family_check
#guard !(comparatorScratchFamily .hrsPPHybrid { scratch := some ⟨.catalytic, .approximate ceil25e5⟩ })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a scratch QFT family (Shor.OptIn.comparatorScratchFamily): the hybrid has no scratch register, so no `scratch` or `scratchRotations` value names a site, the exact Ross-Selinger value included. Remove the scratch family from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorScratchFamily .hrsPPHybrid { scratch := some ⟨.catalytic, .approximate ceil25e5⟩ } = true := by
  comparator_scratch_family_check
#guard !(comparatorScratchFamily .hrsPPHybrid { scratchRotations := some .fallback })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a scratch QFT family (Shor.OptIn.comparatorScratchFamily): the hybrid has no scratch register, so no `scratch` or `scratchRotations` value names a site, the exact Ross-Selinger value included. Remove the scratch family from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorScratchFamily .hrsPPHybrid { scratchRotations := some .fallback } = true := by
  comparator_scratch_family_check

-- comparator_family_check
#guard comparatorFamilyNeedsHybrid .hrsPPHybrid { comparator := some ⟨.rossSelinger, .exact⟩ }
example : comparatorFamilyNeedsHybrid .hrsPPHybrid { comparator := some ⟨.rossSelinger, .exact⟩ } = true := by comparator_family_check
#guard comparatorFamilyNeedsHybrid .scratch FullRunDesign.quotientExact
example : comparatorFamilyNeedsHybrid .scratch FullRunDesign.quotientExact = true := by comparator_family_check
#guard !(comparatorFamilyNeedsHybrid .scratch { comparator := some ⟨.rossSelinger, .exact⟩ })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyNeedsHybrid): the `comparator` QFT family names the HRS-PP-hybrid comparator transforms, and this policy keeps the scratch comparator, whose transform is the `scratch` family. Remove the comparator family, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : comparatorFamilyNeedsHybrid .scratch { comparator := some ⟨.rossSelinger, .exact⟩ } = true := by
  comparator_family_check
#guard !(comparatorFamilyNeedsHybrid .scratch { data := some ⟨.catalytic, .exact⟩, comparator := some ⟨.catalytic, .exact⟩ })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyNeedsHybrid): the `comparator` QFT family names the HRS-PP-hybrid comparator transforms, and this policy keeps the scratch comparator, whose transform is the `scratch` family. Remove the comparator family, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : comparatorFamilyNeedsHybrid .scratch { data := some ⟨.catalytic, .exact⟩, comparator := some ⟨.catalytic, .exact⟩ } = true := by
  comparator_family_check

-- comparator_family_exact_check
#guard comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.catalytic, .exact⟩ }
example : comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.catalytic, .exact⟩ } = true := by comparator_family_exact_check
#guard comparatorFamilyExact .scratch { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
example : comparatorFamilyExact .scratch { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by comparator_family_exact_check
#guard !(comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyExact): a QftChoice on the `comparator` family applies to every comparator member, including the a = -M transform on lowWork, which is exact only. Use `target := .exact` on the comparator family, and approximate the a = 1 members with submittedHybridApproxCT's cutoffs wide, carry, accum and low. -/
#guard_msgs in
example : comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by
  comparator_family_exact_check
#guard !(comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyExact): a QftChoice on the `comparator` family applies to every comparator member, including the a = -M transform on lowWork, which is exact only. Use `target := .exact` on the comparator family, and approximate the a = 1 members with submittedHybridApproxCT's cutoffs wide, carry, accum and low. -/
#guard_msgs in
example : comparatorFamilyExact .hrsPPHybrid { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ } = true := by
  comparator_family_exact_check

-- comparator_multiplier_check
#guard comparatorMultiplier .scratch FullRunDesign.quotientExact
example : comparatorMultiplier .scratch FullRunDesign.quotientExact = true := by comparator_multiplier_check
#guard comparatorMultiplier .hrsPPHybrid { data := some ⟨.catalytic, .exact⟩ }
example : comparatorMultiplier .hrsPPHybrid { data := some ⟨.catalytic, .exact⟩ } = true := by comparator_multiplier_check
#guard !(comparatorMultiplier .hrsPPHybrid FullRunDesign.quotientExact)
/-- error: submittedComparator := .hrsPPHybrid is refused together with a multiplier topology (Shor.OptIn.comparatorMultiplier): the hybrid replaces Steps 3 and 4 of the reference multiplier and is a different construction from quotientStream and splitCompare. Remove the multiplier topology (and every profile that sets one) from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorMultiplier .hrsPPHybrid FullRunDesign.quotientExact = true := by
  comparator_multiplier_check
#guard !(comparatorMultiplier .hrsPPHybrid FullRunDesign.splitStep4Kicks)
/-- error: submittedComparator := .hrsPPHybrid is refused together with a multiplier topology (Shor.OptIn.comparatorMultiplier): the hybrid replaces Steps 3 and 4 of the reference multiplier and is a different construction from quotientStream and splitCompare. Remove the multiplier topology (and every profile that sets one) from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorMultiplier .hrsPPHybrid FullRunDesign.splitStep4Kicks = true := by
  comparator_multiplier_check
#guard !(comparatorMultiplier .hrsPPHybrid { multiplier := .splitCompare })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a multiplier topology (Shor.OptIn.comparatorMultiplier): the hybrid replaces Steps 3 and 4 of the reference multiplier and is a different construction from quotientStream and splitCompare. Remove the multiplier topology (and every profile that sets one) from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorMultiplier .hrsPPHybrid { multiplier := .splitCompare } = true := by
  comparator_multiplier_check

-- comparator_negation_check
#guard comparatorNegation .hrsPPHybrid .oneQubit
example : comparatorNegation .hrsPPHybrid .oneQubit = true := by comparator_negation_check
#guard comparatorNegation .scratch .scratch
example : comparatorNegation .scratch .scratch = true := by comparator_negation_check
#guard !(comparatorNegation .hrsPPHybrid .scratch)
/-- error: submittedComparator := .hrsPPHybrid is refused together with `negation := .scratch` (Shor.OptIn.comparatorNegation): the hybrid route takes the default negation only. Set `negation := .oneQubit` or delete the line. -/
#guard_msgs in
example : comparatorNegation .hrsPPHybrid .scratch = true := by
  comparator_negation_check
#guard !(comparatorNegation .hrsPPHybrid PolicySubmission.policyScratch.negation)
/-- error: submittedComparator := .hrsPPHybrid is refused together with `negation := .scratch` (Shor.OptIn.comparatorNegation): the hybrid route takes the default negation only. Set `negation := .oneQubit` or delete the line. -/
#guard_msgs in
example : comparatorNegation .hrsPPHybrid PolicySubmission.policyScratch.negation = true := by
  comparator_negation_check

-- comparator_exclusive_check
#guard comparatorExclusive .hrsPPHybrid .rossSelinger
example : comparatorExclusive .hrsPPHybrid .rossSelinger = true := by comparator_exclusive_check
#guard comparatorExclusive .scratch .catalyticB2
example : comparatorExclusive .scratch .catalyticB2 = true := by comparator_exclusive_check
#guard !(comparatorExclusive .hrsPPHybrid .catalyticB2)
/-- error: submittedComparator and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.comparatorExclusive): remove one of them. -/
#guard_msgs in
example : comparatorExclusive .hrsPPHybrid .catalyticB2 = true := by
  comparator_exclusive_check
#guard !(comparatorExclusive .hrsPPHybrid .adaptiveB3)
/-- error: submittedComparator and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.comparatorExclusive): remove one of them. -/
#guard_msgs in
example : comparatorExclusive .hrsPPHybrid .adaptiveB3 = true := by
  comparator_exclusive_check

-- comparator_selective_kick_check
#guard comparatorSelectiveKick .scratch FullRunDesign.splitStep4Kicks
example : comparatorSelectiveKick .scratch FullRunDesign.splitStep4Kicks = true := by comparator_selective_kick_check
#guard comparatorSelectiveKick .hrsPPHybrid { step2 := some .fallback }
example : comparatorSelectiveKick .hrsPPHybrid { step2 := some .fallback } = true := by comparator_selective_kick_check
#guard comparatorSelectiveKick .hrsPPHybrid { step1 := some .selectiveKick }
example : comparatorSelectiveKick .hrsPPHybrid { step1 := some .selectiveKick } = true := by comparator_selective_kick_check
#guard !(comparatorSelectiveKick .hrsPPHybrid { step4 := some .selectiveKick })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): selectiveKick on the hybrid's Step 2 and Step 4 products is not priced yet; it is wired after the phase-step catalysis (CMA) plumbing. Remove it from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorSelectiveKick .hrsPPHybrid { step4 := some .selectiveKick } = true := by
  comparator_selective_kick_check
#guard !(comparatorSelectiveKick .hrsPPHybrid FullRunDesign.splitStep2FallbackStep4Kicks)
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): selectiveKick on the hybrid's Step 2 and Step 4 products is not priced yet; it is wired after the phase-step catalysis (CMA) plumbing. Remove it from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorSelectiveKick .hrsPPHybrid FullRunDesign.splitStep2FallbackStep4Kicks = true := by
  comparator_selective_kick_check
#guard !(comparatorSelectiveKick .hrsPPHybrid { step2 := some (.selectiveKick { maxGradientBits := 8 }) })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): selectiveKick on the hybrid's Step 2 and Step 4 products is not priced yet; it is wired after the phase-step catalysis (CMA) plumbing. Remove it from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorSelectiveKick .hrsPPHybrid { step2 := some (.selectiveKick { maxGradientBits := 8 }) } = true := by
  comparator_selective_kick_check

-- selective_kick_steps_check
#guard selectiveKickSteps FullRunDesign.splitStep4Kicks
example : selectiveKickSteps FullRunDesign.splitStep4Kicks = true := by selective_kick_steps_check
#guard selectiveKickSteps { step2 := some .selectiveKick, step4 := some .selectiveKick, step1 := some .rossSelinger }
example : selectiveKickSteps { step2 := some .selectiveKick, step4 := some .selectiveKick, step1 := some .rossSelinger } = true := by selective_kick_steps_check
#guard !(selectiveKickSteps { step1 := some .selectiveKick })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickSteps): selectiveKick acts on the uncontrolled, fixed-coefficient phase products of Steps 2 and 4 only; Steps 1 and 5 are controlled, with angles that depend on the round. Remove selectiveKick from step1 and step5. -/
#guard_msgs in
example : selectiveKickSteps { step1 := some .selectiveKick } = true := by
  selective_kick_steps_check
#guard !(selectiveKickSteps { step5 := some (.selectiveKick { maxGradientBits := 16 }) })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickSteps): selectiveKick acts on the uncontrolled, fixed-coefficient phase products of Steps 2 and 4 only; Steps 1 and 5 are controlled, with angles that depend on the round. Remove selectiveKick from step1 and step5. -/
#guard_msgs in
example : selectiveKickSteps { step5 := some (.selectiveKick { maxGradientBits := 16 }) } = true := by
  selective_kick_steps_check
#guard !(selectiveKickSteps { FullRunDesign.splitStep4Kicks with step1 := some .selectiveKick })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickSteps): selectiveKick acts on the uncontrolled, fixed-coefficient phase products of Steps 2 and 4 only; Steps 1 and 5 are controlled, with angles that depend on the round. Remove selectiveKick from step1 and step5. -/
#guard_msgs in
example : selectiveKickSteps { FullRunDesign.splitStep4Kicks with step1 := some .selectiveKick } = true := by
  selective_kick_steps_check

-- selective_kick_gradient_bits_check
#guard selectiveKickGradientBits FullRunDesign.splitStep4Kicks
example : selectiveKickGradientBits FullRunDesign.splitStep4Kicks = true := by selective_kick_gradient_bits_check
#guard selectiveKickGradientBits { step2 := some (.selectiveKick { maxGradientBits := 4 }), step4 := some (.selectiveKick { maxGradientBits := 32 }) }
example : selectiveKickGradientBits { step2 := some (.selectiveKick { maxGradientBits := 4 }), step4 := some (.selectiveKick { maxGradientBits := 32 }) } = true := by selective_kick_gradient_bits_check
#guard !(selectiveKickGradientBits { step4 := some (.selectiveKick { maxGradientBits := 3 }) })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickGradientBits): a selectiveKick's maxGradientBits must lie in 4..32 (default 32). -/
#guard_msgs in
example : selectiveKickGradientBits { step4 := some (.selectiveKick { maxGradientBits := 3 }) } = true := by
  selective_kick_gradient_bits_check
#guard !(selectiveKickGradientBits { step2 := some (.selectiveKick { maxGradientBits := 33 }) })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickGradientBits): a selectiveKick's maxGradientBits must lie in 4..32 (default 32). -/
#guard_msgs in
example : selectiveKickGradientBits { step2 := some (.selectiveKick { maxGradientBits := 33 }) } = true := by
  selective_kick_gradient_bits_check
#guard !(selectiveKickGradientBits { step5 := some (.selectiveKick { maxGradientBits := 0 }) })
/-- error: submittedFullRunDesign is refused (Shor.OptIn.selectiveKickGradientBits): a selectiveKick's maxGradientBits must lie in 4..32 (default 32). -/
#guard_msgs in
example : selectiveKickGradientBits { step5 := some (.selectiveKick { maxGradientBits := 0 }) } = true := by
  selective_kick_gradient_bits_check

-- approx_ct_hybrid_check
#guard approxCTNeedsHybrid .hrsPPHybrid (some ct85)
example : approxCTNeedsHybrid .hrsPPHybrid (some ct85) = true := by approx_ct_hybrid_check
#guard approxCTNeedsHybrid .scratch none
example : approxCTNeedsHybrid .scratch none = true := by approx_ct_hybrid_check
#guard approxCTNeedsHybrid .scratch (HybridApproxCT.canon (some {}))
example : approxCTNeedsHybrid .scratch (HybridApproxCT.canon (some {})) = true := by approx_ct_hybrid_check
#guard !(approxCTNeedsHybrid .scratch (some ct85))
/-- error: submittedHybridApproxCT is refused (Shor.OptIn.approxCTNeedsHybrid): its cutoffs name the HRS-PP-hybrid's own transforms (Steps 1, 2, 5 and the comparator members), and this policy keeps the scratch comparator. Remove submittedHybridApproxCT, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : approxCTNeedsHybrid .scratch (some ct85) = true := by
  approx_ct_hybrid_check
#guard !(approxCTNeedsHybrid .scratch (some { wide := some 40 }))
/-- error: submittedHybridApproxCT is refused (Shor.OptIn.approxCTNeedsHybrid): its cutoffs name the HRS-PP-hybrid's own transforms (Steps 1, 2, 5 and the comparator members), and this policy keeps the scratch comparator. Remove submittedHybridApproxCT, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : approxCTNeedsHybrid .scratch (some { wide := some 40 }) = true := by
  approx_ct_hybrid_check
#guard !(approxCTNeedsHybrid .scratch (some { t2 := some (.leadingBit 12) }))
/-- error: submittedHybridApproxCT is refused (Shor.OptIn.approxCTNeedsHybrid): its cutoffs name the HRS-PP-hybrid's own transforms (Steps 1, 2, 5 and the comparator members), and this policy keeps the scratch comparator. Remove submittedHybridApproxCT, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : approxCTNeedsHybrid .scratch (some { t2 := some (.leadingBit 12) }) = true := by
  approx_ct_hybrid_check

-- approx_ct_stacked_check
#guard approxCTNotStacked .hrsPPHybrid (some { t1 := some (.truncated 85), t5 := some (.truncated 85) }) { data := some ⟨.catalytic, .approximate ceil25e5⟩ }
example : approxCTNotStacked .hrsPPHybrid (some { t1 := some (.truncated 85), t5 := some (.truncated 85) }) { data := some ⟨.catalytic, .approximate ceil25e5⟩ } = true := by approx_ct_stacked_check
#guard approxCTNotStacked .hrsPPHybrid (some { t2 := some (.truncated 85) }) { work := some ⟨.rossSelinger, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ }
example : approxCTNotStacked .hrsPPHybrid (some { t2 := some (.truncated 85) }) { work := some ⟨.rossSelinger, .approximate ceil25e5⟩, comparator := some ⟨.catalytic, .exact⟩ } = true := by approx_ct_stacked_check
#guard approxCTNotStacked .hrsPPHybrid (some ct85) { data := some ⟨.rossSelinger, .exact⟩, comparator := some ⟨.catalytic, .exact⟩ }
example : approxCTNotStacked .hrsPPHybrid (some ct85) { data := some ⟨.rossSelinger, .exact⟩, comparator := some ⟨.catalytic, .exact⟩ } = true := by approx_ct_stacked_check
#guard approxCTNotStacked .hrsPPHybrid (some { wide := some 40 }) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
example : approxCTNotStacked .hrsPPHybrid (some { wide := some 40 }) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by approx_ct_stacked_check
#guard approxCTNotStacked .hrsPPHybrid none { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
example : approxCTNotStacked .hrsPPHybrid none { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by approx_ct_stacked_check
#guard approxCTNotStacked .scratch (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
example : approxCTNotStacked .scratch (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by approx_ct_stacked_check
#guard !(approxCTNotStacked .hrsPPHybrid (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ })
/-- error: submittedHybridApproxCT is refused together with a QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so a catalytic or approximate QftChoice on the same family would build them twice. Drop that family's QftChoice (or make it Ross-Selinger exact), or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by
  approx_ct_stacked_check
#guard !(approxCTNotStacked .hrsPPHybrid (some ct85) { work := some ⟨.catalytic, .approximate ceil25e5⟩ })
/-- error: submittedHybridApproxCT is refused together with a QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so a catalytic or approximate QftChoice on the same family would build them twice. Drop that family's QftChoice (or make it Ross-Selinger exact), or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some ct85) { work := some ⟨.catalytic, .approximate ceil25e5⟩ } = true := by
  approx_ct_stacked_check
#guard !(approxCTNotStacked .hrsPPHybrid (some { t2 := some (.leadingBit 12) }) { data := some ⟨.catalytic, .exact⟩ })
/-- error: submittedHybridApproxCT is refused together with a QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so a catalytic or approximate QftChoice on the same family would build them twice. Drop that family's QftChoice (or make it Ross-Selinger exact), or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some { t2 := some (.leadingBit 12) }) { data := some ⟨.catalytic, .exact⟩ } = true := by
  approx_ct_stacked_check
#guard !(approxCTNotStacked .hrsPPHybrid (some { low := some 40 }) { comparator := some ⟨.catalytic, .exact⟩ })
/-- error: submittedHybridApproxCT is refused together with a QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so a catalytic or approximate QftChoice on the same family would build them twice. Drop that family's QftChoice (or make it Ross-Selinger exact), or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some { low := some 40 }) { comparator := some ⟨.catalytic, .exact⟩ } = true := by
  approx_ct_stacked_check

-- scaled_route_check
#guard scaledRouteNeedsCatalytic .inPlaceMultiply .reference
example : scaledRouteNeedsCatalytic .inPlaceMultiply .reference = true := by scaled_route_check
#guard scaledRouteNeedsCatalytic .extendedHalf { comparator := some ⟨.catalytic, .exact⟩ }
example : scaledRouteNeedsCatalytic .extendedHalf { comparator := some ⟨.catalytic, .exact⟩ } = true := by scaled_route_check
#guard scaledRouteNeedsCatalytic explicitRouteA { comparator := some ⟨.rossSelinger, .exact⟩ }
example : scaledRouteNeedsCatalytic explicitRouteA { comparator := some ⟨.rossSelinger, .exact⟩ } = true := by scaled_route_check
#guard !(scaledRouteNeedsCatalytic .leafY .reference)
/-- error: submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteNeedsCatalytic): it chooses how the comparator's a = -M transform is built under a catalytic `comparator` QFT family, and this design has none. Remove submittedScaledCatalyticRoute (route A is the default), or set the comparator family's backend to `.catalytic`. -/
#guard_msgs in
example : scaledRouteNeedsCatalytic .leafY .reference = true := by
  scaled_route_check
#guard !(scaledRouteNeedsCatalytic .partialProductKicks { comparator := some ⟨.rossSelinger, .exact⟩ })
/-- error: submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteNeedsCatalytic): it chooses how the comparator's a = -M transform is built under a catalytic `comparator` QFT family, and this design has none. Remove submittedScaledCatalyticRoute (route A is the default), or set the comparator family's backend to `.catalytic`. -/
#guard_msgs in
example : scaledRouteNeedsCatalytic .partialProductKicks { comparator := some ⟨.rossSelinger, .exact⟩ } = true := by
  scaled_route_check
#guard !(scaledRouteNeedsCatalytic .extendedHalf { data := some ⟨.catalytic, .exact⟩ })
/-- error: submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteNeedsCatalytic): it chooses how the comparator's a = -M transform is built under a catalytic `comparator` QFT family, and this design has none. Remove submittedScaledCatalyticRoute (route A is the default), or set the comparator family's backend to `.catalytic`. -/
#guard_msgs in
example : scaledRouteNeedsCatalytic .extendedHalf { data := some ⟨.catalytic, .exact⟩ } = true := by
  scaled_route_check

end Shor.ComparatorTests
