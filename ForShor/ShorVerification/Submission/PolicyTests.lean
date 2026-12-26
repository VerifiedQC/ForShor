import ForShor.ShorVerification.Submission.PolicyTemplate
import ForShor.ShorVerification.Submission.PolicyDecide
import ForShor.ShorVerification.Submission.PolicyMain
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel
import ForShor.ShorVerification.Submission.PTPLeafRule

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

/-! ### The retry at the full lookup budget

Only a registry comparison that ran out of budget can come out differently at a larger one. -/

#guard !retryCanHelp 0
#guard retryCanHelp 1
#guard retryCanHelp 308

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
-- a synthesis design carries the synthesis body: the global method under `synthesis`
#guard (attestFullRun { synthesis := some .mixedFallback } base).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{},"
     ++ "\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"mixed_fallback\"}},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
-- an unattestable selection adds nothing; `PolicyCheck.fullRun_attestable` refuses it at build time
#guard ((attestFullRun { step4 := some .selectiveKick } base).compress.splitOn "selective_kick").length == 2
#guard (attestFullRun { step4 := some .selectiveKick, step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩) } base).compress == base.compress
#guard (attestFullRun { exponentRotations := some .fallback } base).compress == base.compress
-- An exponent-only design carries its body beside the coherent readout, and nothing beside the
-- semiclassical one (the default argument, so every earlier shape above is unchanged)
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩ } base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"exponent\":"
     ++ "{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩ } base).compress == base.compress
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩ } base .semiclassical).compress == base.compress
-- the exponent family with another family is not exponent-only: no body on the semiclassical readout; beside the
-- coherent readout the wide body carries both families
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩ } base
  .semiclassical).compress == base.compress
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩ } base
  .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"data\":{\"backend\":\"catalytic\",\"target\":\"exact\"},"
     ++ "\"exponent\":{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
-- a body-serializable design is printed the same way on both readouts
#guard (attestFullRun { data := some ⟨.catalytic, .exact⟩ } base .coherent).compress
  == (attestFullRun { data := some ⟨.catalytic, .exact⟩ } base).compress
-- catalyticB2 beside a full-run design prints both selections (the full board's consumer reads both), and the
-- flag rule admits the pair on the balanced submitted build
#guard (PrimitiveSynthesis.attest .catalyticB2 .pp (attestFullRun { data := some ⟨.catalytic, .exact⟩ } base)).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"data\":"
     ++ "{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"},\"submitted_primitive\":{\"backend\":\"catalytic-b2\","
     ++ "\"schema\":\"forshor.primitive-selection/v1\",\"scope\":\"pp\"}}"
#guard (optInRefusal { data := some ⟨.catalytic, .exact⟩ } .catalyticB2 true true true false).isNone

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
#guard attestable { step1 := some .fallback }
#guard attestable { synthesis := some .direct }
#guard attestable { data := some ⟨.catalytic, .exact⟩, synthesis := some .fallback, step2 := some .rossSelinger }
#guard attestable { step4 := some .selectiveKick }
#guard attestable { step4 := some .selectiveKick, synthesis := some .fallback }
#guard !attestable { step1 := some .selectiveKick } && !attestable { step5 := some .selectiveKick }
#guard !attestable { step4 := some (.selectiveKick { maxGradientBits := 3 }) }
#guard !attestable { exponentRotations := some .mixedFallback }
#guard !attestable { multiplier := .splitCompare, synthesis := some .fallback }
#guard attestable { step2 := some (.catalytic ceil1e3) }
#guard attestable { step2 := some .rossSelinger }
#guard !attestable { multiplier := .splitCompare, step2 := some (.catalytic ceil1e3) }
#guard !attestable { multiplier := .quotientStream, data := some ⟨.catalytic, .exact⟩ }
#guard exclusive FullRunDesign.quotientExact .rossSelinger
#guard exclusive .reference .catalyticB2
-- both primitives are priced on the full board beside a full-run design: an expected T is ranked as one
#guard exclusive FullRunDesign.quotientExact .catalyticB2
#guard exclusive { data := some ⟨.catalytic, .exact⟩ } .catalyticB2
#guard exclusive .reference .adaptiveB3
#guard exclusive FullRunDesign.quotientExact .adaptiveB3
#guard exclusive { data := some ⟨.catalytic, .exact⟩ } .adaptiveB3
#guard FullRunDesign.qualified.all fun p => exclusive p.1 .adaptiveB3
#guard FullRunDesign.qualified.all fun p => exclusive p.1 .catalyticB2
#guard semiclassicalOnly .scratch FullRunDesign.quotientExact .semiclassical
#guard semiclassicalOnly .scratch .reference .coherent
#guard !semiclassicalOnly .scratch FullRunDesign.quotientExact .coherent
-- The exponent family alone, beside the coherent readout, passes both rules; beside the
-- semiclassical readout `attestableOn` is `attestable` and still refuses it
#guard attestableOn { exponent := some ⟨.rossSelinger, .exact⟩ } .coherent
#guard attestableOn { exponent := some ⟨.catalytic, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩ } .coherent
#guard semiclassicalOnly .scratch { exponent := some ⟨.catalytic, .exact⟩ } .coherent
#guard !attestableOn { exponent := some ⟨.rossSelinger, .exact⟩ } .semiclassical
#guard !attestableOn { exponent := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩ } .coherent
#guard !attestableOn { exponent := some ⟨.catalytic, .exact⟩, multiplier := .quotientStream } .coherent
#guard !attestableOn { exponent := some ⟨.catalytic, .exact⟩, exponentRotations := some .fallback } .coherent
#guard !semiclassicalOnly .scratch { data := some ⟨.catalytic, .exact⟩ } .coherent
#guard !semiclassicalOnly .scratch { exponent := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩ } .coherent
-- a methods-only design is priced beside the coherent readout with the HRS-PP-hybrid only
#guard FullRunDesign.methodsOnly { synthesis := some .fallback }
#guard FullRunDesign.methodsOnly { dataRotations := some .mixedFallback, step2 := some .direct, step5 := some .fallback }
#guard FullRunDesign.methodsOnly { comparatorRotations := some .fallback, workRotations := some .direct, step1 := some .fallback }
#guard semiclassicalOnly .hrsPPHybrid { synthesis := some .fallback } .coherent
#guard semiclassicalOnly .hrsPPHybrid { dataRotations := some .mixedFallback, step2 := some .direct, step5 := some .fallback } .coherent
#guard !semiclassicalOnly .scratch { synthesis := some .fallback } .coherent
#guard !semiclassicalOnly .scratch { dataRotations := some .fallback } .coherent
#guard !FullRunDesign.methodsOnly { data := some ⟨.catalytic, .exact⟩, synthesis := some .fallback }
#guard !FullRunDesign.methodsOnly { comparator := some ⟨.rossSelinger, .exact⟩, synthesis := some .fallback }
#guard !FullRunDesign.methodsOnly { step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩) }
#guard !FullRunDesign.methodsOnly { step2 := some (.selectiveKick {}) }
#guard !FullRunDesign.methodsOnly { exponent := some ⟨.rossSelinger, .exact⟩ }
#guard !FullRunDesign.methodsOnly { exponentRotations := some .fallback }
#guard FullRunDesign.methodsOnly { step4 := some .fallback } && FullRunDesign.methodsOnly { step4 := some .rossSelinger, synthesis := some .direct }
#guard !FullRunDesign.methodsOnly { step4 := some .selectiveKick } && !FullRunDesign.methodsOnly { step4 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩) }
#guard !FullRunDesign.methodsOnly { multiplier := .quotientStream, synthesis := some .fallback }
#guard !semiclassicalOnly .hrsPPHybrid { data := some ⟨.catalytic, .exact⟩, synthesis := some .fallback } .coherent
#guard !semiclassicalOnly .hrsPPHybrid { step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩) } .coherent
#guard !semiclassicalOnly .hrsPPHybrid { exponentRotations := some .fallback } .coherent
#guard semiclassicalOnly .hrsPPHybrid { step4 := some .fallback } .coherent
#guard !semiclassicalOnly .scratch { step4 := some .fallback } .coherent
#guard !semiclassicalOnly .hrsPPHybrid { step4 := some .selectiveKick } .coherent
#guard semiclassicalOnly .hrsPPHybrid { step4 := some .fallback } .semiclassical
#guard FullRunDesign.qualified.all fun p => !p.1.exponentOnly

example : attestable FullRunDesign.quotientExact = true := by full_run_attestable_check
example : exclusive .reference .catalyticB2 = true := by full_run_exclusive_check
example : semiclassicalOnly .scratch FullRunDesign.quotientExact .semiclassical = true := by
  full_run_semiclassical_check
example : attestableOn { exponent := some ⟨.catalytic, .exact⟩ } .coherent = true := by
  full_run_attestable_check
example : semiclassicalOnly .scratch { exponent := some ⟨.catalytic, .exact⟩ } .coherent = true := by
  full_run_semiclassical_check

/-- error: submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with catalytic phase-product steps, synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), or both, or a selective kick on Step 2 or Step 4 (maxGradientBits 4 to 32) beside synthesis methods, on the reference multiplier topology: remove the multiplier topology, or use a qualified profile. The exponent family and its rotation backend belong to the coherent readout, where the exponent register's inverse QFT is a site of the run: with `readout := .coherent` in submittedDesign they are declared on the reference multiplier topology. -/
#guard_msgs in
example : attestable { exponent := some ⟨.rossSelinger, .exact⟩ } = true := by
  full_run_attestable_check

-- The exponent family beside the semiclassical readout stays refused, with the same rule
/-- error: submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with catalytic phase-product steps, synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), or both, or a selective kick on Step 2 or Step 4 (maxGradientBits 4 to 32) beside synthesis methods, on the reference multiplier topology: remove the multiplier topology, or use a qualified profile. The exponent family and its rotation backend belong to the coherent readout, where the exponent register's inverse QFT is a site of the run: with `readout := .coherent` in submittedDesign they are declared on the reference multiplier topology. -/
#guard_msgs in
example : attestableOn { exponent := some ⟨.rossSelinger, .exact⟩ } .semiclassical = true := by
  full_run_attestable_check

-- Beside the coherent readout, the exponent family with another family is not exponent-only
/-- error: submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with catalytic phase-product steps, synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), or both, or a selective kick on Step 2 or Step 4 (maxGradientBits 4 to 32) beside synthesis methods, on the reference multiplier topology: remove the multiplier topology, or use a qualified profile. The exponent family and its rotation backend belong to the coherent readout, where the exponent register's inverse QFT is a site of the run: with `readout := .coherent` in submittedDesign they are declared on the reference multiplier topology. -/
#guard_msgs in
example : attestableOn { exponent := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩ } .coherent = true := by
  full_run_attestable_check

example : exclusive FullRunDesign.quotientExact .catalyticB2 = true := by full_run_exclusive_check

-- adaptiveB3 beside a full-run design is qualified: its expected T is ranked as an expected T
#guard exclusive FullRunDesign.quotientExact .adaptiveB3
example : exclusive FullRunDesign.quotientExact .adaptiveB3 = true := by
  full_run_exclusive_check

/-- error: submittedFullRunDesign is refused: a full run is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign. On the coherent readout a design on the reference multiplier topology is offered when it chooses synthesis methods, or sets the exponent QFT family or its rotation backend (beside the other QFT families, catalytic phase-product steps and synthesis methods); a selective kick is not offered. -/
#guard_msgs in
example : semiclassicalOnly .scratch FullRunDesign.quotientExact .coherent = true := by
  full_run_semiclassical_check
/-- error: submittedFullRunDesign is refused: a full run is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign. On the coherent readout a design on the reference multiplier topology is offered when it chooses synthesis methods, or sets the exponent QFT family or its rotation backend (beside the other QFT families, catalytic phase-product steps and synthesis methods); a selective kick is not offered. -/
#guard_msgs in
example : semiclassicalOnly .scratch { data := some ⟨.catalytic, .exact⟩ } .coherent = true := by
  full_run_semiclassical_check

example : semiclassicalOnly .hrsPPHybrid { synthesis := some .fallback } .coherent = true := by decide +kernel
example : semiclassicalOnly .hrsPPHybrid { dataRotations := some .mixedFallback, step5 := some .fallback } .coherent = true := by
  decide +kernel
example : semiclassicalOnly .scratch { synthesis := some .fallback } .coherent = false := by decide +kernel
example : semiclassicalOnly .hrsPPHybrid { data := some ⟨.catalytic, .exact⟩ } .coherent = false := by decide +kernel
example : semiclassicalOnly .hrsPPHybrid { step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩) } .coherent = false := by
  decide +kernel
example : semiclassicalOnly .hrsPPHybrid { exponentRotations := some .fallback } .coherent = false := by decide +kernel
example : semiclassicalOnly .hrsPPHybrid { step4 := some .fallback } .coherent = true := by decide +kernel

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
  attestableOn d r && exclusive d p && semiclassicalOnly c d r && comparatorScratchFamily c d &&
    comparatorFamilyNeedsHybrid c d && comparatorFamilyExact c d && comparatorMultiplier c d &&
    comparatorNegation c n && comparatorExclusive c p && comparatorSelectiveKick c d &&
    selectiveKickSteps d && selectiveKickGradientBits d && approxCTNeedsHybrid c a &&
    approxCTNotStacked c a d && scaledRouteNeedsCatalytic rt d &&
    comparatorCatalyticStep c d && catalyticStepPrimitive d p && primitiveGlobalSynthesis d p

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
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .adaptiveB3 .reference
-- Every offered hybrid design passes with either priced primitive: the rules treat them alike
#guard offeredHybridMenu.all fun (a, rt, r, d) => allRules .hrsPPHybrid a rt r .oneQubit .catalyticB2 d
#guard offeredHybridMenu.all fun (a, rt, r, d) => allRules .hrsPPHybrid a rt r .oneQubit .adaptiveB3 d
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
-- both primitives are accepted with the hybrid; an expected T is ranked as an expected T
#guard comparatorExclusive .hrsPPHybrid .catalyticB2
example : comparatorExclusive .hrsPPHybrid .catalyticB2 = true := by comparator_exclusive_check
#guard comparatorExclusive .hrsPPHybrid .adaptiveB3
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
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): the hybrid route takes a synthesis method (rossSelinger, direct, fallback or mixedFallback) on Step 2 and Step 4, and selectiveKick is not one of them. Use a synthesis method on step2 or step4, or remove selectiveKick from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorSelectiveKick .hrsPPHybrid { step4 := some .selectiveKick } = true := by
  comparator_selective_kick_check
#guard !(comparatorSelectiveKick .hrsPPHybrid FullRunDesign.splitStep2FallbackStep4Kicks)
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): the hybrid route takes a synthesis method (rossSelinger, direct, fallback or mixedFallback) on Step 2 and Step 4, and selectiveKick is not one of them. Use a synthesis method on step2 or step4, or remove selectiveKick from submittedFullRunDesign. -/
#guard_msgs in
example : comparatorSelectiveKick .hrsPPHybrid FullRunDesign.splitStep2FallbackStep4Kicks = true := by
  comparator_selective_kick_check
#guard !(comparatorSelectiveKick .hrsPPHybrid { step2 := some (.selectiveKick { maxGradientBits := 8 }) })
/-- error: submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): the hybrid route takes a synthesis method (rossSelinger, direct, fallback or mixedFallback) on Step 2 and Step 4, and selectiveKick is not one of them. Use a synthesis method on step2 or step4, or remove selectiveKick from submittedFullRunDesign. -/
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
/-- error: submittedHybridApproxCT is refused together with an approximate QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so an approximate QftChoice on the same family would build them twice. Use an exact QftChoice on that family (Ross-Selinger or catalytic), or drop its approximate choice or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some ct85) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by
  approx_ct_stacked_check
#guard !(approxCTNotStacked .hrsPPHybrid (some ct85) { work := some ⟨.catalytic, .approximate ceil25e5⟩ })
/-- error: submittedHybridApproxCT is refused together with an approximate QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so an approximate QftChoice on the same family would build them twice. Use an exact QftChoice on that family (Ross-Selinger or catalytic), or drop its approximate choice or its cutoffs; across families the two combine. -/
#guard_msgs in
example : approxCTNotStacked .hrsPPHybrid (some ct85) { work := some ⟨.catalytic, .approximate ceil25e5⟩ } = true := by
  approx_ct_stacked_check
#guard (approxCTNotStacked .hrsPPHybrid (some { t2 := some (.leadingBit 12) }) { data := some ⟨.catalytic, .exact⟩ })
example : approxCTNotStacked .hrsPPHybrid (some { t2 := some (.leadingBit 12) }) { data := some ⟨.catalytic, .exact⟩ } = true := by
  approx_ct_stacked_check
#guard (approxCTNotStacked .hrsPPHybrid (some { low := some 40 }) { comparator := some ⟨.catalytic, .exact⟩ })
example : approxCTNotStacked .hrsPPHybrid (some { low := some 40 }) { comparator := some ⟨.catalytic, .exact⟩ } = true := by
  approx_ct_stacked_check
-- the slot's cut wins: an exact choice (Ross-Selinger or catalytic) beside a cut on the same family is accepted, an
-- approximate one (catalytic or not) is refused
#guard approxCTNotStacked .hrsPPHybrid (some ct85) { work := some ⟨.catalytic, .exact⟩, data := some ⟨.catalytic, .exact⟩, comparator := some ⟨.rossSelinger, .exact⟩ }
#guard !approxCTNotStacked .hrsPPHybrid (some { low := some 40 }) { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ }
#guard !approxCTNotStacked .hrsPPHybrid (some { t2 := some (.leadingBit 12) }) { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
example (c : ComparatorChoice) (a : Option HybridApproxCT) (d : FullRunDesign)
    (h : (c == .scratch || a.all fun a =>
      (!a.cutsWork || leavesFamily d.work) && (!a.cutsData || leavesFamily d.data) &&
        (!a.cutsComparator || leavesFamily d.comparator)) = true) :=
  approxCTNotStacked_of_legacy c a d h
-- the driver's own rule still reads `leavesFamily`
#guard !aqftNotStacked (some { work := .directCT 4 }) { work := some ⟨.catalytic, .exact⟩ } none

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

-- scaled_route_on_check: the `On` twin (the checks above keep pinning the earlier rule)
-- beside the HRS-PP-hybrid every route is named, whether or not the `comparator` family is catalytic
#guard scaledRouteOn .hrsPPHybrid .leafY .reference && scaledRouteOn .hrsPPHybrid .extendedHalf .reference
  && scaledRouteOn .hrsPPHybrid .partialProductKicks { comparator := some ⟨.rossSelinger, .exact⟩ }
  && scaledRouteOn .hrsPPHybrid .extendedHalf { data := some ⟨.catalytic, .exact⟩ }
example : scaledRouteOn .hrsPPHybrid .leafY .reference = true := by scaled_route_on_check
-- the default route and the earlier rule's accepted triples are accepted for both comparators
#guard scaledRouteOn .scratch .inPlaceMultiply .reference && scaledRouteOn .hrsPPHybrid .inPlaceMultiply .reference
#guard scaledRouteOn .scratch .extendedHalf { comparator := some ⟨.catalytic, .exact⟩ }
example (c : ComparatorChoice) (r : ScaledCatalyticRoute) (d : FullRunDesign) (h : scaledRouteNeedsCatalytic r d = true) :=
  scaledRouteOn_of_legacy c r d h
example (r : ScaledCatalyticRoute) (d : FullRunDesign) := scaledRouteOn_scratch r d
-- with the scratch comparator a non-default route names nothing
#guard !scaledRouteOn .scratch .leafY .reference && !scaledRouteOn .scratch .partialProductKicks { data := some ⟨.catalytic, .exact⟩ }
/-- error: submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteOn): it chooses how the HRS-PP-hybrid comparator's a = -M transform is built, and this policy keeps the scratch comparator, whose transform is the `scratch` family's. Remove submittedScaledCatalyticRoute (route A is the default), or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : scaledRouteOn .scratch .leafY .reference = true := by scaled_route_on_check

/-- Every build-time rule `PolicyCheck` decides, with the widened route rule. -/
def allRulesOn (c : ComparatorChoice) (a : Option HybridApproxCT) (rt : ScaledCatalyticRoute)
    (r : SubmissionReadout) (n : NegationMethod) (p : PrimitiveSynthesis) (d : FullRunDesign) : Bool :=
  attestableOn d r && exclusive d p && semiclassicalOnly c d r && comparatorScratchFamily c d &&
    comparatorFamilyNeedsHybrid c d && comparatorFamilyExactOn c rt d && comparatorMultiplier c d &&
    comparatorNegation c n && comparatorExclusive c p && comparatorSelectiveKick c d &&
    selectiveKickSteps d && selectiveKickGradientBits d && approxCTNeedsHybrid c a &&
    approxCTNotStacked c a d && scaledRouteOn c rt d &&
    comparatorCatalyticStep c d && catalyticStepPrimitive d p && primitiveGlobalSynthesis d p
-- route B with a non-catalytic hybrid comparator is accepted; with the scratch comparator it is refused
#guard allRulesOn .hrsPPHybrid none .leafY .semiclassical .oneQubit .rossSelinger .reference
#guard allRulesOn .hrsPPHybrid none .extendedHalf .semiclassical .oneQubit .rossSelinger { comparator := some ⟨.rossSelinger, .exact⟩ }
#guard !allRulesOn .scratch none .leafY .semiclassical .oneQubit .rossSelinger .reference
#guard !allRules .hrsPPHybrid none .leafY .semiclassical .oneQubit .rossSelinger .reference
-- comparatorFamilyExactOn: an approximate comparator-family choice on route A (the default, or an explicit route A)
-- is accepted, with either target backend; on routes B it stays refused; exact choices are accepted on every route
#guard comparatorFamilyExactOn .hrsPPHybrid .inPlaceMultiply { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
#guard comparatorFamilyExactOn .hrsPPHybrid explicitRouteA { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ }
#guard !comparatorFamilyExactOn .hrsPPHybrid .leafY { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
#guard !comparatorFamilyExactOn .hrsPPHybrid .extendedHalf { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ }
#guard !comparatorFamilyExactOn .hrsPPHybrid .partialProductKicks { comparator := some ⟨.catalytic, .approximate ceil25e5⟩ }
#guard comparatorFamilyExactOn .hrsPPHybrid .leafY { comparator := some ⟨.catalytic, .exact⟩ }
#guard comparatorFamilyExactOn .scratch .leafY .reference
example : comparatorFamilyExactOn .hrsPPHybrid .inPlaceMultiply { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by
  comparator_family_exact_on_check
example (c : ComparatorChoice) (r : ScaledCatalyticRoute) (d : FullRunDesign) (h : comparatorFamilyExact c d = true) :=
  comparatorFamilyExactOn_of_legacy c r d h
example (c : ComparatorChoice) (d : FullRunDesign) := comparatorFamilyExactOn_routeA c d
/-- error: submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyExactOn): beside a catalytic route B-Y, B-ext or B-pp the comparator's a = -M transform is built from the `comparator` QFT family, which is exact only, so a QftChoice on that family needs `target := .exact` there. Use `target := .exact` on the comparator family, or keep route A (the default), and approximate the a = 1 members with submittedHybridApproxCT's cutoffs wide, carry, accum and low. -/
#guard_msgs in
example : comparatorFamilyExactOn .hrsPPHybrid .leafY { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } = true := by
  comparator_family_exact_on_check
#guard allRulesOn .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
#guard !allRulesOn .hrsPPHybrid none .leafY .semiclassical .oneQubit .rossSelinger { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
#guard !allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ }
-- on the earlier routes `allRulesOn` is `allRules`
#guard offeredHybridMenu.all fun (a, rt, r, d) => allRulesOn .hrsPPHybrid a rt r .oneQubit .rossSelinger d == allRules .hrsPPHybrid a rt r .oneQubit .rossSelinger d


/-! ### The hybrid's Step 3 (`submittedHybridStep3`, opt-in)

Absent and `.borrowedHelper` are the same value and print nothing (the hybrid as built); `.flagCarry`
is read, printed as `submitted_hybrid_step3`, and refused with the scratch comparator by its own rule.
Every offered hybrid design gains a `flagCarry` twin that passes every rule. -/

def explicitBorrowed : HybridStep3 := .borrowedHelper
def flagDecl : HybridStep3 := .flagCarry

private def omittedS3 : HybridStep3 := by_elab
  resolveOptional ``Shor.HybridStep3 ``Shor.HybridStep3.borrowedHelper `Shor.ComparatorTests.absent

private def explicitS3 : HybridStep3 := by_elab
  resolveOptional ``Shor.HybridStep3 ``Shor.HybridStep3.borrowedHelper `Shor.ComparatorTests.explicitBorrowed

private def flagS3 : HybridStep3 := by_elab
  resolveOptional ``Shor.HybridStep3 ``Shor.HybridStep3.borrowedHelper `Shor.ComparatorTests.flagDecl

example : omittedS3 = explicitS3 := rfl
example : omittedS3 = .borrowedHelper := rfl
example : flagS3 = .flagCarry := rfl
example : PolicySubmission.resolvedHybridStep3 = .borrowedHelper := rfl

/-- error: optional declaration 'Shor.ComparatorTests.wrongType' must have type Shor.HybridStep3 -/
#guard_msgs in
example : HybridStep3 := by_elab
  resolveOptional ``Shor.HybridStep3 ``Shor.HybridStep3.borrowedHelper `Shor.ComparatorTests.wrongType

theorem attest_borrowedHelper (out : Lean.Json) : HybridStep3.attest .borrowedHelper out = out := rfl

#guard (HybridStep3.attest omittedS3 (ScaledCatalyticRoute.attest explicitR (HybridApproxCT.attest emptyDeclCT
    (ComparatorChoice.attest scratchC base)))).compress == base.compress
#guard (HybridStep3.attest .flagCarry base).compress
  == "{\"schema\":\"base\",\"submitted_hybrid_step3\":\"flag_carry\"}"

-- step3_hybrid_check
#guard step3NeedsHybrid .hrsPPHybrid .flagCarry
example : step3NeedsHybrid .hrsPPHybrid .flagCarry = true := by step3_hybrid_check
#guard step3NeedsHybrid .hrsPPHybrid .borrowedHelper
example : step3NeedsHybrid .hrsPPHybrid .borrowedHelper = true := by step3_hybrid_check
#guard step3NeedsHybrid .scratch omittedS3
example : step3NeedsHybrid .scratch omittedS3 = true := by step3_hybrid_check
#guard !(step3NeedsHybrid .scratch .flagCarry)
/-- error: submittedHybridStep3 := .flagCarry is refused (Shor.OptIn.step3NeedsHybrid): the flag-carry Step 3 is a Step 3 of the HRS-PP-hybrid comparator, and this policy keeps the scratch comparator. Remove submittedHybridStep3, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : step3NeedsHybrid .scratch .flagCarry = true := by
  step3_hybrid_check
#guard !(step3NeedsHybrid omittedC flagS3)
/-- error: submittedHybridStep3 := .flagCarry is refused (Shor.OptIn.step3NeedsHybrid): the flag-carry Step 3 is a Step 3 of the HRS-PP-hybrid comparator, and this policy keeps the scratch comparator. Remove submittedHybridStep3, or select submittedComparator := .hrsPPHybrid. -/
#guard_msgs in
example : step3NeedsHybrid omittedC flagS3 = true := by
  step3_hybrid_check

-- the flag-carry twin of every offered hybrid design passes every rule (88 = 44 + 44 accepted)
#guard offeredHybridMenu.all fun (a, rt, r, d) =>
  allRules .hrsPPHybrid a rt r .oneQubit .rossSelinger d && step3NeedsHybrid .hrsPPHybrid .flagCarry
-- the declaration changes no other rule's answer
#guard [comparatorScratchFamily .scratch .reference, comparatorFamilyNeedsHybrid .scratch .reference].all id

end Shor.ComparatorTests

/-! ## The exponent QFT family beside the coherent readout

On the coherent readout the exponent register's inverse QFT is a QFT site of the run, for the
reference multiplier and for the HRS-PP-hybrid alike, so a design that sets the `exponent` family
and nothing else is accepted there (`attestableOn`, `semiclassicalOnly`), and its body is printed
(`FullRunDesign.coherentBody?`). The theorems state the judgment of the relaxed rule: what it opens
(exactly the exponent-only designs, on the coherent readout), what it leaves as it was (every design
without the exponent family, on either readout; every design on the semiclassical readout, where the
exponent family stays refused), and that no comparator rule refuses an exponent-only design, so with
the hybrid it is decided by the readout rules alone. -/

namespace Shor.ExponentCoherentTests

open Shor.OptIn

private theorem beq_hyb_hyb : (ComparatorChoice.hrsPPHybrid == ComparatorChoice.hrsPPHybrid) = true := rfl
private theorem beq_scr_hyb : (ComparatorChoice.scratch == ComparatorChoice.hrsPPHybrid) = false := rfl
private theorem beq_coh_sc : (SubmissionReadout.coherent == SubmissionReadout.semiclassical) = false := rfl
private theorem beq_sc_coh : (SubmissionReadout.semiclassical == SubmissionReadout.coherent) = false := rfl
private theorem beq_coh_coh : (SubmissionReadout.coherent == SubmissionReadout.coherent) = true := rfl
private theorem beq_routeA : (ScaledCatalyticRoute.inPlaceMultiply == ScaledCatalyticRoute.inPlaceMultiply) = true := rfl
private theorem beq_rs : (PrimitiveSynthesis.rossSelinger == PrimitiveSynthesis.rossSelinger) = true := rfl

/-- A design without the exponent family is not exponent-only. -/
theorem exponentOnly_of_exponent_none {d : FullRunDesign} (h : d.exponent = none) :
    d.exponentOnly = false := by
  simp [FullRunDesign.exponentOnly, h]

/-- Back-compatibility: without the exponent family, `attestableOn` is the old `attestable` on both readouts. -/
theorem attestableOn_of_exponent_none {d : FullRunDesign} (h : d.exponent = none) (r : SubmissionReadout) :
    attestableOn d r = attestable d := by
  simp [attestableOn, exponentOnly_of_exponent_none h]

/-- Back-compatibility: with the scratch comparator and without the exponent family,
`semiclassicalOnly` is the old rule on both readouts. -/
theorem semiclassicalOnly_of_exponent_none {d : FullRunDesign} (h : d.exponent = none) (r : SubmissionReadout) :
    semiclassicalOnly .scratch d r = (d == .reference || r == .semiclassical) := by
  simp [semiclassicalOnly, exponentOnly_of_exponent_none h, beq_scr_hyb]

/-- The semiclassical readout is unchanged for every design: there the exponent family stays refused
(`R:exponent-measured`), exactly as before. -/
theorem attestableOn_semiclassical (d : FullRunDesign) : attestableOn d .semiclassical = attestable d := by
  simp [attestableOn, beq_sc_coh]

/-- What the coherent-readout exponent family opens: an exponent-only design passes both readout rules beside the coherent readout. -/
theorem coherent_of_exponentOnly {d : FullRunDesign} (h : d.exponentOnly = true) (c : ComparatorChoice) :
    attestableOn d .coherent = true ∧ semiclassicalOnly c d .coherent = true := by
  simp [attestableOn, semiclassicalOnly, h, beq_coh_coh]

/-- And nothing else, with the scratch comparator: beside the coherent readout, a design the readout
rule passes is the reference design or exponent-only. -/
theorem coherent_only_exponentOnly {d : FullRunDesign} (h : semiclassicalOnly .scratch d .coherent = true) :
    (d == .reference || d.exponentOnly) = true := by
  simpa [semiclassicalOnly, beq_coh_sc, beq_scr_hyb] using h

/-- With the HRS-PP-hybrid, beside the coherent readout the rule also passes the methods-only designs. -/
theorem coherent_methodsOnly_hybrid {d : FullRunDesign} (h : d.methodsOnly = true) :
    semiclassicalOnly .hrsPPHybrid d .coherent = true := by
  simp [semiclassicalOnly, h, beq_coh_coh, beq_hyb_hyb]

/-- And nothing else: with the hybrid beside the coherent readout, a design the readout rule passes is
the reference design, exponent-only or methods-only. -/
theorem coherent_only_hybrid {d : FullRunDesign} (h : semiclassicalOnly .hrsPPHybrid d .coherent = true) :
    (d == .reference || d.exponentOnly || d.methodsOnly) = true := by
  simpa [semiclassicalOnly, beq_coh_sc, beq_coh_coh, beq_hyb_hyb] using h

/-- An exponent-only design sets no other field. -/
theorem fields_of_exponentOnly {d : FullRunDesign} (h : d.exponentOnly = true) :
    (d.multiplier == .reference) = true ∧ d.data = none ∧ d.work = none ∧ d.scratch = none ∧
      d.comparator = none ∧ d.dataRotations = none ∧ d.workRotations = none ∧
      d.scratchRotations = none ∧ d.exponentRotations = none ∧ d.step1 = none ∧ d.step2 = none ∧
      d.step4 = none ∧ d.step5 = none ∧ d.comparatorRotations = none := by
  simp only [FullRunDesign.exponentOnly, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  tauto

/-- No comparator rule refuses an exponent-only design, whichever comparator and cutoffs are declared
(route A, the RS primitive): with the hybrid the design is decided by the readout rules alone. -/
theorem comparatorRules_of_exponentOnly {d : FullRunDesign} (h : d.exponentOnly = true)
    (c : ComparatorChoice) (a : Option HybridApproxCT) :
    comparatorScratchFamily c d = true ∧ comparatorFamilyNeedsHybrid c d = true ∧
      comparatorFamilyExact c d = true ∧ comparatorMultiplier c d = true ∧
      comparatorSelectiveKick c d = true ∧ selectiveKickSteps d = true ∧
      selectiveKickGradientBits d = true ∧ scaledRouteNeedsCatalytic .inPlaceMultiply d = true ∧
      approxCTNotStacked c a d = true ∧ exclusive d .rossSelinger = true := by
  obtain ⟨hm, hd, hw, hs, hc, _, _, hsr, _, h1, h2, h4, h5, hcr⟩ := fields_of_exponentOnly h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [comparatorScratchFamily, comparatorFamilyNeedsHybrid, comparatorFamilyExact,
      comparatorMultiplier, comparatorSelectiveKick, selectiveKickSteps, selectiveKickGradientBits,
      scaledRouteNeedsCatalytic, approxCTNotStacked, exactTarget, exclusive,
      PhaseBackend.isSelectiveKick, PhaseBackend.kickBitsOffered, hm, hd, hw, hs, hc, hsr, h1, h2,
      h4, h5, hcr, beq_routeA]

#assert_axioms _root_.Shor.ExponentCoherentTests.exponentOnly_of_exponent_none
#assert_axioms _root_.Shor.ExponentCoherentTests.attestableOn_of_exponent_none
#assert_axioms _root_.Shor.ExponentCoherentTests.semiclassicalOnly_of_exponent_none
#assert_axioms _root_.Shor.ExponentCoherentTests.attestableOn_semiclassical
#assert_axioms _root_.Shor.ExponentCoherentTests.coherent_of_exponentOnly
#assert_axioms _root_.Shor.ExponentCoherentTests.coherent_only_exponentOnly
#assert_axioms _root_.Shor.ExponentCoherentTests.coherent_methodsOnly_hybrid
#assert_axioms _root_.Shor.ExponentCoherentTests.coherent_only_hybrid
#assert_axioms _root_.Shor.ExponentCoherentTests.fields_of_exponentOnly
#assert_axioms _root_.Shor.ExponentCoherentTests.comparatorRules_of_exponentOnly

/-- The offered coherent-readout exponent menu: each exponent QftChoice corner (rs/cat × exact/approximate) beside the
coherent readout, for the reference multiplier (scratch comparator) and for the hybrid (exact CT and a
cut CT, across families: the exponent family is never cut). -/
def exponentChoices : List QftChoice :=
  [⟨.rossSelinger, .exact⟩, ⟨.rossSelinger, .approximate Shor.ComparatorTests.ceil25e5⟩,
   ⟨.catalytic, .exact⟩, ⟨.catalytic, .approximate Shor.ComparatorTests.ceil25e5⟩]

#guard exponentChoices.all fun q => ({ exponent := some q } : FullRunDesign).exponentOnly
#guard exponentChoices.all fun q =>
  Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .coherent .oneQubit .rossSelinger { exponent := some q }
#guard exponentChoices.all fun q =>
  Shor.ComparatorTests.allRules .hrsPPHybrid none .inPlaceMultiply .coherent .oneQubit .rossSelinger { exponent := some q }
#guard exponentChoices.all fun q =>
  Shor.ComparatorTests.allRules .hrsPPHybrid (HybridApproxCT.canon (some Shor.ComparatorTests.ct85)) .inPlaceMultiply
    .coherent .oneQubit .rossSelinger { exponent := some q }
-- the guards can fail: beside the semiclassical readout every corner is refused (R:exponent-measured), with
-- either comparator; beside the coherent readout, another family, a topology, a rotation backend or
-- either priced primitive is accepted beside the coherent exponent family (pinned below)
#guard exponentChoices.all fun q =>
  !Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { exponent := some q }
#guard exponentChoices.all fun q =>
  !Shor.ComparatorTests.allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { exponent := some q }
#guard !Shor.ComparatorTests.allRules .hrsPPHybrid none .inPlaceMultiply .coherent .oneQubit .rossSelinger
  { exponent := some ⟨.catalytic, .exact⟩, comparator := some ⟨.catalytic, .exact⟩ }
#guard !Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .coherent .oneQubit .rossSelinger
  { exponent := some ⟨.catalytic, .exact⟩, multiplier := .quotientStream }
#guard !Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .coherent .oneQubit .rossSelinger
  { exponent := some ⟨.catalytic, .exact⟩, exponentRotations := some .fallback }
#guard Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .coherent .oneQubit .adaptiveB3
  { exponent := some ⟨.catalytic, .exact⟩ }
#guard Shor.ComparatorTests.allRules .scratch none .inPlaceMultiply .coherent .oneQubit .catalyticB2
  { exponent := some ⟨.catalytic, .exact⟩ }
#guard !Shor.ComparatorTests.allRules .hrsPPHybrid none .leafY .coherent .oneQubit .rossSelinger
  { exponent := some ⟨.catalytic, .exact⟩ }
-- the 44 offered hybrid designs are still accepted (none sets the exponent family)
#guard Shor.ComparatorTests.offeredHybridMenu.all fun (_, _, _, d) => d.exponent.isNone

end Shor.ExponentCoherentTests
/-! ## The fallback backends

A QFT family's rotations may take `fallback` (`dataRotations`, `workRotations`, `scratchRotations`,
`comparatorRotations`), on the reference topology and beside the semiclassical readout. The pins below
were written as predictions before the build:
`allRulesW18` is every build-time rule `PolicyCheck` decides, the three new ones included, and each
refused row is pinned to the exact rules that refuse it. -/

namespace Shor.FallbackTests

open Shor.OptIn
open Shor.ComparatorTests (allRules ceil25e5 ct85 offeredHybridMenu)

def allRulesW18 (c : ComparatorChoice) (a : Option HybridApproxCT) (r : SubmissionReadout)
    (d : FullRunDesign) : Bool :=
  allRules c a .inPlaceMultiply r .oneQubit .rossSelinger d && fallbackExponent d && fallbackNotCatalytic d &&
    comparatorStep4Method c d

/-- The names of the rules that refuse `d` (beside comparator `c`, approximate CT `a`, readout `r`). -/
def refusedBy (c : ComparatorChoice) (a : Option HybridApproxCT) (r : SubmissionReadout) (d : FullRunDesign) :
    List String :=
  ([("R:attestable", attestable d), ("R:semiclassical", semiclassicalOnly c d r),
    ("R:cmp-scratch-family", comparatorScratchFamily c d),
    ("R:cmp-family-without-hybrid", comparatorFamilyNeedsHybrid c d),
    ("R:cmp-multiplier", comparatorMultiplier c d),
    ("R:cmp-approx-ct-without-hybrid", approxCTNeedsHybrid c a),
    ("R:fallback-exponent", fallbackExponent d),
    ("R:fallback-catalytic", fallbackNotCatalytic d),
    ("R:cmp-step4-method", comparatorStep4Method c d)].filter fun p => !p.2).map Prod.fst

private def rsApx : QftChoice := ⟨.rossSelinger, .approximate ceil25e5⟩
private def catApx : QftChoice := ⟨.catalytic, .approximate ceil25e5⟩
private def rsExact : QftChoice := ⟨.rossSelinger, .exact⟩
private def t15 : Option HybridApproxCT := HybridApproxCT.canon (some { t1 := some (.truncated 85), t5 := some (.truncated 85) })

def f1 : FullRunDesign := { dataRotations := some .fallback }
def f2 : FullRunDesign := { workRotations := some .fallback }
def f3 : FullRunDesign := { scratchRotations := some .fallback }
def f4 : FullRunDesign := { comparatorRotations := some .fallback }
def f5 : FullRunDesign := { exponentRotations := some .fallback }
def f6 : FullRunDesign := { data := some rsApx, dataRotations := some .fallback }
def f7 : FullRunDesign := { data := some catApx, dataRotations := some .fallback }
def f8 : FullRunDesign := { comparator := some ⟨.catalytic, .exact⟩, comparatorRotations := some .fallback }
def f9 : FullRunDesign := { step2 := some .fallback }
def f10 : FullRunDesign := { step1 := some .fallback }
def f11 : FullRunDesign := { dataRotations := some .rossSelinger }
def f12 : FullRunDesign := { data := some rsExact, work := some rsApx, dataRotations := some .fallback,
                             workRotations := some .fallback, scratchRotations := some .fallback }
def f13 : FullRunDesign := { multiplier := .quotientStream, dataRotations := some .fallback }

-- the seventeen fallback cases, scratch comparator then hybrid
#guard refusedBy .scratch none .semiclassical f1 == [] && refusedBy .hrsPPHybrid none .semiclassical f1 == []
#guard refusedBy .scratch none .semiclassical f2 == [] && refusedBy .hrsPPHybrid none .semiclassical f2 == []
#guard refusedBy .scratch none .semiclassical f3 == []
#guard refusedBy .hrsPPHybrid none .semiclassical f3 == ["R:cmp-scratch-family"]
#guard refusedBy .scratch none .semiclassical f4 == ["R:cmp-family-without-hybrid"]
#guard refusedBy .hrsPPHybrid none .semiclassical f4 == []
#guard refusedBy .scratch none .semiclassical f5 == ["R:attestable", "R:fallback-exponent"]
#guard refusedBy .hrsPPHybrid none .semiclassical f5 == ["R:attestable", "R:fallback-exponent"]
#guard refusedBy .scratch none .semiclassical f6 == [] && refusedBy .hrsPPHybrid none .semiclassical f6 == []
#guard refusedBy .scratch none .semiclassical f7 == ["R:fallback-catalytic"]
#guard refusedBy .hrsPPHybrid none .semiclassical f7 == ["R:fallback-catalytic"]
#guard refusedBy .scratch none .semiclassical f8 == ["R:cmp-family-without-hybrid", "R:fallback-catalytic"]
#guard refusedBy .hrsPPHybrid none .semiclassical f8 == ["R:fallback-catalytic"]
-- a step's synthesis method is priced on that step's phase products: the reference multiplier's, or
-- beside the hybrid the hybrid's own
#guard refusedBy .scratch none .semiclassical f9 == []
#guard refusedBy .hrsPPHybrid none .semiclassical f9 == []
#guard refusedBy .scratch none .semiclassical f10 == []
#guard refusedBy .hrsPPHybrid none .semiclassical f10 == []
-- an explicit Ross-Selinger method is serialized (an override under a global method)
#guard refusedBy .scratch none .semiclassical f11 == []
#guard refusedBy .hrsPPHybrid none .semiclassical f11 == []
#guard refusedBy .scratch none .semiclassical f12 == []
#guard refusedBy .hrsPPHybrid none .semiclassical f12 == ["R:cmp-scratch-family"]
#guard refusedBy .scratch none .semiclassical f13 == ["R:attestable"]
#guard refusedBy .hrsPPHybrid none .semiclassical f13 == ["R:attestable", "R:cmp-multiplier"]
#guard refusedBy .scratch none .semiclassical FullRunDesign.quotientFallbackDataCatalyticWork == []
#guard refusedBy .hrsPPHybrid none .semiclassical FullRunDesign.quotientFallbackDataCatalyticWork == ["R:cmp-multiplier"]
#guard refusedBy .scratch none .semiclassical FullRunDesign.quotientStep2Fallback == []
#guard refusedBy .hrsPPHybrid none .semiclassical FullRunDesign.quotientStep2Fallback == ["R:cmp-multiplier"]
#guard refusedBy .scratch t15 .semiclassical f2 == ["R:cmp-approx-ct-without-hybrid"]
#guard refusedBy .hrsPPHybrid t15 .semiclassical f2 == []
-- beside the coherent readout a methods-only design is refused with the scratch comparator and
-- accepted with the hybrid; a design with a QFT family, a Step 4 method or exponent rotations stays refused
#guard refusedBy .scratch none .coherent f1 == ["R:semiclassical"]
#guard refusedBy .hrsPPHybrid none .coherent f2 == []
#guard refusedBy .hrsPPHybrid none .coherent f10 == []
#guard refusedBy .hrsPPHybrid none .coherent f9 == []
#guard refusedBy .hrsPPHybrid none .coherent f6 == ["R:semiclassical"]
#guard refusedBy .hrsPPHybrid none .coherent f1 == []

-- `refusedBy` names every rule `allRulesW18` checks that can bite here, so the two agree on all seventeen cases
#guard [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13].all fun d =>
  [ComparatorChoice.scratch, .hrsPPHybrid].all fun c =>
    allRulesW18 c none .semiclassical d == (refusedBy c none .semiclassical d).isEmpty

-- nothing accepted before is refused: the defaults, every qualified profile, the 44 offered hybrid designs
#guard allRulesW18 .scratch none .coherent .reference && allRulesW18 .hrsPPHybrid none .coherent .reference
#guard FullRunDesign.qualified.all fun p => fallbackExponent p.1 && fallbackNotCatalytic p.1
#guard offeredHybridMenu.all fun (_, _, _, d) => fallbackExponent d && fallbackNotCatalytic d

-- each new rule refuses with its own message
/-- error: submittedFullRunDesign is refused (Shor.OptIn.fallbackExponent): a full run is priced on the semiclassical readout, which has no exponent QFT, so a synthesis method on `exponentRotations` names no rotation. Remove it. -/
#guard_msgs in
example : fallbackExponent f5 = true := by fallback_exponent_check
/-- error: submittedFullRunDesign is refused (Shor.OptIn.fallbackNotCatalytic): a catalytic QFT family applies its kept phases as exact additions into the shared phase gradient, so it has no synthesised rotation for a synthesis method. Drop that family's rotation backend, or use the Ross-Selinger backend for the family. -/
#guard_msgs in
example : fallbackNotCatalytic f7 = true := by fallback_catalytic_check
example : fallbackExponent f3 = true := by fallback_exponent_check
example : fallbackNotCatalytic f6 = true := by fallback_catalytic_check

-- the printed shapes (P-S): the rotation rides inside its family's object; a design without one is unchanged
#guard (attestFullRun f1 (Lean.Json.mkObj [])).compress
  == "{\"submitted_full_run\":{\"design\":{\"qft\":{\"data\":{\"rotation_backend\":\"fallback\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (f6.body?.map Lean.Json.compress)
  == some ("{\"qft\":{\"data\":{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\","
     ++ "\"rotation_backend\":\"fallback\",\"target\":\"approximate\"}},\"schema\":\"forshor.design-local/v1\"}")
#guard (f12.body?.map Lean.Json.compress)
  == some ("{\"qft\":{\"data\":{\"backend\":\"ross_selinger\",\"rotation_backend\":\"fallback\",\"target\":\"exact\"},"
     ++ "\"scratch\":{\"rotation_backend\":\"fallback\"},\"work\":{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\","
     ++ "\"rotation_backend\":\"fallback\",\"target\":\"approximate\"}},\"schema\":\"forshor.design-local/v1\"}")
#guard (f4.body?.map Lean.Json.compress)
  == some "{\"qft\":{\"comparator\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}"
#guard f5.body?.isNone && f13.body?.isNone
-- a step method, an explicit Ross-Selinger method and a global method are carried by the synthesis body
#guard (f9.body?.map Lean.Json.compress)
  == some "{\"phase_product\":{\"step2\":{\"backend\":\"fallback\"}},\"qft\":{},\"schema\":\"forshor.design-local/v1\"}"
#guard (f11.body?.map Lean.Json.compress)
  == some "{\"qft\":{\"data\":{\"rotation_backend\":\"ross_selinger\"}},\"schema\":\"forshor.design-local/v1\"}"
-- a design that sets no rotation backend: the body is the QFT body it always was
#guard (({ data := some catApx } : FullRunDesign).body?.map Lean.Json.compress)
  == some (FullRunDesign.json { data := some catApx }).compress

/-! The synthesis methods: `mixedFallback` and `direct` beside `fallback`, per family, per step and
globally. Every method is offered at the HRS-PP-hybrid's sites: through the global field, the
families' fields (the comparator family included) and the steps' fields, which beside the hybrid name
the hybrid's own Step 1, 2, 4 and 5 phase products. -/

def g1 : FullRunDesign := { synthesis := some .mixedFallback }
def g2 : FullRunDesign := { synthesis := some .direct, comparatorRotations := some .fallback }
def g3 : FullRunDesign := { dataRotations := some .direct, step4 := some .mixedFallback }
def g4 : FullRunDesign := { data := some catApx, dataRotations := some .direct }
def g5 : FullRunDesign := { comparatorRotations := some .mixedFallback, workRotations := some .direct }

#guard refusedBy .scratch none .semiclassical g1 == [] && refusedBy .hrsPPHybrid none .semiclassical g1 == []
#guard refusedBy .scratch none .semiclassical g2 == ["R:cmp-family-without-hybrid"]
#guard refusedBy .hrsPPHybrid none .semiclassical g2 == []
#guard refusedBy .scratch none .semiclassical g3 == []
#guard refusedBy .hrsPPHybrid none .semiclassical g3 == []
#guard refusedBy .scratch none .semiclassical g4 == ["R:fallback-catalytic"]
#guard refusedBy .hrsPPHybrid none .semiclassical g5 == []
#guard refusedBy .scratch none .coherent g1 == ["R:semiclassical"]
#guard [g1, g2, g3, g4, g5].all fun d =>
  [ComparatorChoice.scratch, .hrsPPHybrid].all fun c =>
    allRulesW18 c none .semiclassical d == (refusedBy c none .semiclassical d).isEmpty

example : fallbackNotCatalytic g3 = true := by fallback_catalytic_check
example : attestable g5 = true := by full_run_attestable_check

-- the hybrid's own steps take every method, alone or under a global method; every rule holds
def g6 : FullRunDesign := { step2 := some .fallback, step5 := some .mixedFallback }
def g7 : FullRunDesign := { synthesis := some .direct, step1 := some .fallback, step2 := some .mixedFallback,
                            step4 := some .direct, step5 := some .rossSelinger }
def g8 : FullRunDesign := { comparator := some ⟨.catalytic, .exact⟩, step2 := some .direct, step5 := some .fallback }
#guard [g6, g8].all fun d => refusedBy .hrsPPHybrid none .semiclassical d == []
-- a Step 4 method beside the hybrid names the hybrid's own Step 4 products and is accepted
#guard refusedBy .hrsPPHybrid none .semiclassical g7 == []
#guard refusedBy .scratch none .semiclassical g7 == []
example : allRulesW18 .hrsPPHybrid none .semiclassical g6 = true := by decide +kernel
example : allRulesW18 .hrsPPHybrid none .semiclassical g7 = true := by decide +kernel
example : allRulesW18 .scratch none .semiclassical g7 = true := by decide +kernel
example : comparatorStep4Method .hrsPPHybrid { step4 := some .rossSelinger, step2 := some .fallback } = true := by decide +kernel
example : allRulesW18 .hrsPPHybrid none .semiclassical g8 = true := by decide +kernel
example : attestable g6 = true := by full_run_attestable_check
-- the step bodies beside the hybrid are the synthesis body
#guard (g6.body?.map Lean.Json.compress)
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"fallback\"},\"step5\":{\"backend\":\"mixed_fallback\"}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")

/-- error: submittedFullRunDesign is refused (Shor.OptIn.fallbackNotCatalytic): a catalytic QFT family applies its kept phases as exact additions into the shared phase gradient, so it has no synthesised rotation for a synthesis method. Drop that family's rotation backend, or use the Ross-Selinger backend for the family. -/
#guard_msgs in
example : fallbackNotCatalytic g4 = true := by fallback_catalytic_check

example : comparatorStep4Method .hrsPPHybrid g7 = true := by comparator_step4_method_check
example (c : ComparatorChoice) (d : FullRunDesign) (h : (c == .scratch || !RotationBackend.isMethod (d.step4.bind PhaseBackend.method?)) = true) :=
  comparatorStep4Method_of_legacy c d h
example : comparatorStep4Method .scratch g7 = true := by comparator_step4_method_check

end Shor.FallbackTests
/-! ## The approximate-QFT driver (`submittedAqftDriver`)

Default preservation (omission and the all-exact driver print nothing and pass every rule), the
offered menu (every rule accepts it), and one refusal pin per rule. -/

namespace Shor.AqftTests

open Shor.OptIn

def allExact : AqftDriver := {}
def workClassic : AqftDriver := { work := .classic 5 }

private def noDriver : Option AqftDriver := by_elab
  resolveOptionalSome ``Shor.AqftDriver `Shor.AqftTests.absent
private def exactDriver : Option AqftDriver := by_elab
  resolveOptionalSome ``Shor.AqftDriver `Shor.AqftTests.allExact
private def classicDriver : Option AqftDriver := by_elab
  resolveOptionalSome ``Shor.AqftDriver `Shor.AqftTests.workClassic

example : noDriver = none := rfl
example : exactDriver = some {} := rfl
example : classicDriver = some workClassic := rfl
-- the explicit all-exact driver canonicalises to omission
example : AqftDriver.canon exactDriver = none := rfl
example : AqftDriver.canon noDriver = none := rfl
example : AqftDriver.canon classicDriver = some workClassic := rfl
-- the shipped template declares none
example : PolicySubmission.resolvedAqftDriver = none := rfl

theorem attest_noDriver (out : Lean.Json) : AqftDriver.attest none out = out := rfl
theorem attest_exactDriver (out : Lean.Json) : AqftDriver.attest (some {}) out = out := rfl
-- on the hybrid, no driver leaves the submission's own cutoffs untouched
theorem mergeInto_none (ct : Option HybridApproxCT) : AqftDriver.mergeInto none ct = ct := rfl

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]
#guard (AqftDriver.attest exactDriver base).compress == base.compress
#guard (AqftDriver.attest classicDriver base).compress ==
  "{\"schema\":\"base\",\"submitted_aqft_driver\":{\"schema\":\"forshor.aqft-driver/v1\",\"work\":{\"choice\":\"classic\",\"m\":5}}}"
#guard AqftDriver.mergeInto (some { work := .directCT 12, dataCarry := .arithmeticCT 9 }) none ==
  some { t1 := some (.leadingBit 12), t2 := some (.truncated 9), t5 := some (.leadingBit 12) }
#guard AqftDriver.mergeInto (some { work := .classic 60, dataCarry := .directCT 9 }) none ==
  some { t1 := some (.classic 60), t2 := some (.leadingBit 9), t5 := some (.classic 60) }
#guard AqftDriver.mergeInto (some { work := .directCT 12 }) (some { t2 := some (.truncated 85), wide := some 9 }) ==
  some { t1 := some (.leadingBit 12), t2 := some (.truncated 85), t5 := some (.leadingBit 12), wide := some 9 }

/-- Every driver rule at once (the readout is the one in `submittedDesign`). -/
def allAqftRules (c : ComparatorChoice) (a : Option AqftDriver) (_r : SubmissionReadout)
    (d : FullRunDesign) (ct : Option HybridApproxCT) (p : PrimitiveSynthesis) : Bool :=
  aqftParameter a && aqftMultiplier a d && aqftNotStacked a d ct && aqftHybridScratch c a &&
    aqftExclusive a p && aqftCatalyticStep a d && aqftSynthesis c a d

/-- The offered menu: on the reference core `classic`/`directCT` on every role (the scratch role's peak:
`aqftCore_factS`; `arithmeticCT` on every role: `aqftCore_factA` / `aqftCore_factAll`, its reserve
an unchecked premise, forshor_aqft's `ReserveFits`), alone or beside a full-run QFT design on the other families (one division of the pool); on the hybrid `classic`/`directCT`/`arithmeticCT` on
`work` and `dataCarry` (`classic` as `classic_qft`, census `Hybrid.classicCensus_2347`), alone or across
slots with the hybrid's own cutoffs. -/
def offeredAqftMenu : List (ComparatorChoice × AqftDriver × FullRunDesign × Option HybridApproxCT) :=
  [(.scratch, { work := .classic 5 }, .reference, none),
   (.scratch, { work := .directCT 12 }, .reference, none),
   (.scratch, { dataCarry := .classic 7 }, .reference, none),
   (.scratch, { dataCarry := .directCT 9 }, .reference, none),
   (.scratch, { work := .classic 5, dataCarry := .directCT 9 }, .reference, none),
   (.scratch, { scratch := .classic 7 }, .reference, none),
   (.scratch, { work := .directCT 12, dataCarry := .classic 7, scratch := .directCT 9 }, .reference, none),
   (.scratch, { work := .arithmeticCT 85 }, .reference, none),
   (.scratch, { work := .arithmeticCT 38, dataCarry := .arithmeticCT 85, scratch := .classic 60 }, .reference, none),
   (.scratch, { scratch := .arithmeticCT 85 }, .reference, none),
   (.scratch, { work := .arithmeticCT 85, dataCarry := .arithmeticCT 85, scratch := .arithmeticCT 85 }, .reference, none),
   (.scratch, { work := .directCT 12 }, { work := some ⟨.rossSelinger, .exact⟩ }, none),
   (.scratch, { work := .directCT 85 }, { data := some ⟨.catalytic, .exact⟩ }, none),
   (.scratch, { dataCarry := .classic 60, scratch := .directCT 85 },
     { work := some ⟨.rossSelinger, .approximate ⟨1, 4, by decide, by decide, by decide⟩⟩ }, none),
   (.hrsPPHybrid, { work := .directCT 85 }, .reference, none),
   (.hrsPPHybrid, { work := .arithmeticCT 85 }, .reference, none),
   (.hrsPPHybrid, { dataCarry := .directCT 85 }, .reference, none),
   (.hrsPPHybrid, { work := .directCT 85, dataCarry := .arithmeticCT 85 }, .reference, none),
   (.hrsPPHybrid, { work := .classic 60, dataCarry := .classic 60 }, .reference, none),
   (.hrsPPHybrid, { dataCarry := .classic 60 }, .reference, some { t1 := some (.leadingBit 85), t5 := some (.leadingBit 85) }),
   (.hrsPPHybrid, { work := .directCT 85 }, .reference, some { t2 := some (.truncated 85) }),
   (.hrsPPHybrid, { dataCarry := .directCT 85 }, .reference, some { wide := some 85 })]

#guard offeredAqftMenu.all fun (c, a, d, ct) => allAqftRules c (some a) .semiclassical d ct .rossSelinger
-- both readouts (the coherent seams: `aqftCoherent_dist`, `aqftHybridCoherent_dist`)
#guard offeredAqftMenu.all fun (c, a, d, ct) => allAqftRules c (some a) .coherent d ct .rossSelinger
-- the guard can fail: off the menu the rules still refuse
#guard !(allAqftRules .scratch (some { scratch := .arithmeticCT 0 }) .semiclassical .reference none .rossSelinger)
#guard !(allAqftRules .hrsPPHybrid (some { scratch := .classic 3 }) .semiclassical .reference none .rossSelinger)
-- beside a design the driver's own family is still refused (aqftNotStacked); the other families combine
#guard !(allAqftRules .scratch (some { work := .directCT 85 }) .semiclassical { work := some ⟨.catalytic, .exact⟩ } none .rossSelinger)

-- aqft_parameter_check
example : aqftParameter (some { work := .directCT 1 }) = true := by aqft_parameter_check
example : aqftParameter (some {}) = true := by aqft_parameter_check
/-- error: submittedAqftDriver is refused (Shor.OptIn.aqftParameter): a `classic m`, `directCT t` or `arithmeticCT t` choice needs a positive cutoff or retention (forshor_aqft's ParameterOK). -/
#guard_msgs in
example : aqftParameter (some { dataCarry := .classic 0 }) = true := by aqft_parameter_check

-- aqft_multiplier_check
example : aqftMultiplier (some { work := .directCT 4 }) .reference = true := by aqft_multiplier_check
example : aqftMultiplier none FullRunDesign.quotientExact = true := by aqft_multiplier_check
/-- error: submittedAqftDriver is refused together with a multiplier topology (Shor.OptIn.aqftMultiplier): the driver chooses the reference multiplication's Fourier transforms, and quotientStream and splitCompare are other constructions. Remove the multiplier topology from submittedFullRunDesign. -/
#guard_msgs in
example : aqftMultiplier (some { work := .directCT 4 }) FullRunDesign.quotientExact = true := by
  aqft_multiplier_check

-- aqft_stacked_check
example : aqftNotStacked (some { work := .directCT 4 }) { data := some ⟨.catalytic, .exact⟩ } none = true := by
  aqft_stacked_check
example : aqftNotStacked (some { work := .directCT 4 }) { work := some ⟨.rossSelinger, .exact⟩ } none = true := by
  aqft_stacked_check
/-- error: submittedAqftDriver is refused together with another construction of a role it approximates (Shor.OptIn.aqftNotStacked): a catalytic or approximate QftChoice on that role's family (work, data, scratch), or a submittedHybridApproxCT cutoff on its slots (t1, t5: work; t2: dataCarry), would build the same transforms twice. Keep one of them; across families they combine. -/
#guard_msgs in
example : aqftNotStacked (some { work := .directCT 4 }) { work := some ⟨.catalytic, .exact⟩ } none = true := by
  aqft_stacked_check
/-- error: submittedAqftDriver is refused together with another construction of a role it approximates (Shor.OptIn.aqftNotStacked): a catalytic or approximate QftChoice on that role's family (work, data, scratch), or a submittedHybridApproxCT cutoff on its slots (t1, t5: work; t2: dataCarry), would build the same transforms twice. Keep one of them; across families they combine. -/
#guard_msgs in
example : aqftNotStacked (some { dataCarry := .directCT 4 }) .reference (some { t2 := some (.truncated 9) }) = true := by
  aqft_stacked_check
/-- error: submittedAqftDriver is refused together with another construction of a role it approximates (Shor.OptIn.aqftNotStacked): a catalytic or approximate QftChoice on that role's family (work, data, scratch), or a submittedHybridApproxCT cutoff on its slots (t1, t5: work; t2: dataCarry), would build the same transforms twice. Keep one of them; across families they combine. -/
#guard_msgs in
example : aqftNotStacked (some { work := .arithmeticCT 4 }) .reference (some { t5 := some (.leadingBit 9) }) = true := by
  aqft_stacked_check

-- aqft_hybrid_scratch_check
example : aqftHybridScratch .scratch (some { scratch := .directCT 3 }) = true := by aqft_hybrid_scratch_check
/-- error: submittedAqftDriver is refused together with submittedComparator := .hrsPPHybrid (Shor.OptIn.aqftHybridScratch): the hybrid has no scratch register, so the `scratch` role names no transform. Set `scratch := .exact` (or omit it). -/
#guard_msgs in
example : aqftHybridScratch .hrsPPHybrid (some { scratch := .directCT 3 }) = true := by
  aqft_hybrid_scratch_check

-- aqft_exclusive_check
example : aqftExclusive (some { work := .classic 3 }) .rossSelinger = true := by aqft_exclusive_check
-- both priced primitives are qualified beside every driver: the driver rebuilds its roles, the primitive
-- takes every other phase site
example : aqftExclusive (some { work := .classic 3 }) .catalyticB2 = true := by aqft_exclusive_check
#guard aqftExclusive none .adaptiveB3 && aqftExclusive (some {}) .adaptiveB3
example (a : Option AqftDriver) (p : PrimitiveSynthesis) (h : ((aqftRoles a).isEmpty || p == .rossSelinger) = true) :=
  aqftExclusive_of_legacy a p h
example (a : Option AqftDriver) : aqftExclusive a .catalyticB2 = true := aqftExclusive_catalyticB2 a
example (a : Option AqftDriver) : aqftExclusive a .adaptiveB3 = true := aqftExclusive_adaptiveB3 a
example : aqftExclusive (some { work := .classic 3 }) .adaptiveB3 = true := by aqft_exclusive_check
example : aqftExclusive (some { work := .arithmeticCT 40, scratch := .directCT 9 }) .adaptiveB3 = true := by
  aqft_exclusive_check
#guard offeredAqftMenu.all fun (_, a, _, _) => aqftExclusive (some a) .catalyticB2 && aqftExclusive (some a) .adaptiveB3

/-! The driver beside a catalytic phase-product step and beside a synthesis method: both rules are discharged
(the step's and the driver's allowances are claims on one pool; a method re-synthesises the sites left after the
driver's transforms, the family the driver rebuilds included), so every pair passes, on either comparator. -/

private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩
#guard offeredAqftMenu.all fun (c, a, d, _) => aqftCatalyticStep (some a) d && aqftSynthesis c (some a) d
#guard aqftCatalyticStep none { step2 := some (.catalytic ceil1e3) } && aqftSynthesis .scratch none { synthesis := some .fallback }
#guard aqftSynthesis .scratch (some workClassic) { step2 := some .rossSelinger, dataRotations := some .rossSelinger }
example : aqftCatalyticStep (some workClassic) { step2 := some (.catalytic ceil1e3) } = true := by decide +kernel
-- accepted beside the driver on the reference route: the global method, the steps' methods, the other families' rotations
example : aqftSynthesis .scratch (some workClassic) { synthesis := some .mixedFallback } = true := by decide +kernel
example : aqftSynthesis .scratch (some workClassic) { dataRotations := some .direct, comparatorRotations := some .fallback } = true := by decide +kernel
-- accepted too: a method on the family of a role the driver approximates re-synthesises the rebuilt transform's sites
example : aqftSynthesis .scratch (some workClassic) { workRotations := some .direct } = true := by decide +kernel
example : aqftSynthesis .scratch (some { dataCarry := .directCT 9 }) { dataRotations := some .fallback } = true := by decide +kernel
example : aqftSynthesis .scratch (some { scratch := .classic 7 }) { scratchRotations := some .mixedFallback } = true := by decide +kernel
example : aqftSynthesis .scratch (some { work := .classic 5 }) { scratchRotations := some .mixedFallback } = true := by decide +kernel
example (c : ComparatorChoice) (a : Option AqftDriver) (d : FullRunDesign)
    (h : ((aqftRoles a).isEmpty || c == .hrsPPHybrid || !anySynthesisMethod d) = true) := aqftSynthesis_of_legacy c a d h
example (c : ComparatorChoice) (a : Option AqftDriver) (d : FullRunDesign)
    (h : (c == .hrsPPHybrid || (aqftRoles a).all fun (role, _) => aqftRoleMethodFree d role) = true) :=
  aqftSynthesis_of_roleFamilyRule c a d h
example (a : Option AqftDriver) (d : FullRunDesign) : aqftSynthesis .scratch a d = true := aqftSynthesis_scratch a d
example : aqftSynthesis .scratch (some workClassic) { step5 := some .fallback } = true := by decide +kernel
example : aqftSynthesis .scratch (some {}) { synthesis := some .fallback } = true := by decide +kernel
example : aqftSynthesis .hrsPPHybrid (some workClassic) { synthesis := some .mixedFallback } = true := by decide +kernel
example : aqftSynthesis .hrsPPHybrid (some workClassic) { dataRotations := some .direct } = true := by decide +kernel
example : aqftSynthesis .hrsPPHybrid (some workClassic) { step5 := some .fallback } = true := by decide +kernel
-- the driver beside a catalytic step is accepted, on either route
#guard allAqftRules .scratch (some workClassic) .semiclassical { step2 := some (.catalytic ceil1e3) } none .rossSelinger
#guard allAqftRules .scratch (some workClassic) .semiclassical { step1 := some (.catalytic ceil1e3), step5 := some (.catalytic ceil1e3 (some 24)) } none .rossSelinger
#guard allAqftRules .scratch (some workClassic) .semiclassical { step2 := some .fallback } none .rossSelinger
#guard allAqftRules .scratch (some workClassic) .semiclassical { workRotations := some .fallback } none .rossSelinger
#guard allAqftRules .hrsPPHybrid (some workClassic) .semiclassical { step2 := some .fallback } none .rossSelinger
#guard allAqftRules .hrsPPHybrid (some workClassic) .semiclassical { step2 := some (.catalytic ceil1e3) } none .rossSelinger

example : aqftCatalyticStep (some workClassic) { step4 := some (.catalytic ceil1e3) } = true := by aqft_catalytic_step_check
example (a : Option AqftDriver) (d : FullRunDesign) (h : ((aqftRoles a).isEmpty || !d.anyCatalyticStep) = true) :=
  aqftCatalyticStep_of_legacy a d h
example (a : AqftDriver) (d : FullRunDesign) : aqftCatalyticStep (some a) d = true := aqftCatalyticStep_some a d
-- the driver's arithmeticCT work role beside a catalytic Step 2: one pool, one circuit
example : aqftCatalyticStep (some { work := .arithmeticCT 40 }) { step2 := some (.catalytic ceil1e3) } = true := by
  aqft_catalytic_step_check
#guard allAqftRules .scratch (some { work := .arithmeticCT 40 }) .semiclassical { step2 := some (.catalytic ceil1e3) } none .rossSelinger

-- a method on the family the driver rebuilds, and the global, family and step methods beside it, are admitted
example : aqftSynthesis .scratch (some workClassic) { workRotations := some .direct } = true := by aqft_synthesis_check
example : aqftSynthesis .scratch (some { dataCarry := .directCT 9 }) { dataRotations := some .fallback } = true := by
  aqft_synthesis_check
example : aqftSynthesis .scratch (some { work := .arithmeticCT 40 }) { step2 := some .fallback } = true := by
  aqft_synthesis_check
example : aqftSynthesis .scratch (some workClassic) { synthesis := some .direct } = true := by aqft_synthesis_check

end Shor.AqftTests

/-! ## Integration seam: the exponent-only design beside the rotation-fallback backends

`FullRunDesign.exponentOnly` is "the exponent family and nothing else"; the rotation fallback added `comparatorRotations` after it,
so the integration adds that field to it. An exponent design beside a rotation backend (the comparator's included) is
not exponent-only: it has no coherent body and is refused on both readouts, with either comparator. -/

namespace Shor.IntegrationSeamTests

def withRotation : List FullRunDesign :=
  [{ exponent := some ⟨.catalytic, .exact⟩, comparatorRotations := some .fallback },
   { exponent := some ⟨.catalytic, .exact⟩, dataRotations := some .fallback },
   { exponent := some ⟨.rossSelinger, .exact⟩, scratchRotations := some .fallback }]

#guard withRotation.all fun d => !d.exponentOnly && d.coherentBody?.isNone
#guard withRotation.all fun d =>
  !Shor.FallbackTests.allRulesW18 .hrsPPHybrid none .coherent d &&
  !Shor.FallbackTests.allRulesW18 .hrsPPHybrid none .semiclassical d &&
  !Shor.FallbackTests.allRulesW18 .scratch none .coherent d
-- the guards can fail: the exponent family alone is still accepted beside the coherent readout
#guard Shor.FallbackTests.allRulesW18 .hrsPPHybrid none .coherent { exponent := some ⟨.catalytic, .exact⟩ }

end Shor.IntegrationSeamTests

/-! ## Integration seam: catalytic phase-product steps beside the comparator, the primitive and the readout

A catalytic step is priced on the reference multiplier's Step 1/2/4/5 products with the semiclassical readout. Beside
the HRS-PP-hybrid it is accepted on every step (`R:cmp-catalytic-step` is discharged: the step kicks the hybrid's own
Step 1, 2, 4 or 5 products on the run's one gradient); beside either
priced primitive it is accepted (`R:catalytic-step-primitive` is discharged: the step takes its own leaves, the
primitive every leaf left); beside a rotation backend the combined body carries the step; on the coherent readout
`semiclassicalOnly` refuses it. The defaults and every qualified profile pass both rules. -/

namespace Shor.CatalyticStepSeamTests

open Shor.OptIn
open Shor.ComparatorTests (allRules)

private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩
def step2Cat : FullRunDesign := { step2 := some (.catalytic ceil1e3) }
def step1Cat : FullRunDesign := { step1 := some (.catalytic ceil1e3) }
def step5Cat : FullRunDesign := { step5 := some (.catalytic ceil1e3) }
def step4Cat : FullRunDesign := { step4 := some (.catalytic ceil1e3) }

#guard step2Cat.anyCatalyticStep && !FullRunDesign.reference.anyCatalyticStep
#guard !(({ step2 := some .fallback, step4 := some .selectiveKick } : FullRunDesign)).anyCatalyticStep
#guard FullRunDesign.qualified.all fun p =>
  comparatorCatalyticStep .hrsPPHybrid p.1 && catalyticStepPrimitive p.1 .catalyticB2
#guard comparatorCatalyticStep .scratch step2Cat && catalyticStepPrimitive step2Cat .rossSelinger
-- accepted with the defaults: the scratch comparator, the Ross-Selinger primitive, the semiclassical readout
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger step2Cat
-- accepted beside the hybrid on every step, Step 4 (the streamed comparator's own products) included
#guard comparatorCatalyticStep .hrsPPHybrid step1Cat && comparatorCatalyticStep .hrsPPHybrid step2Cat
  && comparatorCatalyticStep .hrsPPHybrid step5Cat && comparatorCatalyticStep .hrsPPHybrid step4Cat
#guard comparatorCatalyticStep .hrsPPHybrid ({ step1 := some (.catalytic ceil1e3), step2 := some (.catalytic ceil1e3), step5 := some (.catalytic ceil1e3 (some 24)) } : FullRunDesign)
#guard comparatorCatalyticStep .hrsPPHybrid { step2 := some (.catalytic ceil1e3), step4 := some (.catalytic ceil1e3) }
#guard comparatorCatalyticStep .hrsPPHybrid { step2 := some (.catalytic ceil1e3), step4 := some .rossSelinger }
#guard comparatorCatalyticStep .scratch step4Cat
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger step2Cat
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger step1Cat
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger step5Cat
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger step4Cat
-- the hybrid beside a catalytic step and either priced primitive: one gradient, one pool
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 step1Cat
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 step2Cat
-- the earlier rule's accepted pairs stay accepted
example (c : ComparatorChoice) (d : FullRunDesign) (h : (c == .scratch || !d.anyCatalyticStep) = true) :=
  comparatorCatalyticStep_of_legacy c d h
example (c : ComparatorChoice) (d : FullRunDesign) (h : (c == .scratch || !PhaseBackend.isCatalytic d.step4) = true) :=
  comparatorCatalyticStep_of_step4Rule c d h
example (d : FullRunDesign) : comparatorCatalyticStep .hrsPPHybrid d = true := comparatorCatalyticStep_hrsPPHybrid d
-- the coherent readout refuses a catalytic step (below); beside either primitive it is accepted: the step
-- takes its own leaves, the primitive every leaf left
#guard catalyticStepPrimitive step2Cat .catalyticB2 && catalyticStepPrimitive step2Cat .adaptiveB3
#guard FullRunDesign.qualified.all fun p => catalyticStepPrimitive p.1 .catalyticB2 && catalyticStepPrimitive p.1 .adaptiveB3
example (d : FullRunDesign) (p : PrimitiveSynthesis) (h : (p == .rossSelinger || !d.anyCatalyticStep) = true) :=
  catalyticStepPrimitive_of_legacy d p h
example (d : FullRunDesign) : catalyticStepPrimitive d .catalyticB2 = true := catalyticStepPrimitive_catalyticB2 d
example (d : FullRunDesign) : catalyticStepPrimitive d .adaptiveB3 = true := catalyticStepPrimitive_adaptiveB3 d
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 step2Cat
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .adaptiveB3 step2Cat
#guard !allRules .scratch none .inPlaceMultiply .coherent .oneQubit .rossSelinger step2Cat
-- beside a rotation backend or a global method the combined body carries it
#guard attestable { step2Cat with dataRotations := some .fallback }
#guard attestable { step2Cat with comparatorRotations := some .fallback }
#guard attestable { step2Cat with synthesis := some .mixedFallback, step5 := some .direct }
-- a kick, a topology, and the exponent family beside either stay refused
#guard !attestable { step2Cat with step4 := some .selectiveKick, synthesis := some .fallback }
#guard !attestable { step2Cat with exponentRotations := some .fallback }
#guard !attestable { step2Cat with multiplier := .quotientStream, synthesis := some .fallback }
-- a catalytic step with a method is accepted by every rule beside the scratch comparator and beside the hybrid
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { step2Cat with synthesis := some .fallback }
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { step2Cat with synthesis := some .fallback, step5 := some .direct }
#guard allRules .hrsPPHybrid none .inPlaceMultiply .semiclassical .oneQubit .rossSelinger { step4Cat with synthesis := some .fallback }

example : comparatorCatalyticStep .hrsPPHybrid step4Cat = true := by comparator_catalytic_step_check
example : comparatorCatalyticStep .hrsPPHybrid step2Cat = true := by comparator_catalytic_step_check

example : catalyticStepPrimitive step2Cat .catalyticB2 = true := by catalytic_step_primitive_check
example : catalyticStepPrimitive step2Cat .adaptiveB3 = true := by catalytic_step_primitive_check
example : catalyticStepPrimitive { step1 := some (.catalytic ceil1e3), step5 := some (.catalytic ceil1e3) } .adaptiveB3
    = true := by catalytic_step_primitive_check

-- either primitive beside the global synthesis method is admitted: the primitive takes the phase-product leaf
-- rotations and the method every other rotation
#guard FullRunDesign.qualified.all fun p => primitiveGlobalSynthesis p.1 .catalyticB2
#guard primitiveGlobalSynthesis { synthesis := some .fallback } .rossSelinger
#guard primitiveGlobalSynthesis { synthesis := some .rossSelinger } .catalyticB2
#guard primitiveGlobalSynthesis { dataRotations := some .fallback, step2 := some .mixedFallback } .catalyticB2
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 { synthesis := some .fallback }
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .catalyticB2 { dataRotations := some .fallback }
#guard allRules .scratch none .inPlaceMultiply .semiclassical .oneQubit .adaptiveB3 { synthesis := some .fallback }
#guard FullRunDesign.qualified.all fun p => primitiveGlobalSynthesis p.1 .adaptiveB3
example (d : FullRunDesign) (p : PrimitiveSynthesis)
    (h : (p == .rossSelinger || !RotationBackend.isMethod d.synthesis) = true) := primitiveGlobalSynthesis_of_legacy d p h
example (d : FullRunDesign) (p : PrimitiveSynthesis)
    (h : (p != .adaptiveB3 || !RotationBackend.isMethod d.synthesis) = true) :=
  primitiveGlobalSynthesis_of_adaptiveB3Rule d p h
example (d : FullRunDesign) : primitiveGlobalSynthesis d .adaptiveB3 = true := primitiveGlobalSynthesis_adaptiveB3 d
example : primitiveGlobalSynthesis { synthesis := some .fallback } .catalyticB2 = true := by
  primitive_global_synthesis_check
example : primitiveGlobalSynthesis { synthesis := some .mixedFallback } .catalyticB2 = true := by
  primitive_global_synthesis_check
example : primitiveGlobalSynthesis { synthesis := some .direct } .catalyticB2 = true := by
  primitive_global_synthesis_check
example : primitiveGlobalSynthesis { synthesis := some .fallback } .adaptiveB3 = true := by decide +kernel
example : primitiveGlobalSynthesis { synthesis := some .rossSelinger } .adaptiveB3 = true := by decide +kernel
example : primitiveGlobalSynthesis { synthesis := some .fallback } .adaptiveB3 = true := by
  primitive_global_synthesis_check
example : primitiveGlobalSynthesis { synthesis := some .mixedFallback, step2 := some (.catalytic ceil1e3) } .adaptiveB3
    = true := by primitive_global_synthesis_check

end Shor.CatalyticStepSeamTests

/-! ## The PhaseProduct leaf (`submittedPhaseLeaf`)

The declaration is read by `resolveOptional` (absent is the default leaf, and declaring the default is
omission). Pinned here: the printed shapes (the default prints nothing; `uniform` prints exactly the
`submitted_primitive` object `catalyticB2` prints; the other forms print `submitted_phase_leaf`), the
effective design (`FullRunDesign.withLeaf`), every leaf rule accepting and refusing with its own message,
`primitiveGlobalSynthesis` beside a leaf, and the verdicts of the offered leaf menu. -/

namespace Shor.PhaseLeafTests

open Shor.OptIn
open Shor.ComparatorTests (allRules)

def c25e5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩
def c250e6 : ErrorCeiling := ⟨250, 6, by decide, by decide, by decide⟩
def cma25 : PhaseLeaf := .cma c25e5
def cma25k24 : PhaseLeaf := .cma c25e5 (some 24)
def cma25k24fb : PhaseLeaf := .cma c25e5 (some 24) .fallback

/-! ### Resolution -/

def explicitLeaf : PhaseLeaf := .rotations .fallback
def explicitDefaultLeaf : PhaseLeaf := .rotations

private def noLeaf : PhaseLeaf := by_elab
  resolveOptional ``Shor.PhaseLeaf ``Shor.PhaseLeaf.defaultLeaf `Shor.PhaseLeafTests.absent
private def someLeaf : PhaseLeaf := by_elab
  resolveOptional ``Shor.PhaseLeaf ``Shor.PhaseLeaf.defaultLeaf `Shor.PhaseLeafTests.explicitLeaf
private def someDefaultLeaf : PhaseLeaf := by_elab
  resolveOptional ``Shor.PhaseLeaf ``Shor.PhaseLeaf.defaultLeaf `Shor.PhaseLeafTests.explicitDefaultLeaf

#guard noLeaf.isDefault
#guard someLeaf == .rotations .fallback
-- `.rotations` is the default leaf: declaring it is omission
#guard someDefaultLeaf == noLeaf && someDefaultLeaf.isDefault
-- the qualified spelling is the same leaf
#guard (Shor.PhaseLeaf.rotations Shor.RotationBackend.fallback) == someLeaf
example : (PhaseLeaf.rotations : PhaseLeaf) = .rotations .rossSelinger := rfl
example : PhaseLeaf.declaration = `submittedPhaseLeaf := rfl
example : Lean.Name.append `PolicySubmission PhaseLeaf.declaration = `PolicySubmission.submittedPhaseLeaf := rfl

private def hiddenLeaf : PhaseLeaf := .uniform
def wrongLeafType : PrimitiveSynthesis := .catalyticB2

/-- error: optional declaration 'Shor.PhaseLeafTests.hiddenLeaf' must be public; remove 'private' to opt in -/
#guard_msgs in
example : PhaseLeaf := by_elab
  resolveOptional ``Shor.PhaseLeaf ``Shor.PhaseLeaf.defaultLeaf `Shor.PhaseLeafTests.hiddenLeaf

/-- error: optional declaration 'Shor.PhaseLeafTests.wrongLeafType' must have type Shor.PhaseLeaf -/
#guard_msgs in
example : PhaseLeaf := by_elab
  resolveOptional ``Shor.PhaseLeaf ``Shor.PhaseLeaf.defaultLeaf `Shor.PhaseLeafTests.wrongLeafType

-- the shipped template declares no leaf
#guard PolicySubmission.resolvedPhaseLeaf.isDefault

/-! ### The printed shapes -/

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]
private def prims : List PrimitiveSynthesis := [.rossSelinger, .catalyticB2, .adaptiveB3]

-- the default prints exactly what the primitive alone printed, for every primitive and every qualified
-- profile (`PhaseLeaf.attestWith_default` is the general statement)
#guard FullRunDesign.qualified.all fun p => prims.all fun q =>
  (PhaseLeaf.attestWith .rotations q .pp (attestFullRun p.1 base)).compress
    == (PrimitiveSynthesis.attest q .pp (attestFullRun p.1 base)).compress
#guard (PhaseLeaf.attestWith .rotations .rossSelinger .pp base).compress == base.compress
-- `uniform` is the legacy `catalyticB2`, byte for byte, on both scopes and beside a design
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .pp base).compress
  == (PrimitiveSynthesis.attest .catalyticB2 .pp base).compress
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .ptp base).compress
  == (PrimitiveSynthesis.attest .catalyticB2 .ptp base).compress
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .pp (attestFullRun { synthesis := some .fallback } base)).compress
  == (PrimitiveSynthesis.attest .catalyticB2 .pp (attestFullRun { synthesis := some .fallback } base)).compress
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_primitive\":{\"backend\":\"catalytic-b2\",\"schema\":\"forshor.primitive-selection/v1\",\"scope\":\"pp\"}}"
#guard (PhaseLeaf.attestWith (.rotations .fallback) .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith (.rotations .mixedFallback) .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"mixed_fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith (.rotations .direct) .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"direct\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith cma25 .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"cma\",\"max_error\":\"25e-5\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith cma25k24 .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"cma\",\"max_error\":\"25e-5\",\"max_leaf_bits\":24,\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith cma25k24fb .rossSelinger .pp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"cma\",\"max_error\":\"25e-5\",\"max_leaf_bits\":24,\"rest\":\"fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"
-- the ceiling in lowest terms, and an explicit default `rest` is omission
#guard (PhaseLeaf.attest (.cma c250e6) base).compress == (PhaseLeaf.attest cma25 base).compress
#guard (PhaseLeaf.attest (.cma c25e5 (some 24) .rossSelinger) base).compress == (PhaseLeaf.attest cma25k24 base).compress
#guard (PhaseLeaf.attest (.cma c25e5 none .rossSelinger) base).compress == (PhaseLeaf.attest cma25 base).compress
-- `max_error` is the catalytic step's exact form
#guard ((PhaseLeaf.json? cma25k24).getD .null).getObjValD "max_error"
  == ((((FullRunDesign.json { step2 := some (.catalytic c25e5 (some 24)) }).getObjValD "phase_product").getObjValD
      "step2").getObjValD "max_error")
-- a leaf beside a design body: both keys, the per-step override under `submitted_full_run` as before
#guard (PhaseLeaf.attestWith cma25 .rossSelinger .pp (attestFullRun { synthesis := some .fallback } base)).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{},\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"fallback\"}},\"schema\":\"forshor.full-run-selection/v1\"},\"submitted_phase_leaf\":{\"form\":\"cma\",\"max_error\":\"25e-5\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith (.rotations .fallback) .rossSelinger .pp (attestFullRun { step2 := some (.catalytic c25e5) } base)).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\"}},\"qft\":{},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"},\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"

-- an explicit Ross-Selinger step beside a leaf that names the steps is an override: kept in the effective
-- design and in the body. Without a leaf (or beside `uniform`) the body is the one printed before.
private def rsStep2 : FullRunDesign := { step2 := some .rossSelinger }
#guard (attestFullRun rsStep2 base).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (attestFullRun rsStep2 base .semiclassical cma25.namesSteps).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step2\":{\"backend\":\"ross_selinger\"}},\"qft\":{},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (attestFullRun { step1 := some (.catalytic c25e5), step2 := some .rossSelinger } base .semiclassical true).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step1\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\"},\"step2\":{\"backend\":\"ross_selinger\"}},\"qft\":{},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard !PhaseLeaf.uniform.namesSteps && !PhaseLeaf.defaultLeaf.namesSteps
#guard (PhaseLeaf.rotations .fallback).namesSteps && cma25k24fb.namesSteps
-- the synthesis body and every qualified profile print the same with or without the leaf
#guard (attestFullRun { step2 := some .rossSelinger, synthesis := some .fallback } base .semiclassical true).compress
  == (attestFullRun { step2 := some .rossSelinger, synthesis := some .fallback } base).compress
#guard FullRunDesign.qualified.all fun p =>
  (attestFullRun p.1 base .semiclassical true).compress == (attestFullRun p.1 base).compress
#guard (rsStep2.withLeaf cma25).step2 == some .rossSelinger && (rsStep2.withLeaf (.rotations .fallback)).step2 == some .rossSelinger
#guard leafAttestable rsStep2 cma25 && leafAttestable rsStep2 (.rotations .direct)

/-! ### The effective design -/

#guard FullRunDesign.reference.withLeaf (.rotations .fallback)
  == { step1 := some .fallback, step2 := some .fallback, step4 := some .fallback, step5 := some .fallback }
#guard FullRunDesign.reference.withLeaf (.rotations .direct)
  == { step1 := some .direct, step2 := some .direct, step4 := some .direct, step5 := some .direct }
#guard FullRunDesign.reference.withLeaf (.rotations .mixedFallback)
  == { step1 := some .mixedFallback, step2 := some .mixedFallback, step4 := some .mixedFallback, step5 := some .mixedFallback }
-- a step the design sets overrides the leaf
#guard ({ step2 := some .direct, synthesis := some .fallback } : FullRunDesign).withLeaf (.rotations .mixedFallback)
  == { step1 := some .mixedFallback, step2 := some .direct, step4 := some .mixedFallback, step5 := some .mixedFallback,
       synthesis := some .fallback }
#guard ({ step4 := some (.catalytic c250e6 (some 12)) } : FullRunDesign).withLeaf cma25k24fb
  == { step1 := some (.catalytic c25e5 (some 24)), step2 := some (.catalytic c25e5 (some 24)),
       step4 := some (.catalytic c250e6 (some 12)), step5 := some (.catalytic c25e5 (some 24)) }
-- the default and `uniform` leave every design as declared
#guard FullRunDesign.qualified.all fun p => p.1.withLeaf .rotations == p.1 && p.1.withLeaf .uniform == p.1

/-! ### The rules: each accepts what it should and refuses with its own message -/

-- leaf_twice_check
#guard leafTwice .rossSelinger cma25 && leafTwice .catalyticB2 .rotations && leafTwice .rossSelinger .uniform
#guard !leafTwice .catalyticB2 .uniform && !leafTwice .catalyticB2 (.rotations .fallback)
#guard !leafTwice .adaptiveB3 cma25
#guard leafTwice .rossSelinger .signedProduct && !leafTwice .catalyticB2 .signedProduct && !leafTwice .adaptiveB3 .signedProduct
example : leafTwice .catalyticB2 .rotations = true := by leaf_twice_check
/-- error: submittedPrimitive and submittedPhaseLeaf are both set (Shor.OptIn.leafTwice, R:leaf-twice): each chooses the PhaseProduct leaf of the run, and submittedPrimitive := .catalyticB2 is the legacy spelling of submittedPhaseLeaf := .uniform. Keep one of them. -/
#guard_msgs in
example : leafTwice .catalyticB2 .uniform = true := by leaf_twice_check

-- leaf_rest_check
#guard leafRest cma25 && leafRest cma25k24fb && leafRest (.cma c25e5 none .rossSelinger) && leafRest .uniform
#guard !leafRest (.cma c25e5 none .fallback)
example : leafRest cma25k24fb = true := by leaf_rest_check
/-- error: submittedPhaseLeaf is refused (Shor.OptIn.leafRest, R:leaf-rest): `rest` synthesises the leaves wider than `maxLeafBits`, and without `maxLeafBits` every leaf is catalytic, so `rest` names nothing. Declare `maxLeafBits` (`.cma ceiling (some k) rest`), or drop `rest`. -/
#guard_msgs in
example : leafRest (.cma c25e5 none .direct) = true := by leaf_rest_check

-- leaf_max_leaf_bits_check
#guard leafMaxLeafBits cma25 && leafMaxLeafBits (.cma c25e5 (some 1)) && !leafMaxLeafBits (.cma c25e5 (some 0))
example : leafMaxLeafBits cma25k24 = true := by leaf_max_leaf_bits_check
/-- error: submittedPhaseLeaf is refused (Shor.OptIn.leafMaxLeafBits, R:leaf-max-leaf-bits): a cma leaf's `maxLeafBits` must be at least 1. -/
#guard_msgs in
example : leafMaxLeafBits (.cma c25e5 (some 0)) = true := by leaf_max_leaf_bits_check

-- leaf_uniform_cma_step_check: the legacy rule, through the effective primitive
private def step2Cat : FullRunDesign := { step2 := some (.catalytic c25e5) }
#guard leafUniformCmaStep step2Cat cma25 && leafUniformCmaStep step2Cat (.rotations .fallback)
#guard leafUniformCmaStep { step2 := some .fallback } .uniform
#guard leafUniformCmaStep step2Cat .uniform && catalyticStepPrimitive step2Cat .catalyticB2
example : leafUniformCmaStep step2Cat cma25 = true := by leaf_uniform_cma_step_check
example : leafUniformCmaStep step2Cat .uniform = true := by leaf_uniform_cma_step_check

-- leaf_attestable_check: every offered override beside either leaf form; a topology and a kick are refused
#guard leafAttestable .reference (.rotations .fallback) && leafAttestable .reference cma25k24fb
#guard leafAttestable { synthesis := some .direct, step2 := some .fallback } (.rotations .mixedFallback)
#guard leafAttestable { data := some ⟨.catalytic, .approximate c25e5⟩ } (.rotations .fallback)
#guard leafAttestable { data := some ⟨.catalytic, .approximate c25e5⟩ } cma25
#guard leafAttestable step2Cat cma25 && leafAttestable { step2 := some .rossSelinger } cma25
#guard leafAttestable { synthesis := some .fallback } cma25
#guard leafAttestable step2Cat (.rotations .fallback) && leafAttestable { step2 := some .fallback } cma25
#guard leafAttestable { step2 := some (.catalytic c25e5 (some 24)) } (.rotations .direct)
#guard leafAttestable { dataRotations := some .direct } cma25 && leafAttestable { workRotations := some .fallback } (.rotations .direct)
#guard leafAttestable { step4 := some .selectiveKick } cma25 && leafAttestable { step2 := some .selectiveKick } (.rotations .fallback)
#guard !leafAttestable FullRunDesign.quotientExact (.rotations .fallback) && !leafAttestable FullRunDesign.quotientExact cma25
#guard !leafAttestable FullRunDesign.splitStep4Kicks cma25 && !leafAttestable { multiplier := .splitCompare } (.rotations .direct)
#guard FullRunDesign.qualified.all fun p => leafAttestable p.1 .uniform && leafAttestable p.1 .rotations
#guard FullRunDesign.qualified.all fun p => p.1 == .reference || !leafAttestable p.1 cma25
example : leafAttestable { step2 := some .fallback } cma25 = true := by leaf_attestable_check
/-- error: submittedPhaseLeaf is refused together with this submittedFullRunDesign (Shor.OptIn.leafAttestable, R:leaf-design): a rotations or cma leaf is priced on the reference multiplier topology. Remove the multiplier topology (and every profile that sets one), or the leaf. Every step backend and every QFT family's rotation backend overrides the leaf on its own sites. -/
#guard_msgs in
example : leafAttestable FullRunDesign.quotientCatalytic cma25 = true := by leaf_attestable_check

-- the readout: the leaf's own steps are not a declared full-run design, so `semiclassicalOnly` reads the
-- declared design (read on the leaf-filled design it would refuse the coherent readout)
#guard semiclassicalOnly .scratch .reference .coherent && semiclassicalOnly .hrsPPHybrid .reference .coherent
#guard !semiclassicalOnly .scratch (FullRunDesign.reference.withLeaf cma25) .coherent
#guard !semiclassicalOnly .scratch { step2 := some .fallback } .coherent

-- beside the HRS-PP-hybrid the leaf covers the hybrid's own products, Step 4 included; the field rules
-- keep applying to the fields
#guard comparatorStep4Method .hrsPPHybrid .reference && comparatorCatalyticStep .hrsPPHybrid .reference
#guard comparatorStep4Method .hrsPPHybrid { step4 := some .fallback }
#guard comparatorCatalyticStep .hrsPPHybrid step2Cat && comparatorCatalyticStep .hrsPPHybrid { step4 := some (.catalytic c25e5) }

-- leaf_hybrid_step4_field_check: beside the hybrid and a leaf that names the steps, a `step4` field names a method or is refused
#guard leafHybridStep4Field .scratch { step4 := some .fallback } cma25
#guard leafHybridStep4Field .hrsPPHybrid { step4 := some .rossSelinger } .uniform
#guard leafHybridStep4Field .hrsPPHybrid { step4 := some .rossSelinger } .rotations
#guard leafHybridStep4Field .hrsPPHybrid { step2 := some .direct } (.rotations .fallback)
#guard leafHybridStep4Field .hrsPPHybrid { step4 := some .rossSelinger } (.rotations .fallback)
#guard leafHybridStep4Field .hrsPPHybrid { step4 := some .direct } cma25 && leafHybridStep4Field .hrsPPHybrid { step4 := some .mixedFallback } (.rotations .fallback)
#guard !leafHybridStep4Field .hrsPPHybrid { step4 := some .selectiveKick } cma25
example (c : ComparatorChoice) (d : FullRunDesign) (l : PhaseLeaf) (h : (c == .scratch || !l.namesSteps || d.step4.isNone) = true) :=
  leafHybridStep4Field_of_legacy c d l h
#guard !leafHybridStep4Field .hrsPPHybrid { step4 := some (.catalytic c25e5) } cma25
example : leafHybridStep4Field .hrsPPHybrid { step2 := some .direct } cma25 = true := by leaf_hybrid_step4_field_check
/-- error: submittedComparator := .hrsPPHybrid is refused together with a catalytic or kick `step4` beside a rotations or cma submittedPhaseLeaf (Shor.OptIn.leafHybridStep4Field, R:leaf-design): the leaf covers the hybrid's own Step 4 products, and only a synthesis method on `step4` overrides it there. Use a synthesis method on `step4`, or remove `step4` from submittedFullRunDesign. -/
#guard_msgs in
example : leafHybridStep4Field .hrsPPHybrid { step4 := some (.catalytic c25e5) } cma25 = true := by
  leaf_hybrid_step4_field_check

-- primitive_default_step_check: holds for every pair now; catalyticB2 (either spelling) beside an explicit Ross-Selinger step keeps the line in the document
#guard primitiveDefaultStep rsStep2 .rossSelinger && primitiveDefaultStep { step2 := some .fallback } .catalyticB2
#guard primitiveDefaultStep .reference .catalyticB2 && primitiveDefaultStep step2Cat .catalyticB2
#guard primitiveDefaultStep rsStep2 .catalyticB2 && primitiveDefaultStep { step5 := some .rossSelinger } .catalyticB2
#guard primitiveDefaultStep rsStep2 (PhaseLeaf.effectivePrimitive .rossSelinger .uniform)
#guard primitiveDefaultStep rsStep2 (PhaseLeaf.effectivePrimitive .rossSelinger cma25)
#guard FullRunDesign.qualified.all fun p => primitiveDefaultStep p.1 .catalyticB2
example : primitiveDefaultStep { step2 := some .mixedFallback } .catalyticB2 = true := by primitive_default_step_check
example : primitiveDefaultStep rsStep2 .catalyticB2 = true := by primitive_default_step_check
example (d : FullRunDesign) (p : PrimitiveSynthesis)
    (h : (p != .catalyticB2 || !(d.steps.any fun (_, b) => b == some .rossSelinger)) = true) :=
  primitiveDefaultStep_of_legacy d p h
-- the document keeps the explicit Ross-Selinger step beside catalyticB2 and the uniform leaf (a primitive override)
#guard PhaseLeaf.keepsRossSelingerSteps .catalyticB2 .rotations && PhaseLeaf.keepsRossSelingerSteps .rossSelinger .uniform
  && PhaseLeaf.keepsRossSelingerSteps .rossSelinger cma25 && !PhaseLeaf.keepsRossSelingerSteps .rossSelinger .rotations
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .pp
    (attestFullRun rsStep2 base .semiclassical (PhaseLeaf.keepsRossSelingerSteps .rossSelinger .uniform))).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step2\":{\"backend\":\"ross_selinger\"}},\"qft\":{},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"},\"submitted_primitive\":{\"backend\":\"catalytic-b2\",\"schema\":\"forshor.primitive-selection/v1\",\"scope\":\"pp\"}}"
-- no explicit Ross-Selinger step: the document is the legacy catalyticB2 one, byte for byte
#guard (PhaseLeaf.attestWith .uniform .rossSelinger .pp
    (attestFullRun { step2 := some (.catalytic c25e5) } base .semiclassical (PhaseLeaf.keepsRossSelingerSteps .rossSelinger .uniform))).compress
  == (PrimitiveSynthesis.attest .catalyticB2 .pp (attestFullRun { step2 := some (.catalytic c25e5) } base)).compress
#guard FullRunDesign.qualified.all fun p =>
  (attestFullRun p.1 base .semiclassical true).compress == (attestFullRun p.1 base).compress

-- leaf_declared_semiclassical_check: beside a leaf, the readout refusal names the declared design
#guard leafDeclaredSemiclassical .scratch .reference cma25 .coherent
#guard leafDeclaredSemiclassical .scratch { step2 := some .fallback } .uniform .coherent
#guard leafDeclaredSemiclassical .scratch { step2 := some .fallback } cma25 .semiclassical
#guard leafDeclaredSemiclassical .hrsPPHybrid { synthesis := some .fallback } cma25 .coherent
#guard leafDeclaredSemiclassical .scratch { step2 := some .fallback } cma25 .coherent
#guard leafDeclaredSemiclassical .scratch { exponentRotations := some .fallback } cma25 .coherent
#guard !leafDeclaredSemiclassical .scratch { step4 := some .selectiveKick } cma25 .coherent
example (c : ComparatorChoice) (d : FullRunDesign) (l : PhaseLeaf) (r : SubmissionReadout)
    (h : (!l.namesSteps || semiclassicalOnly c d r) = true) := leafDeclaredSemiclassical_of_legacy c d l r h
example : leafDeclaredSemiclassical .scratch .reference (.rotations .direct) .coherent = true := by
  leaf_declared_semiclassical_check
/-- error: submittedFullRunDesign is refused beside submittedPhaseLeaf on this readout (Shor.OptIn.leafDeclaredSemiclassical, R:semiclassical): the leaf alone is accepted on the coherent readout, but the declared submittedFullRunDesign (its step overrides, QFT families or rotation backends) is a full-run design, which is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign and keep the leaf. On the coherent readout a design on the reference multiplier topology is offered when it chooses synthesis methods, or sets the exponent QFT family or its rotation backend (beside the other QFT families, catalytic phase-product steps and synthesis methods); a selective kick is not offered. -/
#guard_msgs in
example : leafDeclaredSemiclassical .scratch step2Cat cma25 .coherent = true := by leaf_declared_semiclassical_check
-- without a leaf that names the steps the old message decides: the disjunct is false, so `fullRun_semiclassical`
-- is `semiclassicalOnly` exactly
#guard (semiclassicalOnly .scratch step2Cat .coherent || PhaseLeaf.uniform.namesSteps) == semiclassicalOnly .scratch step2Cat .coherent

-- leaf_aqft_check and leaf_aqft_synthesis_check
private def driver : Option AqftDriver := some { work := .directCT 85 }
#guard leafAqft none .uniform && leafAqft (some {}) cma25 && leafAqft driver (.rotations .fallback)
#guard leafAqft driver .uniform && leafAqft driver cma25 && aqftExclusive driver .catalyticB2 && aqftExclusive driver .adaptiveB3
#guard leafAqftSynthesis .scratch none (.rotations .fallback) && leafAqftSynthesis .hrsPPHybrid driver (.rotations .fallback)
#guard leafAqftSynthesis .scratch driver .rotations && leafAqftSynthesis .scratch driver (.rotations .direct)
#guard aqftSynthesis .scratch driver (FullRunDesign.reference.withLeaf (.rotations .direct))
example : leafAqft driver (.rotations .fallback) = true := by leaf_aqft_check
example : leafAqft driver .uniform = true := by leaf_aqft_check
example : leafAqft driver cma25 = true := by leaf_aqft_check
example : leafAqftSynthesis .hrsPPHybrid driver (.rotations .direct) = true := by leaf_aqft_synthesis_check
example : leafAqftSynthesis .scratch driver (.rotations .fallback) = true := by leaf_aqft_synthesis_check

/-! ### The offered leaf menu

`leafAllRules` is every build-time rule `PolicyCheck` decides on a policy with a leaf, with the declared
primitive, comparator, readout, driver and design (`allRules` and the method rules on the declared design,
then the leaf's rules). The menu is the leaf forms beside the shipped template's other defaults, and each
cell's verdict is written down before it is checked. -/

def leafAllRules (p : PrimitiveSynthesis) (l : Option PhaseLeaf) (c : ComparatorChoice)
    (r : SubmissionReadout) (a : Option AqftDriver) (d : FullRunDesign) : Bool :=
  let leaf := l.getD .rotations
  allRules c none .inPlaceMultiply r .oneQubit p d && fallbackExponent d && fallbackNotCatalytic d &&
    comparatorStep4Method c d && aqftExclusive a p && aqftCatalyticStep a d && aqftSynthesis c a d &&
    leafTwice p leaf && leafRest leaf && leafMaxLeafBits leaf && leafUniformCmaStep d leaf &&
    leafAttestable d leaf && leafAqft a leaf && leafAqftSynthesis c a leaf &&
    leafHybridStep4Field c d leaf && primitiveDefaultStep d (PhaseLeaf.effectivePrimitive p leaf) &&
    leafDeclaredSemiclassical c d leaf r && signedProductAqft a leaf && signedProductDesign d leaf

/-- (primitive, leaf, comparator, readout, design, predicted verdict). -/
def leafMenu : List (PrimitiveSynthesis × Option PhaseLeaf × ComparatorChoice × SubmissionReadout × FullRunDesign × Bool) := [
    -- the shipped defaults, the semiclassical readout
    (.rossSelinger, none, .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some .uniform, .scratch, .semiclassical, .reference, true),
    (.catalyticB2, none, .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .mixedFallback), .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .direct), .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some cma25k24, .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some cma25k24fb, .scratch, .semiclassical, .reference, true),
    -- the coherent readout: every leaf form; a declared full-run override is still held to the readout rule
    (.rossSelinger, some .uniform, .scratch, .coherent, .reference, true),
    (.catalyticB2, none, .scratch, .coherent, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .coherent, .reference, true),
    (.rossSelinger, some (.rotations .direct), .scratch, .coherent, .reference, true),
    (.rossSelinger, some cma25, .scratch, .coherent, .reference, true),
    (.rossSelinger, some cma25k24fb, .scratch, .coherent, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .coherent, { step2 := some .fallback }, false),
    (.rossSelinger, some cma25, .scratch, .coherent, step2Cat, false),
    -- beside the HRS-PP-hybrid
    (.rossSelinger, some .uniform, .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some .uniform, .hrsPPHybrid, .coherent, .reference, true),
    (.catalyticB2, none, .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .hrsPPHybrid, .semiclassical, { step4 := some .rossSelinger }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .semiclassical, { step4 := some .rossSelinger }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .coherent, { step4 := some .direct }, true),
    (.rossSelinger, none, .hrsPPHybrid, .semiclassical, { step4 := some .rossSelinger }, true),
    (.rossSelinger, some .uniform, .hrsPPHybrid, .semiclassical, { step4 := some .rossSelinger }, true),
    (.rossSelinger, some (.rotations .fallback), .hrsPPHybrid, .semiclassical, { step2 := some .rossSelinger }, true),
    -- the lift beside the hybrid, on both readouts
    (.catalyticB2, none, .hrsPPHybrid, .semiclassical, { synthesis := some .fallback }, true),
    (.rossSelinger, some .uniform, .hrsPPHybrid, .semiclassical, { synthesis := some .fallback }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .semiclassical, { synthesis := some .fallback }, true),
    (.catalyticB2, none, .hrsPPHybrid, .coherent, { synthesis := some .fallback }, true),
    (.rossSelinger, some .uniform, .hrsPPHybrid, .coherent, { synthesis := some .fallback }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .coherent, { synthesis := some .fallback }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some cma25k24fb, .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some (.rotations .direct), .hrsPPHybrid, .semiclassical, { step4 := some .fallback }, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .semiclassical, step2Cat, true),
    (.rossSelinger, some cma25, .hrsPPHybrid, .semiclassical, { step4 := some (.catalytic c25e5) }, false),
    (.rossSelinger, some cma25, .hrsPPHybrid, .coherent, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .hrsPPHybrid, .coherent, .reference, true),
    (.rossSelinger, some (.rotations .fallback), .hrsPPHybrid, .coherent, { step2 := some .direct }, true),
    -- the lift, and the per-step overrides
    (.rossSelinger, some .uniform, .scratch, .semiclassical, { synthesis := some .fallback }, true),
    (.catalyticB2, none, .scratch, .semiclassical, { synthesis := some .fallback }, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, { synthesis := some .fallback }, true),
    (.adaptiveB3, none, .scratch, .semiclassical, { synthesis := some .fallback }, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .semiclassical, { synthesis := some .direct, step2 := some .mixedFallback }, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, { step2 := some (.catalytic c250e6 (some 12)) }, true),
    (.rossSelinger, some .uniform, .scratch, .semiclassical, { step2 := some (.catalytic c25e5) }, true),
    -- an explicit Ross-Selinger step beside catalyticB2 / uniform is accepted (the document keeps it), as is a method override
    (.rossSelinger, some .uniform, .scratch, .semiclassical, { step2 := some .rossSelinger }, true),
    (.catalyticB2, none, .scratch, .semiclassical, { step2 := some .rossSelinger }, true),
    (.catalyticB2, none, .scratch, .semiclassical, { dataRotations := some .fallback, step5 := some .rossSelinger }, true),
    (.rossSelinger, some .uniform, .scratch, .semiclassical, { step2 := some .fallback }, true),
    (.catalyticB2, none, .scratch, .semiclassical, { step1 := some .direct }, true),
    (.rossSelinger, none, .scratch, .semiclassical, { step2 := some .rossSelinger }, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, { step2 := some .fallback }, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .semiclassical, { step2 := some (.catalytic c25e5) }, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, { dataRotations := some .direct }, true),
    (.rossSelinger, some (.rotations .direct), .scratch, .semiclassical, { workRotations := some .fallback }, true),
    (.rossSelinger, some .uniform, .scratch, .semiclassical, FullRunDesign.quotientExact, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .semiclassical, FullRunDesign.quotientExact, false),
    (.rossSelinger, some cma25, .scratch, .semiclassical, FullRunDesign.quotientExact, false),
    (.rossSelinger, some .uniform, .scratch, .semiclassical, FullRunDesign.splitStep4Kicks, true),
    (.rossSelinger, some cma25, .scratch, .semiclassical, FullRunDesign.splitStep4Kicks, false),
    (.rossSelinger, some cma25, .scratch, .semiclassical, { step2 := some .selectiveKick }, true),
    (.rossSelinger, some (.rotations .fallback), .scratch, .semiclassical, { dataRotations := some .fallback, step2 := some (.catalytic c25e5) }, true),
    -- the signed-product leaf: the reference topology, either readout, the hybrid, a method override on a step
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, .reference, true),
    (.rossSelinger, some .signedProduct, .scratch, .coherent, .reference, true),
    (.rossSelinger, some .signedProduct, .hrsPPHybrid, .semiclassical, .reference, true),
    (.rossSelinger, some .signedProduct, .hrsPPHybrid, .coherent, { step4 := some .rossSelinger }, true),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, { step2 := some .fallback }, true),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, { synthesis := some .fallback }, true),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, step2Cat, false),
    (.rossSelinger, some .signedProduct, .hrsPPHybrid, .semiclassical, { step4 := some (.catalytic c25e5) }, false),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, FullRunDesign.quotientExact, false),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, FullRunDesign.splitStep4Kicks, false),
    (.rossSelinger, some .signedProduct, .scratch, .semiclassical, { multiplier := .splitCompare }, false),
    -- declared twice, and the leaf's own parameters
    (.catalyticB2, some .signedProduct, .scratch, .semiclassical, .reference, false),
    (.adaptiveB3, some .signedProduct, .scratch, .semiclassical, .reference, false),
    (.catalyticB2, some .uniform, .scratch, .semiclassical, .reference, false),
    (.catalyticB2, some .rotations, .scratch, .semiclassical, .reference, true),
    (.adaptiveB3, some cma25, .scratch, .semiclassical, .reference, false),
    (.rossSelinger, some (.cma c25e5 none .fallback), .scratch, .semiclassical, .reference, false),
    (.rossSelinger, some (.cma c25e5 (some 0)), .scratch, .semiclassical, .reference, false)]

#guard leafMenu.all fun (p, l, c, r, d, v) => leafAllRules p l c r none d == v
-- beside the approximate-QFT driver: every leaf form is admitted on the reference route and on the hybrid
-- the driver beside a uniform or cma leaf is accepted, as is either priced primitive beside it
#guard leafAllRules .rossSelinger (some .uniform) .scratch .semiclassical driver .reference
#guard leafAllRules .rossSelinger (some cma25) .scratch .semiclassical driver .reference
#guard leafAllRules .catalyticB2 none .scratch .semiclassical driver .reference
#guard leafAllRules .adaptiveB3 none .scratch .semiclassical driver .reference
#guard leafAllRules .rossSelinger (some (.rotations .fallback)) .scratch .semiclassical driver .reference
#guard leafAllRules .rossSelinger (some (.rotations .fallback)) .hrsPPHybrid .semiclassical driver .reference
#guard leafAllRules .rossSelinger (some (.rotations .fallback)) .hrsPPHybrid .semiclassical driver { step4 := some .rossSelinger }
-- beside the approximate-QFT driver the signed-product leaf is refused, every other form is not (R:signed-product-aqft)
#guard !leafAllRules .rossSelinger (some .signedProduct) .scratch .semiclassical driver .reference
#guard !leafAllRules .rossSelinger (some .signedProduct) .hrsPPHybrid .semiclassical driver .reference
#guard leafAllRules .rossSelinger (some .signedProduct) .scratch .semiclassical (some {}) .reference
#guard signedProductAqft driver (.rotations .fallback) && signedProductAqft driver .uniform && signedProductAqft driver cma25
#guard !signedProductAqft driver .signedProduct && signedProductAqft none .signedProduct
example : signedProductAqft none .signedProduct = true := by signed_product_aqft_check
/-- error: the signed-product submittedPhaseLeaf is refused together with this submittedFullRunDesign (Shor.OptIn.signedProductDesign, R:signed-product-design): the signed-product leaf is priced on the reference multiplier topology and beside no catalytic phase-product step. -/
#guard_msgs in
example : signedProductDesign step2Cat .signedProduct = true := by signed_product_design_check
example : signedProductDesign { step2 := some .fallback } .signedProduct = true := by signed_product_design_check
-- every other leaf form is unaffected by the two rules, for every qualified design
#guard FullRunDesign.qualified.all fun p => signedProductDesign p.1 .uniform && signedProductDesign p.1 cma25
  && signedProductDesign p.1 (.rotations .fallback) && signedProductDesign p.1 .rotations
-- the signed-product leaf is a PhaseProduct leaf: it names no steps, prints its form, is not the default
#guard PhaseLeaf.signedProduct.isSignedProduct && !PhaseLeaf.signedProduct.isDefault && !PhaseLeaf.signedProduct.namesSteps
  && PhaseLeaf.signedProduct.stepBackend?.isNone && PhaseLeaf.signedProduct.rotationMethod?.isNone
#guard PhaseLeaf.signedProduct.json? == some (Lean.Json.mkObj [("schema", "forshor.phase-leaf/v1"), ("form", "signed_product")])
#guard !PhaseLeaf.isSignedProduct .uniform && !PhaseLeaf.isSignedProduct (.rotations .fallback) && !PhaseLeaf.isSignedProduct cma25
#guard (FullRunDesign.qualified.all fun p => p.1.withLeaf .signedProduct == p.1)
-- with no leaf, `leafAllRules` is the earlier rules and `primitiveDefaultStep`: the only refusal a policy without a
-- leaf gains is catalyticB2 beside an explicit Ross-Selinger step
#guard leafMenu.all fun (p, _, c, r, d, _) =>
  leafAllRules p none c r none d == (allRules c none .inPlaceMultiply r .oneQubit p d && fallbackExponent d &&
    fallbackNotCatalytic d && comparatorStep4Method c d && primitiveDefaultStep d p)

-- `uniform` is decided as the legacy `submittedPrimitive := .catalyticB2` is, for every design, comparator,
-- driver and readout: `Shor.OptIn.uniform_decides_as_catalyticB2` (a theorem)
example (d : FullRunDesign) (c : ComparatorChoice) (a : Option AqftDriver) (r : SubmissionReadout) :=
  uniform_decides_as_catalyticB2 d c a r

/-! ### The command-line preconditions -/

-- args: leaf submitted balanced widthTable
#guard (leafOptInRefusal .rotations false false false).isNone
#guard (leafOptInRefusal .uniform false false false).isNone
#guard (leafOptInRefusal (.rotations .fallback) true true false).isNone
#guard (leafOptInRefusal cma25 true true false).isNone
#guard (leafOptInRefusal .signedProduct true true false).isNone
#guard (leafOptInRefusal .signedProduct false true false).isSome
#guard (leafOptInRefusal .signedProduct true true true).isSome
#guard (leafOptInRefusal cma25 false true false).isSome
#guard (leafOptInRefusal (.rotations .direct) true false false).isSome
#guard (leafOptInRefusal cma25k24fb true true true).isSome
-- `uniform` is held to the primitive's precondition, as catalyticB2 is
#guard (optInRefusal .reference (PhaseLeaf.effectivePrimitive .rossSelinger .uniform) false false false false).isSome
#guard (optInRefusal .reference (PhaseLeaf.effectivePrimitive .rossSelinger .uniform) false true true false).isNone

/-! ### PhaseTripleProduct refuses the declaration -/

def submittedPhaseLeaf : PhaseLeaf := .uniform

/-- error: submittedPhaseLeaf is not a PhaseTripleProduct option (deferred, R:leaf-ptp): the PhaseProduct leaf is priced on the PhaseProduct and full order-finding boards only. Use submittedPrimitive on a PhaseTripleProduct policy. -/
#guard_msgs in
run_cmd (refuseOptional (Lean.Name.append `Shor.PhaseLeafTests PhaseLeaf.declaration)
  `ForShor.ShorVerification.Submission.PolicyTests
  s!"{PhaseLeaf.declaration} is not a PhaseTripleProduct option (deferred, R:leaf-ptp): the PhaseProduct leaf is priced on the PhaseProduct and full order-finding boards only. Use submittedPrimitive on a PhaseTripleProduct policy.")

end Shor.PhaseLeafTests

/-! ## The coherent readout's wide offer (`attestableOnWide`, `semiclassicalOnlyWide`, `fallbackExponentOn`)

The twins decide beside the coherent readout what the originals refuse: a synthesis-method design, the exponent
family's rotation backend included. The originals keep their definitions and their tests (above). -/

namespace Shor.CoherentWideTests

open Shor.OptIn

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]

def expRot : FullRunDesign := { exponentRotations := some .fallback }
def expBoth : FullRunDesign := { exponent := some ⟨.rossSelinger, .exact⟩, exponentRotations := some .mixedFallback }

/-- The rules `PolicyCheck` decides on the declared design that the twins change or that guard a method. -/
def coherentRules (c : ComparatorChoice) (d : FullRunDesign) (r : SubmissionReadout) : Bool :=
  attestableOnWide d r && semiclassicalOnlyWide c d r && fallbackExponentOn d r && fallbackNotCatalytic d

-- accepted beside the coherent readout, with either comparator
#guard coherentRules .scratch expRot .coherent && coherentRules .hrsPPHybrid expRot .coherent
#guard coherentRules .scratch expBoth .coherent && coherentRules .hrsPPHybrid expBoth .coherent
#guard coherentRules .scratch { exponentRotations := some .direct, synthesis := some .fallback, step2 := some .direct } .coherent
-- refused beside the semiclassical readout (no exponent QFT there)
#guard !coherentRules .scratch expRot .semiclassical && !coherentRules .hrsPPHybrid expBoth .semiclassical
#guard !fallbackExponentOn expRot .semiclassical && !attestableOnWide expRot .semiclassical
-- the originals still refuse (their completeness theorems stay true)
#guard !attestableOn expRot .coherent && !semiclassicalOnly .scratch expRot .coherent && !fallbackExponent expRot
-- a catalytic exponent family with a rotation method, a kick and a topology are not offered
#guard !coherentRules .scratch { exponent := some ⟨.catalytic, .exact⟩, exponentRotations := some .fallback } .coherent
#guard !coherentRules .scratch { exponentRotations := some .fallback, step4 := some .selectiveKick } .coherent
#guard !coherentRules .scratch { exponentRotations := some .fallback, multiplier := .quotientStream } .coherent
-- the twins are the originals on the semiclassical readout, and extend them
example (d : FullRunDesign) := attestableOnWide_semiclassical d
example (c : ComparatorChoice) (d : FullRunDesign) := semiclassicalOnlyWide_semiclassical c d
example (d : FullRunDesign) := fallbackExponentOn_semiclassical d
example (d : FullRunDesign) (r : SubmissionReadout) (h : attestableOn d r = true) := attestableOnWide_of_legacy d r h
example (c : ComparatorChoice) (d : FullRunDesign) (r : SubmissionReadout) (h : semiclassicalOnly c d r = true) :=
  semiclassicalOnlyWide_of_legacy c d r h
example (d : FullRunDesign) (r : SubmissionReadout) (h : fallbackExponent d = true) := fallbackExponentOn_of_legacy d r h
-- exponent-only and the earlier coherent designs are unchanged
#guard coherentRules .scratch { exponent := some ⟨.catalytic, .exact⟩ } .coherent
#guard FullRunDesign.qualified.all fun p => !coherentOffered p.1
-- the print: the design body beside the coherent readout, nothing beside the semiclassical one
#guard (attestFullRun expRot base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"exponent\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (attestFullRun expRot base .semiclassical).compress == base.compress
#guard (attestFullRun expBoth base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"exponent\":{\"backend\":\"ross_selinger\",\"rotation_backend\":\"mixed_fallback\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},\"schema\":\"forshor.full-run-selection/v1\"}}"
-- every earlier design prints the same on both readouts (the new body is a trailing alternative)
#guard FullRunDesign.qualified.all fun p => (attestFullRun p.1 base .coherent).compress == (attestFullRun p.1 base).compress
#guard (attestFullRun { exponent := some ⟨.catalytic, .exact⟩ } base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"qft\":{\"exponent\":"
     ++ "{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
example : fallbackExponentOn expRot .coherent = true := by fallback_exponent_on_check
/-- error: submittedFullRunDesign is refused (Shor.OptIn.fallbackExponentOn): on the semiclassical readout a full run has no exponent QFT, so a synthesis method on `exponentRotations` names no rotation. Set `readout := .coherent` in submittedDesign, where the exponent register's inverse QFT is a site of the run, or remove it. -/
#guard_msgs in
example : fallbackExponentOn expRot .semiclassical = true := by fallback_exponent_on_check

end Shor.CoherentWideTests

/-! ## The coherent readout's wide offer, part two (`coherentWideOnly`)

The exponent family or its rotation backend with the other families, catalytic phase-product steps and methods.
Beside the semiclassical readout nothing changes. -/

namespace Shor.CoherentWideTests2

open Shor.OptIn

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]
private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩
private def cat : QftChoice := ⟨.catalytic, .exact⟩

def expData : FullRunDesign := { exponent := some cat, data := some cat }
def expStep : FullRunDesign := { exponent := some cat, step2 := some (.catalytic ceil1e3) }
def expStepMethod : FullRunDesign :=
  { exponent := some ⟨.rossSelinger, .exact⟩, step2 := some (.catalytic ceil1e3), step5 := some .fallback,
    synthesis := some .mixedFallback }
def rotStep : FullRunDesign := { exponentRotations := some .fallback, step2 := some (.catalytic ceil1e3) }

def wideRules (c : ComparatorChoice) (d : FullRunDesign) (r : SubmissionReadout) : Bool :=
  attestableOnWide d r && semiclassicalOnlyWide c d r && fallbackExponentOn d r && fallbackNotCatalytic d

-- accepted beside the coherent readout, with either comparator
#guard [expData, expStep, expStepMethod, rotStep].all fun d =>
  wideRules .scratch d .coherent && wideRules .hrsPPHybrid d .coherent
-- refused beside the semiclassical readout, as before
#guard [expData, expStep, expStepMethod, rotStep].all fun d => !attestableOnWide d .semiclassical
-- the originals still refuse the new designs beside the coherent readout
#guard [expData, expStep, expStepMethod, rotStep].all fun d => !attestableOn d .coherent
-- not offered: a topology, a kick, a catalytic family with a rotation method
#guard !wideRules .scratch { expData with multiplier := .splitCompare } .coherent
#guard !wideRules .scratch { expStep with step4 := some .selectiveKick } .coherent
#guard !wideRules .scratch { exponent := some cat, exponentRotations := some .fallback } .coherent
-- the earlier coherent shapes are unchanged
#guard wideRules .scratch { exponent := some cat } .coherent
#guard FullRunDesign.qualified.all fun p => !coherentOffered p.1 || p.1.exponent.isSome
-- the print
#guard (attestFullRun expStep base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"exponent\":{\"backend\":\"catalytic\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
#guard (attestFullRun expStep base .semiclassical).compress == base.compress
#guard (attestFullRun rotStep base .coherent).compress
  == "{\"schema\":\"base\",\"submitted_full_run\":{\"design\":{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"exponent\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"},"
     ++ "\"schema\":\"forshor.full-run-selection/v1\"}}"
/-- error: submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with catalytic phase-product steps, synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), or both, or a selective kick on Step 2 or Step 4 (maxGradientBits 4 to 32) beside synthesis methods, on the reference multiplier topology: remove the multiplier topology, or use a qualified profile. The exponent family and its rotation backend belong to the coherent readout, where the exponent register's inverse QFT is a site of the run: with `readout := .coherent` in submittedDesign they are declared on the reference multiplier topology. -/
#guard_msgs in
example : attestableOnWide expStep .semiclassical = true := by full_run_attestable_check

end Shor.CoherentWideTests2

/-! ## The PhaseTripleProduct policy's leaf (`ptpLeafForm`, `ptpLeafTwice`)

A `rotations` leaf is a PhaseTripleProduct option and prints through `PhaseLeaf.attestWith` with the `ptp` scope;
a `uniform` or `cma` leaf stays refused there. A policy that declares no leaf prints as before. -/

namespace Shor.PTPLeafTests

open Shor.OptIn

private def base : Lean.Json := Lean.Json.mkObj [("schema", Lean.Json.str "base")]
private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩

#guard ptpLeafForm .defaultLeaf && ptpLeafForm (.rotations .rossSelinger)
#guard ptpLeafForm (.rotations .direct) && ptpLeafForm (.rotations .fallback) && ptpLeafForm (.rotations .mixedFallback)
#guard !ptpLeafForm .uniform && !ptpLeafForm (.cma ceil1e3) && !ptpLeafForm (.cma ceil1e3 (some 24) .fallback)
#guard !ptpLeafForm .signedProduct
#guard ptpLeafTwice .rossSelinger (.rotations .fallback) && ptpLeafTwice .catalyticB2 .defaultLeaf
#guard !ptpLeafTwice .catalyticB2 (.rotations .fallback) && !ptpLeafTwice .adaptiveB3 (.rotations .direct)
example : ptpLeafForm (.rotations .fallback) = true := by ptp_leaf_form_check
example : ptpLeafTwice .rossSelinger (.rotations .fallback) = true := by ptp_leaf_twice_check
/-- error: submittedPhaseLeaf is refused on a PhaseTripleProduct policy (Shor.OptIn.ptpLeafForm, R:leaf-ptp): only a rotations leaf is a PhaseTripleProduct option, because it names the rotation method of the leaf phases (rossSelinger, direct, fallback or mixedFallback). A uniform, cma or signedProduct leaf is a PhaseProduct construction, priced on the PhaseProduct and full order-finding boards. Declare `.rotations <method>`, or remove submittedPhaseLeaf. -/
#guard_msgs in
example : ptpLeafForm .uniform = true := by ptp_leaf_form_check
/-- error: submittedPhaseLeaf is refused on a PhaseTripleProduct policy (Shor.OptIn.ptpLeafForm, R:leaf-ptp): only a rotations leaf is a PhaseTripleProduct option, because it names the rotation method of the leaf phases (rossSelinger, direct, fallback or mixedFallback). A uniform, cma or signedProduct leaf is a PhaseProduct construction, priced on the PhaseProduct and full order-finding boards. Declare `.rotations <method>`, or remove submittedPhaseLeaf. -/
#guard_msgs in
example : ptpLeafForm (.cma ceil1e3) = true := by ptp_leaf_form_check
/-- error: submittedPrimitive and submittedPhaseLeaf are both set on a PhaseTripleProduct policy (Shor.OptIn.ptpLeafTwice, R:leaf-twice): each chooses the leaf of the run. Keep one of them. -/
#guard_msgs in
example : ptpLeafTwice .catalyticB2 (.rotations .fallback) = true := by ptp_leaf_twice_check
-- the print: the default leaf prints what the primitive alone printed (byte for byte)
#guard (PhaseLeaf.attestWith .defaultLeaf .rossSelinger .ptp base).compress == base.compress
#guard (PhaseLeaf.attestWith .defaultLeaf .catalyticB2 .ptp base).compress
  == (PrimitiveSynthesis.attest .catalyticB2 .ptp base).compress
#guard (PhaseLeaf.attestWith .defaultLeaf .adaptiveB3 .ptp base).compress
  == (PrimitiveSynthesis.attest .adaptiveB3 .ptp base).compress
-- a rotations leaf adds `submitted_phase_leaf` and no `submitted_primitive`
#guard (PhaseLeaf.attestWith (.rotations .fallback) .rossSelinger .ptp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith (.rotations .mixedFallback) .rossSelinger .ptp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"mixed_fallback\",\"schema\":\"forshor.phase-leaf/v1\"}}"
#guard (PhaseLeaf.attestWith (.rotations .direct) .rossSelinger .ptp base).compress
  == "{\"schema\":\"base\",\"submitted_phase_leaf\":{\"form\":\"rotations\",\"method\":\"direct\",\"schema\":\"forshor.phase-leaf/v1\"}}"
-- the same object the PhaseProduct document prints for that leaf
#guard (PhaseLeaf.attestWith (.rotations .fallback) .rossSelinger .ptp base).compress
  == (PhaseLeaf.attestWith (.rotations .fallback) .rossSelinger .pp base).compress
example : ptpLeafForm .defaultLeaf = true := ptpLeafForm_default
example (m : RotationBackend) : ptpLeafForm (.rotations m) = true := ptpLeafForm_rotations m

end Shor.PTPLeafTests

/-! ## The overflow mode (`submittedOverflow`, ancilla-free lowering; M5)

The shipped template declares no mode, so it is `.grow`, and `.grow` prints the document omission
prints (`OverflowMode.attest`); the rules hold at `.grow` and refuse the named declarations at
`.shave`; the board's AF clause holds for the shipped bands. -/

namespace Shor.ShaveTests

open Shor.ShaveRule

example : PolicySubmission.resolvedOverflow = .grow := rfl
example : PolicySubmission.certificateName = "PolicySubmission.correct" :=
  PolicySubmission.certificateName_of_grow rfl
theorem overflow_attest_grow (out : Lean.Json) : OverflowMode.attest .grow out = out := rfl
#guard (OverflowMode.attest .grow (Lean.Json.mkObj [("a", (1 : Nat))])).compress
  == (Lean.Json.mkObj [("a", (1 : Nat))]).compress
#guard (OverflowMode.attest .shave (Lean.Json.mkObj [])).compress == "{\"submitted_overflow\":\"shave\"}"
#guard shaveSelectiveKick .grow FullRunDesign.splitStep4Kicks
#guard !shaveSelectiveKick .shave FullRunDesign.splitStep4Kicks
#guard shaveSelectiveKick .shave {}
-- lane K: every primitive and the kick-form leaves beside `.shave` on the PP / tree / full boards; PTP keeps Ross–Selinger
#guard shavePrimitive .shave .rossSelinger && shavePrimitive .shave .catalyticB2 && shavePrimitive .shave .adaptiveB3
#guard shavePrimitivePTP .shave .rossSelinger && shavePrimitivePTP .shave .catalyticB2 && !shavePrimitivePTP .shave .adaptiveB3
#guard shaveLeaf .shave .defaultLeaf && shaveLeaf .shave (.rotations .fallback) && shaveLeaf .shave .uniform
example : shaveSelectiveKick .shave FullRunDesign.splitStep4Kicks = false := by decide
example : Shor.Board.shaveObligation PolicySubmission.policy.policy = true := by decide +kernel
-- Round 7 rules (menu PP-10..PP-19): the full run, the hybrid options and the aqft driver.
#guard shaveFullRun .shave .reference && shaveFullRun .shave FullRunDesign.quotientExact
#guard shaveFullRun .shave FullRunDesign.quotientCatalytic && !shaveFullRun .shave { multiplier := .quotientStream }
#guard !shaveFullRun .shave FullRunDesign.splitStep4Kicks && shaveFullRun .grow FullRunDesign.splitStep4Kicks
#guard shaveHybridOption .shave none .inPlaceMultiply .borrowedHelper
-- COMPAT #24: every a = −M route beside `.shave` (a declaration, as at `.grow`)
#guard shaveHybridOption .shave none .leafY .borrowedHelper && shaveHybridOption .shave none .inPlaceMultiply .flagCarry
#guard shaveHybridOption .shave none .leafY .flagCarry && shaveHybridOption .shave none .extendedHalf .borrowedHelper &&
  shaveHybridOption .shave none .partialProductKicks .flagCarry
#guard shaveHybridOption .shave (some { t1 := some (.truncated 85), wide := some 85 }) .inPlaceMultiply .flagCarry
#guard shaveHybridOption .shave (some { t1 := some (.truncated 85) }) .leafY .borrowedHelper
#guard shaveHybridOption .grow none .leafY .flagCarry
#guard shaveAqft .shave .scratch none && shaveAqft .grow .scratch (some {})
#guard shaveAqft .shave .hrsPPHybrid (some { work := .directCT 85 }) && !shaveAqft .shave .scratch (some { work := .directCT 85 })
-- the policy board: J5 + driver (every role choice, as at .grow)
#guard shaveAqftJ5 .shave .scratch (some { work := .directCT 85 }) && shaveAqftJ5 .shave .scratch (some { scratch := .classic 9 }) &&
  shaveAqftJ5 .shave .scratch (some { dataCarry := .arithmeticCT 40 }) && shaveAqftJ5 .shave .scratch (some {})
#guard PolicySubmission.resolvedFullRun == .reference

end Shor.ShaveTests
