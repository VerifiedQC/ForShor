import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.ComparatorChoice
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.Audit

/-!
# The opt-in rules of a submission's design selectors

The rules every submission's selectors (`submittedDesign`, `submittedFullRunDesign`, `submittedPrimitive`,
`submittedComparator`, `submittedHybridApproxCT`, `submittedScaledCatalyticRoute`, `submittedHybridStep3`,
`submittedAqftDriver`, `submittedPhaseLeaf`) are held to,
as plain `Bool`s, with the tactics that decide each in the kernel and refuse with its message. They are properties of
the declarations alone, not of the PhaseProduct construction, so a policy submission (`PolicyCheck.lean`) and a tree
submission (`TreePolicyCheck.lean`) apply the same rules to their own resolved declarations.
-/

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

/-- `R:exclusive`, now discharged for every pair. `catalyticB2` has a deterministic worst-case T and
`adaptiveB3` an expected count, and both are priced on the full order-finding board beside a full-run
design, sharing the run's one phase gradient. An expected count is ranked as an expected count: the
consumer states which kind of number a result's T is, so a primitive is not kept off a ranked board
for having one. What can still refuse `adaptiveB3` is arithmetic, not opt-in: a design whose probe
sites exceed what the pinned atlas certifies at the run's tolerance has no priced circuit, and the
consumer refuses it there by name. Every pair the earlier rules accepted is still accepted
(`exclusive_of_legacy`, `exclusive_adaptiveB3`). -/
def exclusive (_d : _root_.Shor.FullRunDesign) (_p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  true

/-- A full-run design is priced on the semiclassical readout, except an exponent-only design, which
names the coherent readout's exponent QFT (`attestableOn` refuses it on the semiclassical one), and a
design that chooses synthesis methods only (`FullRunDesign.methodsOnly`) with the HRS-PP-hybrid
comparator, whose coherent run prices the methods from the one pool. -/
def semiclassicalOnly (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (r : _root_.Shor.SubmissionReadout) : Bool :=
  d == .reference || r == .semiclassical || d.exponentOnly
    || (c == .hrsPPHybrid && r == .coherent && d.methodsOnly)

/-! ### The coherent readout's wide offer (twins of `attestableOn` and `semiclassicalOnly`)

`attestableOn` and `semiclassicalOnly` keep their definitions, and the four completeness theorems of `PolicyTests`
that read them (`attestableOn_of_exponent_none`, `semiclassicalOnly_of_exponent_none`, `coherent_only_exponentOnly`,
`coherent_only_hybrid`) stay true; `PolicyCheck` and `TreePolicyCheck` decide the `Wide` twins. On the
semiclassical readout a twin is its original. Beside the coherent readout the twins also pass the designs
`coherentOffered` names; which of them a board prices is decided before Lean (the harness gate). -/

/-- The designs offered beside the coherent readout, besides the exponent-only and (with the HRS-PP-hybrid)
methods-only designs of `attestableOn` / `semiclassicalOnly`: the synthesis-method designs of
`FullRunDesign.coherentSynthesisOnly`, and the designs of `FullRunDesign.coherentWideOnly` (the exponent family or its
rotation backend with the other families, catalytic steps and methods), the exponent register's QFT being a site of
that run. -/
def coherentOffered (d : _root_.Shor.FullRunDesign) : Bool := d.coherentSynthesisOnly || d.coherentWideOnly

def attestableOnWide (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout) : Bool :=
  attestableOn d r || (r == .coherent && coherentOffered d)

def semiclassicalOnlyWide (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (r : _root_.Shor.SubmissionReadout) : Bool :=
  semiclassicalOnly c d r || (r == .coherent && coherentOffered d)

theorem attestableOnWide_of_legacy (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout)
    (h : attestableOn d r = true) : attestableOnWide d r = true := by
  unfold attestableOnWide; rw [h]; rfl

theorem attestableOnWide_semiclassical (d : _root_.Shor.FullRunDesign) :
    attestableOnWide d .semiclassical = attestableOn d .semiclassical := by
  unfold attestableOnWide; cases attestableOn d .semiclassical <;> rfl

theorem semiclassicalOnlyWide_of_legacy (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (r : _root_.Shor.SubmissionReadout) (h : semiclassicalOnly c d r = true) : semiclassicalOnlyWide c d r = true := by
  unfold semiclassicalOnlyWide; rw [h]; rfl

theorem semiclassicalOnlyWide_semiclassical (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) :
    semiclassicalOnlyWide c d .semiclassical = semiclassicalOnly c d .semiclassical := by
  unfold semiclassicalOnlyWide; cases semiclassicalOnly c d .semiclassical <;> rfl

#assert_axioms _root_.Shor.OptIn.attestableOnWide_of_legacy
#assert_axioms _root_.Shor.OptIn.attestableOnWide_semiclassical
#assert_axioms _root_.Shor.OptIn.semiclassicalOnlyWide_of_legacy
#assert_axioms _root_.Shor.OptIn.semiclassicalOnlyWide_semiclassical

open Lean Elab Tactic in
elab "full_run_attestable_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused: it is not one of the qualified profiles (Shor.FullRunDesign.qualified), and it cannot be declared as a design body either. A body carries only the data, work and scratch QFT choices with catalytic phase-product steps, synthesis methods (the global synthesis field, the families' rotation backends and the steps' methods rossSelinger, direct, fallback or mixedFallback), or both, or a selective kick on Step 2 or Step 4 (maxGradientBits 4 to 32) beside synthesis methods, on the reference multiplier topology: remove the multiplier topology, or use a qualified profile. The exponent family and its rotation backend belong to the coherent readout, where the exponent register's inverse QFT is a site of the run: with `readout := .coherent` in submittedDesign they are declared on the reference multiplier topology."

open Lean Elab Tactic in
elab "full_run_exclusive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.exclusive). Every pair is qualified by this rule: a primitive whose T is an expected count ranks as one, so if this ever refuses, the rule and the template that calls it disagree."

open Lean Elab Tactic in
elab "full_run_semiclassical_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused: a full run is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign. On the coherent readout a design on the reference multiplier topology is offered when it chooses synthesis methods, or sets the exponent QFT family or its rotation backend (beside the other QFT families, catalytic phase-product steps and synthesis methods); a selective kick is not offered."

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

/-- `R:cmp-approx-inside`, widened (the `On` twin of `comparatorFamilyExact`, which stays as the earlier rule). On
route A (`inPlaceMultiply`, the default) the `a = -M` transform is built in place and is not a member the
`comparator` family's choice reaches as an approximate transform, so an approximate choice on the family is
named; the other routes (B-Y, B-ext, B-pp) build the `a = -M` transform from the family and keep the exact-only
requirement. Every triple the earlier rule accepted is still accepted (`comparatorFamilyExactOn_of_legacy`). -/
def comparatorFamilyExactOn (c : _root_.Shor.ComparatorChoice) (r : _root_.Shor.ScaledCatalyticRoute)
    (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || d.comparator.all (fun q => q.target == .exact || r == .inPlaceMultiply)

theorem comparatorFamilyExactOn_of_legacy (c : _root_.Shor.ComparatorChoice) (r : _root_.Shor.ScaledCatalyticRoute)
    (d : _root_.Shor.FullRunDesign) (h : comparatorFamilyExact c d = true) : comparatorFamilyExactOn c r d = true := by
  cases c
  · rfl
  · have e : (_root_.Shor.ComparatorChoice.hrsPPHybrid == _root_.Shor.ComparatorChoice.scratch) = false := rfl
    unfold comparatorFamilyExact at h; unfold comparatorFamilyExactOn
    rw [e, Bool.false_or] at h ⊢
    cases hc : d.comparator with
    | none => rfl
    | some q =>
      rw [hc] at h
      simp only [Option.all_some] at h ⊢
      rw [h]; rfl

theorem comparatorFamilyExactOn_routeA (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) :
    comparatorFamilyExactOn c .inPlaceMultiply d = true := by
  unfold comparatorFamilyExactOn
  cases c
  · rfl
  · cases d.comparator with
    | none => rfl
    | some q =>
      have e : (_root_.Shor.ScaledCatalyticRoute.inPlaceMultiply == _root_.Shor.ScaledCatalyticRoute.inPlaceMultiply) = true := rfl
      simp only [Option.all_some, e, Bool.or_true]

#assert_axioms _root_.Shor.OptIn.comparatorFamilyExactOn_of_legacy
#assert_axioms _root_.Shor.OptIn.comparatorFamilyExactOn_routeA

/-- `R:cmp-multiplier`. The hybrid replaces the reference multiplier's Steps 3 and 4; it is a
different construction from `quotientStream` and from `splitCompare`. -/
def comparatorMultiplier (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || d.multiplier == .reference

/-- `R:cmp-negation`. The hybrid route prices the default negation only; the `scratch` negation
method adds to the very register the hybrid removes. -/
def comparatorNegation (c : _root_.Shor.ComparatorChoice) (n : _root_.Shor.NegationMethod) : Bool :=
  c == .scratch || n == .oneQubit

/-- `R:exclusive`, the comparator form, discharged for every pair. `catalyticB2` and `adaptiveB3` are
both priced on the hybrid's phase-product sites, sharing the run's one phase gradient; the expected
count `adaptiveB3` carries is ranked as one. Every pair the earlier rule accepted is still accepted
(`comparatorExclusive_of_legacy`, `comparatorExclusive_adaptiveB3`). -/
def comparatorExclusive (_c : _root_.Shor.ComparatorChoice) (_p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  true

/-! The widening, as theorems: each rule admits everything it admitted before, admits `catalyticB2`
with every design and comparator, and now admits `adaptiveB3` with them too. -/

theorem exclusive_of_legacy (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (d == .reference || p == .rossSelinger) = true) : exclusive d p = true := rfl

theorem exclusive_catalyticB2 (d : _root_.Shor.FullRunDesign) : exclusive d .catalyticB2 = true := rfl

theorem exclusive_reference (p : _root_.Shor.PrimitiveSynthesis) : exclusive .reference p = true := rfl

theorem exclusive_adaptiveB3 (d : _root_.Shor.FullRunDesign) : exclusive d .adaptiveB3 = true := rfl

theorem comparatorExclusive_of_legacy (c : _root_.Shor.ComparatorChoice) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (c == .scratch || p == .rossSelinger) = true) : comparatorExclusive c p = true := rfl

theorem comparatorExclusive_catalyticB2 (c : _root_.Shor.ComparatorChoice) :
    comparatorExclusive c .catalyticB2 = true := rfl

theorem comparatorExclusive_adaptiveB3 (c : _root_.Shor.ComparatorChoice) :
    comparatorExclusive c .adaptiveB3 = true := rfl

#assert_axioms _root_.Shor.OptIn.exclusive_of_legacy
#assert_axioms _root_.Shor.OptIn.exclusive_catalyticB2
#assert_axioms _root_.Shor.OptIn.exclusive_reference
#assert_axioms _root_.Shor.OptIn.exclusive_adaptiveB3
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_of_legacy
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_catalyticB2
#assert_axioms _root_.Shor.OptIn.comparatorExclusive_adaptiveB3

/-- `R:cmp-selective-kick`. `selectiveKick` (definition A) on the hybrid's Step 2 and Step 4 products
(root R2, P4a/P4b) is refused with the hybrid comparator: Steps 2 and 4 take a synthesis method there.
Steps 1 and 5 are `R:kick-step`, for every comparator. -/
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

/-- A family's `QftChoice` has the exact target (Ross–Selinger or catalytic, no approximation). -/
def exactTarget (q : Option _root_.Shor.QftChoice) : Bool :=
  q.all fun q => q.target == .exact

theorem exactTarget_of_leavesFamily (q : Option _root_.Shor.QftChoice) (h : leavesFamily q = true) :
    exactTarget q = true := by
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨b, t⟩ := q
    simp only [leavesFamily, exactTarget, Option.all_some, Bool.and_eq_true] at h ⊢
    exact h.2

/-- `R:cmp-approx-stacked`, within one family only. A family whose transforms carry a cutoff is built by that
cutoff, so an APPROXIMATE `QftChoice` on the same family would be a second, different construction of the same
transforms and stays refused. An exact choice (Ross–Selinger or catalytic exact) on a cut family changes
nothing of the cutoff's construction (the slot's cut wins; an exact catalytic family's kept phases are exact
additions into the shared gradient), and is admitted. Across families the two are priced together and admitted.
(`aqftNotStacked` is a separate rule and keeps `leavesFamily`.) Every triple the earlier rule accepted is still
accepted (`approxCTNotStacked_of_legacy`). -/
def approxCTNotStacked (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.HybridApproxCT)
    (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .scratch || a.all fun a =>
    (!a.cutsWork || exactTarget d.work) && (!a.cutsData || exactTarget d.data) &&
      (!a.cutsComparator || exactTarget d.comparator)

theorem approxCTNotStacked_of_legacy (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.HybridApproxCT)
    (d : _root_.Shor.FullRunDesign)
    (h : (c == .scratch || a.all fun a =>
      (!a.cutsWork || leavesFamily d.work) && (!a.cutsData || leavesFamily d.data) &&
        (!a.cutsComparator || leavesFamily d.comparator)) = true) :
    approxCTNotStacked c a d = true := by
  cases c
  · rfl
  · have e : (_root_.Shor.ComparatorChoice.hrsPPHybrid == _root_.Shor.ComparatorChoice.scratch) = false := rfl
    unfold approxCTNotStacked
    rw [e, Bool.false_or] at h ⊢
    cases a with
    | none => rfl
    | some a =>
      simp only [Option.all_some, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact h1.imp id (exactTarget_of_leavesFamily _)
      · exact h2.imp id (exactTarget_of_leavesFamily _)
      · exact h3.imp id (exactTarget_of_leavesFamily _)

#assert_axioms _root_.Shor.OptIn.exactTarget_of_leavesFamily
#assert_axioms _root_.Shor.OptIn.approxCTNotStacked_of_legacy

/-- `R:cmp-route-without-catalytic`. The route builds the comparator's `a = −M` transform under a
catalytic `comparator` family; without one it names nothing. -/
def scaledRouteNeedsCatalytic (r : _root_.Shor.ScaledCatalyticRoute) (d : _root_.Shor.FullRunDesign) : Bool :=
  r == .inPlaceMultiply || d.comparator.any (·.backend == .catalytic)

/-- `R:cmp-route-without-catalytic`, widened (the `On` twin of `scaledRouteNeedsCatalytic`, which stays as the
earlier rule). The route chooses how the comparator's `a = -M` transform is built; beside the HRS-PP-hybrid
comparator that transform exists whether or not the `comparator` QFT family is catalytic, so every route is
named. With the scratch comparator the transform is the `scratch` family's and a non-default route names nothing.
Every triple the earlier rule accepted is still accepted (`scaledRouteOn_of_legacy`; a scratch comparator with a
`comparator` family is refused by `comparatorFamilyNeedsHybrid`). -/
def scaledRouteOn (c : _root_.Shor.ComparatorChoice) (r : _root_.Shor.ScaledCatalyticRoute)
    (d : _root_.Shor.FullRunDesign) : Bool :=
  c == .hrsPPHybrid || scaledRouteNeedsCatalytic r d

theorem scaledRouteOn_of_legacy (c : _root_.Shor.ComparatorChoice) (r : _root_.Shor.ScaledCatalyticRoute)
    (d : _root_.Shor.FullRunDesign) (h : scaledRouteNeedsCatalytic r d = true) : scaledRouteOn c r d = true := by
  unfold scaledRouteOn; rw [h]; exact Bool.or_true _

theorem scaledRouteOn_scratch (r : _root_.Shor.ScaledCatalyticRoute) (d : _root_.Shor.FullRunDesign) :
    scaledRouteOn .scratch r d = scaledRouteNeedsCatalytic r d := rfl

#assert_axioms _root_.Shor.OptIn.scaledRouteOn_of_legacy
#assert_axioms _root_.Shor.OptIn.scaledRouteOn_scratch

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

/-- `R:fallback-exponent`, widened. The exponent family's rotation backend names a rotation only where the exponent
register's inverse QFT is a site of the run: the coherent readout. -/
def fallbackExponentOn (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout) : Bool :=
  fallbackExponent d || r == .coherent

theorem fallbackExponentOn_of_legacy (d : _root_.Shor.FullRunDesign) (r : _root_.Shor.SubmissionReadout)
    (h : fallbackExponent d = true) : fallbackExponentOn d r = true := by
  unfold fallbackExponentOn; rw [h]; rfl

theorem fallbackExponentOn_semiclassical (d : _root_.Shor.FullRunDesign) :
    fallbackExponentOn d .semiclassical = fallbackExponent d := by
  unfold fallbackExponentOn; cases fallbackExponent d <;> rfl

#assert_axioms _root_.Shor.OptIn.fallbackExponentOn_of_legacy
#assert_axioms _root_.Shor.OptIn.fallbackExponentOn_semiclassical

/-- `R:cmp-step4-method`. A synthesis method on Step 4 beside the HRS-PP-hybrid names the hybrid's own Step 4
products (the streamed comparator's two halves), as the step methods on Steps 1, 2 and 5 name its own products
there. Every pair is accepted (`comparatorStep4Method_of_legacy`); a catalytic `step4` is accepted too
(`comparatorCatalyticStep` is discharged), and a kick `step4` is refused by `comparatorSelectiveKick`. -/
def comparatorStep4Method (_c : _root_.Shor.ComparatorChoice) (_d : _root_.Shor.FullRunDesign) : Bool := true

theorem comparatorStep4Method_of_legacy (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (_h : (c == .scratch || !_root_.Shor.RotationBackend.isMethod (d.step4.bind _root_.Shor.PhaseBackend.method?)) = true) :
    comparatorStep4Method c d = true := rfl

#assert_axioms _root_.Shor.OptIn.comparatorStep4Method_of_legacy

open Lean Elab Tactic in
elab "comparator_step4_method_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedComparator := .hrsPPHybrid with this `step4` is refused (Shor.OptIn.comparatorStep4Method, R:cmp-step4-method): this combination is not accepted. See Submission/README.md for the rule."

open Lean Elab Tactic in
elab "fallback_exponent_on_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.fallbackExponentOn): on the semiclassical readout a full run has no exponent QFT, so a synthesis method on `exponentRotations` names no rotation. Set `readout := .coherent` in submittedDesign, where the exponent register's inverse QFT is a site of the run, or remove it."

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
products, with the semiclassical readout and the QFT families on one catalyst register. The rules below
are discharged for every input: beside the HRS-PP-hybrid a catalytic step kicks the hybrid's own Step 1, 2, 4
and 5 products (`comparatorCatalyticStep`), a primitive takes exactly the leaves the step leaves
(`catalyticStepPrimitive`), and a primitive and the global synthesis method partition the run's rotation
sites (`primitiveGlobalSynthesis`). Each is stated against the rule it replaces (`*_of_legacy`). -/

/-- `R:cmp-catalytic-step`, now discharged for every pair. Beside the HRS-PP-hybrid a catalytic phase-product
step names the hybrid's own products of that step: Steps 1, 2 and 5, which the hybrid runs as the reference
multiplier's, and Step 4, the streamed comparator's two halves. The step turns those products' leaves (every
leaf, or those within its `maxLeafBits`) into exact additions into the run's one phase gradient, the gradient
the hybrid's own phases already use, and its allowance is a claim on the one synthesis pool beside the
hybrid's. So the pair is one circuit and is priced as one, on every step. Every pair the earlier rules
accepted is still accepted (`comparatorCatalyticStep_of_legacy`, `comparatorCatalyticStep_of_step4Rule`). -/
def comparatorCatalyticStep (_c : _root_.Shor.ComparatorChoice) (_d : _root_.Shor.FullRunDesign) : Bool :=
  true

theorem comparatorCatalyticStep_of_legacy (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (_h : (c == .scratch || !d.anyCatalyticStep) = true) : comparatorCatalyticStep c d = true := rfl

theorem comparatorCatalyticStep_of_step4Rule (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (_h : (c == .scratch || !_root_.Shor.PhaseBackend.isCatalytic d.step4) = true) :
    comparatorCatalyticStep c d = true := rfl

theorem comparatorCatalyticStep_hrsPPHybrid (d : _root_.Shor.FullRunDesign) :
    comparatorCatalyticStep .hrsPPHybrid d = true := rfl

#assert_axioms _root_.Shor.OptIn.comparatorCatalyticStep_of_legacy
#assert_axioms _root_.Shor.OptIn.comparatorCatalyticStep_of_step4Rule
#assert_axioms _root_.Shor.OptIn.comparatorCatalyticStep_hrsPPHybrid

/-- `R:catalytic-step-primitive`, now discharged for every pair. A catalytic step and a primitive name
disjoint sites of one run: the step takes its own step's leaves (every leaf, or those within its
`maxLeafBits`) and turns them into exact additions into the run's phase gradient, and the primitive
(`catalyticB2`'s kick or `adaptiveB3`'s probe) takes every phase-product leaf rotation that is left,
the residual leaves of a step with a cutoff included. The two partition the leaf rotations, the step's
allowance is a claim on the one pool beside the primitive's, and the gradient is one register sized for
both, so the pair is one circuit and is priced as one. Every pair the earlier rule accepted is still
accepted (`catalyticStepPrimitive_of_legacy`). -/
def catalyticStepPrimitive (_d : _root_.Shor.FullRunDesign) (_p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  true

/-- `R:primitive-global-synthesis`, now discharged for every pair. The primitive (`catalyticB2`'s kick, the
`uniform` PhaseProduct leaf, or `adaptiveB3`'s probe) takes the phase-product leaf rotations of the run, and the
global `synthesis` method takes every other rotation (the designed families' rotations, the readout's
feed-forward phases, the hybrid's own phases). The two partition the run's rotation sites, their allowances are
claims on the one pool, and the primitive's gradient is the run's one gradient, so the pair is one circuit and is
priced as one. Every pair the earlier rules accepted is still accepted (`primitiveGlobalSynthesis_of_legacy`,
`primitiveGlobalSynthesis_of_adaptiveB3Rule`). -/
def primitiveGlobalSynthesis (_d : _root_.Shor.FullRunDesign) (_p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  true

theorem primitiveGlobalSynthesis_of_legacy (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (p == .rossSelinger || !_root_.Shor.RotationBackend.isMethod d.synthesis) = true) :
    primitiveGlobalSynthesis d p = true := rfl

theorem primitiveGlobalSynthesis_of_adaptiveB3Rule (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (p != .adaptiveB3 || !_root_.Shor.RotationBackend.isMethod d.synthesis) = true) :
    primitiveGlobalSynthesis d p = true := rfl

theorem primitiveGlobalSynthesis_catalyticB2 (d : _root_.Shor.FullRunDesign) :
    primitiveGlobalSynthesis d .catalyticB2 = true := rfl

theorem primitiveGlobalSynthesis_adaptiveB3 (d : _root_.Shor.FullRunDesign) :
    primitiveGlobalSynthesis d .adaptiveB3 = true := rfl

#assert_axioms _root_.Shor.OptIn.primitiveGlobalSynthesis_of_legacy
#assert_axioms _root_.Shor.OptIn.primitiveGlobalSynthesis_of_adaptiveB3Rule
#assert_axioms _root_.Shor.OptIn.primitiveGlobalSynthesis_catalyticB2
#assert_axioms _root_.Shor.OptIn.primitiveGlobalSynthesis_adaptiveB3

open Lean Elab Tactic in
elab "comparator_catalytic_step_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid and a catalytic phase-product step are both set, and that pair is not qualified (Shor.OptIn.comparatorCatalyticStep). Every pair is qualified by this rule: the step kicks the hybrid's own Step 1, 2, 4 or 5 products on the run's one gradient, so if this ever refuses, the rule and the template that calls it disagree."


open Lean Elab Tactic in
elab "catalytic_step_primitive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedPrimitive and a catalytic phase-product step are both set, and that pair is not qualified (Shor.OptIn.catalyticStepPrimitive). Every pair is qualified by this rule: the step takes its own leaves and the primitive every leaf rotation left, so if this ever refuses, the rule and the template that calls it disagree."

open Lean Elab Tactic in
elab "primitive_global_synthesis_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedPrimitive and a global synthesis method are both set, and that pair is not qualified (Shor.OptIn.primitiveGlobalSynthesis). Every pair is qualified by this rule: the primitive takes the phase-product leaf rotations and the method every other rotation, so if this ever refuses, the rule and the template that calls it disagree."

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
elab "comparator_family_exact_on_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedFullRunDesign is refused (Shor.OptIn.comparatorFamilyExactOn): beside a catalytic route B-Y, B-ext or B-pp the comparator's a = -M transform is built from the `comparator` QFT family, which is exact only, so a QftChoice on that family needs `target := .exact` there. Use `target := .exact` on the comparator family, or keep route A (the default), and approximate the a = 1 members with submittedHybridApproxCT's cutoffs wide, carry, accum and low."

open Lean Elab Tactic in
elab "comparator_multiplier_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a multiplier topology (Shor.OptIn.comparatorMultiplier): the hybrid replaces Steps 3 and 4 of the reference multiplier and is a different construction from quotientStream and splitCompare. Remove the multiplier topology (and every profile that sets one) from submittedFullRunDesign."

open Lean Elab Tactic in
elab "comparator_negation_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with `negation := .scratch` (Shor.OptIn.comparatorNegation): the hybrid route takes the default negation only. Set `negation := .oneQubit` or delete the line."

open Lean Elab Tactic in
elab "comparator_exclusive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.comparatorExclusive). Every pair is qualified by this rule: a primitive whose T is an expected count ranks as one, so if this ever refuses, the rule and the template that calls it disagree."

open Lean Elab Tactic in
elab "comparator_selective_kick_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedComparator := .hrsPPHybrid is refused together with a selectiveKick phase step (Shor.OptIn.comparatorSelectiveKick): the hybrid route takes a synthesis method (rossSelinger, direct, fallback or mixedFallback) on Step 2 and Step 4, and selectiveKick is not one of them. Use a synthesis method on step2 or step4, or remove selectiveKick from submittedFullRunDesign."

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
  "submittedHybridApproxCT is refused together with an approximate QFT choice on a family it cuts (Shor.OptIn.approxCTNotStacked): a family whose transforms carry a cutoff (t1, t5: work; t2: data; wide, carry, accum, low: comparator) is built by that cutoff, so an approximate QftChoice on the same family would build them twice. Use an exact QftChoice on that family (Ross-Selinger or catalytic), or drop its approximate choice or its cutoffs; across families the two combine."

open Lean Elab Tactic in
elab "scaled_route_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteNeedsCatalytic): it chooses how the comparator's a = -M transform is built under a catalytic `comparator` QFT family, and this design has none. Remove submittedScaledCatalyticRoute (route A is the default), or set the comparator family's backend to `.catalytic`."

open Lean Elab Tactic in
elab "scaled_route_on_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedScaledCatalyticRoute is refused (Shor.OptIn.scaledRouteOn): it chooses how the HRS-PP-hybrid comparator's a = -M transform is built, and this policy keeps the scratch comparator, whose transform is the `scratch` family's. Remove submittedScaledCatalyticRoute (route A is the default), or select submittedComparator := .hrsPPHybrid."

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

/-- `R:exclusive`, the driver form, now discharged for every pair. The driver and a primitive name
disjoint sites of one run: each role the driver approximates rebuilds its family's transforms, whose
kept phases are the driver's own rotations (priced at the run's Ross-Selinger rate, or, for an
`arithmeticCT` role, its table's phase products), and the primitive (`catalyticB2`'s kick or
`adaptiveB3`'s probe) takes the phase-product leaf rotations and the native transforms no role
rebuilds. The driver's allowance is a claim on the one pool beside the primitive's, so the pair is one
circuit and is priced as one. Every pair the earlier rule accepted is still accepted
(`aqftExclusive_of_legacy`). -/
def aqftExclusive (_a : Option _root_.Shor.AqftDriver) (_p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  true

/-! The two widenings, as theorems: each rule admits everything it admitted before, and admits both
priced primitives beside every catalytic step and every driver. -/

theorem catalyticStepPrimitive_of_legacy (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (p == .rossSelinger || !d.anyCatalyticStep) = true) : catalyticStepPrimitive d p = true := rfl

theorem catalyticStepPrimitive_catalyticB2 (d : _root_.Shor.FullRunDesign) :
    catalyticStepPrimitive d .catalyticB2 = true := rfl

theorem catalyticStepPrimitive_adaptiveB3 (d : _root_.Shor.FullRunDesign) :
    catalyticStepPrimitive d .adaptiveB3 = true := rfl

theorem aqftExclusive_of_legacy (a : Option _root_.Shor.AqftDriver) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : ((aqftRoles a).isEmpty || p == .rossSelinger) = true) : aqftExclusive a p = true := rfl

theorem aqftExclusive_catalyticB2 (a : Option _root_.Shor.AqftDriver) : aqftExclusive a .catalyticB2 = true := rfl

theorem aqftExclusive_adaptiveB3 (a : Option _root_.Shor.AqftDriver) : aqftExclusive a .adaptiveB3 = true := rfl

#assert_axioms _root_.Shor.OptIn.catalyticStepPrimitive_of_legacy
#assert_axioms _root_.Shor.OptIn.catalyticStepPrimitive_catalyticB2
#assert_axioms _root_.Shor.OptIn.catalyticStepPrimitive_adaptiveB3
#assert_axioms _root_.Shor.OptIn.aqftExclusive_of_legacy
#assert_axioms _root_.Shor.OptIn.aqftExclusive_catalyticB2
#assert_axioms _root_.Shor.OptIn.aqftExclusive_adaptiveB3

/-- The design names a synthesis method somewhere: the global `synthesis` field, a QFT family's
rotation field, or a step's method (the explicit Ross-Selinger default is not a method). -/
def anySynthesisMethod (d : _root_.Shor.FullRunDesign) : Bool :=
  _root_.Shor.RotationBackend.isMethod d.synthesis
    || d.rotationFamilies.any (fun (_, _, r) => _root_.Shor.RotationBackend.isMethod r)
    || d.steps.any (fun (_, b) => _root_.Shor.RotationBackend.isMethod (b.bind _root_.Shor.PhaseBackend.method?))

/-- `R:aqft-catalytic-step`, discharged for every pair. A catalytic phase-product step and the approximate-QFT
driver name disjoint sites of one run: the driver's cutoffs rebuild the work, dataCarry and scratch transforms (a
role it approximates is refused a second construction by `aqftNotStacked`), and a catalytic step turns the leaves of
its phase-product step into exact additions into the run's phase gradient, which are not those transforms. The
step's allowance and the driver's allowance are both claims on the one synthesis pool, the ledger closing at the
run's δ/2, so the pair is one circuit and is priced as one. Every pair the earlier rule accepted is still accepted
(`aqftCatalyticStep_of_legacy`). -/
def aqftCatalyticStep (_a : Option _root_.Shor.AqftDriver) (_d : _root_.Shor.FullRunDesign) : Bool := true

theorem aqftCatalyticStep_of_legacy (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign)
    (_h : ((aqftRoles a).isEmpty || !d.anyCatalyticStep) = true) : aqftCatalyticStep a d = true := rfl

theorem aqftCatalyticStep_some (a : _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign) :
    aqftCatalyticStep (some a) d = true := rfl

#assert_axioms _root_.Shor.OptIn.aqftCatalyticStep_of_legacy
#assert_axioms _root_.Shor.OptIn.aqftCatalyticStep_some

/-- The synthesis method named on the family of the driver's role (`work`, `dataCarry`, `scratch`) is absent
(`workRotations`, `dataRotations`, `scratchRotations`). -/
def aqftRoleMethodFree (d : _root_.Shor.FullRunDesign) (role : String) : Bool :=
  if role == "work" then !_root_.Shor.RotationBackend.isMethod d.workRotations
  else if role == "dataCarry" then !_root_.Shor.RotationBackend.isMethod d.dataRotations
  else !_root_.Shor.RotationBackend.isMethod d.scratchRotations

/-- `R:aqft-synthesis`, now discharged for every triple. Beside the approximate-QFT driver a synthesis method (the
global `synthesis` field, a QFT family's rotation field, the family the driver rebuilds included, or a step's
method) re-synthesises the rotation sites left after the driver's transforms: on a role the driver approximates
those are the kept phases of the rebuilt transform, elsewhere the native sites. Every site is synthesised once, at
the per-rotation budget of the one pool, on either comparator, so the triple is one circuit and is priced as one.
Every triple the earlier rules accepted is still accepted (`aqftSynthesis_of_legacy`,
`aqftSynthesis_of_roleFamilyRule`). -/
def aqftSynthesis (_c : _root_.Shor.ComparatorChoice) (_a : Option _root_.Shor.AqftDriver)
    (_d : _root_.Shor.FullRunDesign) : Bool :=
  true

theorem aqftSynthesis_of_legacy (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver)
    (d : _root_.Shor.FullRunDesign)
    (_h : ((aqftRoles a).isEmpty || c == .hrsPPHybrid || !anySynthesisMethod d) = true) :
    aqftSynthesis c a d = true := rfl

theorem aqftSynthesis_of_roleFamilyRule (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver)
    (d : _root_.Shor.FullRunDesign)
    (_h : (c == .hrsPPHybrid || (aqftRoles a).all fun (role, _) => aqftRoleMethodFree d role) = true) :
    aqftSynthesis c a d = true := rfl

theorem aqftSynthesis_scratch (a : Option _root_.Shor.AqftDriver) (d : _root_.Shor.FullRunDesign) :
    aqftSynthesis .scratch a d = true := rfl

#assert_axioms _root_.Shor.OptIn.aqftSynthesis_of_legacy
#assert_axioms _root_.Shor.OptIn.aqftSynthesis_of_roleFamilyRule
#assert_axioms _root_.Shor.OptIn.aqftSynthesis_scratch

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
  "submittedAqftDriver and submittedPrimitive are both set, and that pair is not qualified (Shor.OptIn.aqftExclusive). Every pair is qualified by this rule: the driver rebuilds its roles' transforms and the primitive takes every other phase site, so if this ever refuses, the rule and the template that calls it disagree."

open Lean Elab Tactic in
elab "aqft_catalytic_step_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver and a catalytic phase-product step are both set, and that pair is not qualified (Shor.OptIn.aqftCatalyticStep). Every pair is qualified by this rule: the step's allowance and the driver's are claims on one synthesis pool, so if this ever refuses, the rule and the template that calls it disagree."

open Lean Elab Tactic in
elab "aqft_synthesis_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedAqftDriver and a synthesis method are both set, and that pair is not qualified (Shor.OptIn.aqftSynthesis). Every pair is qualified by this rule: the method re-synthesises the rotation sites left after the driver's transforms, at the per-rotation budget of the one pool, so if this ever refuses, the rule and the template that calls it disagree."

/-! ### The PhaseProduct leaf (`submittedPhaseLeaf`)

The leaf applies to every PhaseProduct call of the run: the four steps (except a step the full-run design
sets, which overrides it: `FullRunDesign.withLeaf`), the native QFT twiddle products and the hybrid's product
rows. Each rule below is an existing rule read on the leaf's sites, or a property of the leaf alone, and
each is true for an omitted leaf and for the default one, so a policy that declares nothing is decided
exactly as before. `uniform` is `catalyticB2`: its effective design is the declared one and its primitive is
`catalyticB2` (`PhaseLeaf.effectivePrimitive`), so it is decided as `submittedPrimitive := .catalyticB2` is.

Every earlier rule keeps deciding the declared declarations, overrides included (`attestable`,
`semiclassicalOnlyWide`, the comparator, method and driver rules); the leaf's own sites are decided by the rules
below. They are not a declared full-run design, so the readout rule does not read them and a leaf takes either
readout. `exclusive` and `comparatorExclusive` are discharged for every pair, so they decide nothing about a leaf.

Beside the HRS-PP-hybrid the leaf names every PhaseProduct call by kind, as the global `synthesis` field
does, so it covers the hybrid's own Step 1, 2, 4 and 5 products and product rows. `comparatorCatalyticStep`
(`R:cmp-catalytic-step`) is discharged, so a catalytic step field is accepted beside the hybrid on every step; a
`step4` that names a synthesis method is accepted (`comparatorStep4Method`), and beside a `rotations` or `cma`
leaf a catalytic or kick `step4` is decided by `leafHybridStep4Field`. -/

/-- `R:leaf-twice`. `submittedPrimitive` is the legacy spelling of the `uniform` leaf, so a non-default
primitive and a leaf other than the default choose the PhaseProduct leaf twice. The explicit default leaf
(`.rotations .rossSelinger`) is omission, as every selector's explicit default is. -/
def leafTwice (p : _root_.Shor.PrimitiveSynthesis) (l : _root_.Shor.PhaseLeaf) : Bool :=
  p == .rossSelinger || l.isDefault

/-- `R:leaf-rest`. `rest` synthesises the leaves wider than `maxLeafBits`; without a cutoff there are
none, so a `rest` other than the default names nothing. -/
def leafRest : _root_.Shor.PhaseLeaf → Bool
  | .cma _ none r => r == .rossSelinger
  | _ => true

/-- `R:leaf-max-leaf-bits`. A `cma` leaf's cutoff is at least `1`, as a catalytic step's is
(`PhaseBackend.bodyAdmissible`); checked on the leaf, which also reaches sites no step names. -/
def leafMaxLeafBits : _root_.Shor.PhaseLeaf → Bool
  | .cma _ k _ => k.all (1 ≤ ·)
  | _ => true

/-- `R:catalytic-step-primitive`, the leaf form (`leafUniformCmaStep`). The `uniform` leaf and a catalytic step
override name disjoint leaves (see `catalyticStepPrimitive`), so they are priced together, and a `cma` leaf beside
a catalytic step override is one construction with two ceilings; the rule holds for every leaf. -/
def leafUniformCmaStep (_d : _root_.Shor.FullRunDesign) (_l : _root_.Shor.PhaseLeaf) : Bool := true

theorem leafUniformCmaStep_of_legacy (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf)
    (_h : (!l.isUniform || !d.anyCatalyticStep) = true) : leafUniformCmaStep d l = true := rfl

theorem leafUniformCmaStep_eq (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf) :
    leafUniformCmaStep d l = catalyticStepPrimitive d (_root_.Shor.PhaseLeaf.effectivePrimitive .rossSelinger l) := by
  cases l <;> rfl

/-- `R:leaf-design`. A `rotations` or `cma` leaf is priced on the reference multiplier topology, and every
offered step backend overrides it on its step (a method, `.catalytic` with or without `maxLeafBits`, an
explicit `.rossSelinger`, a `selectiveKick` on Step 2 or Step 4), as a QFT family's rotation backend overrides it on
that family's twiddle products. Refused: a multiplier topology (`quotientStream`, `splitCompare`, and every
qualified profile that sets one). The declared design must still be admissible on its own (`fullRun_attestable`;
a `selectiveKick` on Step 1 or Step 5 is refused by `selectiveKickSteps`), and the readout rules read the declared
design (`semiclassicalOnly`): the leaf's own steps are not a declared full-run design, so the leaf takes either
readout. The default and `uniform` leave the declared design as it is. -/
def leafAttestable (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf) : Bool :=
  !l.namesSteps || d.multiplier == .reference

theorem leafAttestable_iff (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf) :
    leafAttestable d l = true ↔ (l.namesSteps = false ∨ d.multiplier = .reference) := by
  unfold leafAttestable
  cases hm : d.multiplier
  · have e : (_root_.Shor.FullRunMultiplier.reference == _root_.Shor.FullRunMultiplier.reference) = true := rfl
    simp [e]
  · have e : (_root_.Shor.FullRunMultiplier.splitCompare == _root_.Shor.FullRunMultiplier.reference) = false := rfl
    simp [e]
  · have e : (_root_.Shor.FullRunMultiplier.quotientStream == _root_.Shor.FullRunMultiplier.reference) = false := rfl
    simp [e]

/-- The earlier rule, which also refused a `selectiveKick` step beside such a leaf, implies the present one. -/
theorem leafAttestable_of_legacy (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf)
    (h : (!l.namesSteps || (d.multiplier == .reference &&
      !([d.step1, d.step2, d.step4, d.step5].any _root_.Shor.PhaseBackend.isSelectiveKick))) = true) :
    leafAttestable d l = true := by
  unfold leafAttestable
  cases hn : l.namesSteps <;> cases hm : (d.multiplier == .reference) <;> simp_all

/-- `R:leaf-aqft`, the `uniform` and `cma` forms: `aqftExclusive` and `aqftCatalyticStep` read on the leaf's
sites. Both are accepted now (the driver's cutoffs and the leaf's phase-product leaves are disjoint
ledgers, and `aqftExclusive` is discharged for every primitive, the effective one included), so this
rule holds for every leaf (`leafAqft_of_legacy`). -/
def leafAqft (_a : Option _root_.Shor.AqftDriver) (_l : _root_.Shor.PhaseLeaf) : Bool := true

theorem leafAqft_of_legacy (a : Option _root_.Shor.AqftDriver) (l : _root_.Shor.PhaseLeaf)
    (_h : ((aqftRoles a).isEmpty || !(l.isUniform || l.isCma)) = true) : leafAqft a l = true := rfl

#assert_axioms _root_.Shor.OptIn.leafAqft_of_legacy

/-- `R:leaf-aqft`, the `rotations` form: `aqftSynthesis` read on the leaf's sites. A `rotations` leaf names a method
at every PhaseProduct call; beside the driver that is accepted on both routes (the leaf's calls are the
phase-product products and the twiddle products the leaf reaches, whose rotations are synthesised by the method;
`aqftSynthesis` is discharged, the family of a role the driver approximates included). Holds for every leaf
(`leafAqftSynthesis_of_legacy`). -/
def leafAqftSynthesis (_c : _root_.Shor.ComparatorChoice) (_a : Option _root_.Shor.AqftDriver)
    (_l : _root_.Shor.PhaseLeaf) : Bool := true

theorem leafAqftSynthesis_of_legacy (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver)
    (l : _root_.Shor.PhaseLeaf)
    (_h : ((aqftRoles a).isEmpty || c == .hrsPPHybrid || l.rotationMethod?.isNone) = true) :
    leafAqftSynthesis c a l = true := rfl

#assert_axioms _root_.Shor.OptIn.leafAqftSynthesis_of_legacy

/-- `R:leaf-design`, beside the hybrid. With the HRS-PP-hybrid a `rotations` or `cma` leaf covers the hybrid's
own Step 4 products. A `step4` field that names a synthesis method (an explicit Ross-Selinger `step4` included)
overrides the leaf on those products; a catalytic or kick `step4` beside such a leaf stays refused here (a kick
`step4` is also refused by `comparatorSelectiveKick`; `comparatorCatalyticStep` is discharged). Every
declaration the earlier rule (no `step4` at all) accepted is still accepted (`leafHybridStep4Field_of_legacy`). -/
def leafHybridStep4Field (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (l : _root_.Shor.PhaseLeaf) : Bool :=
  c == .scratch || !l.namesSteps || d.step4.all fun b => b.method?.isSome

theorem leafHybridStep4Field_of_legacy (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (l : _root_.Shor.PhaseLeaf) (h : (c == .scratch || !l.namesSteps || d.step4.isNone) = true) :
    leafHybridStep4Field c d l = true := by
  unfold leafHybridStep4Field
  cases hs : d.step4 with
  | none => simp
  | some v =>
    rw [hs] at h
    simp only [Option.isNone_some, Bool.or_false] at h
    simp [h]

#assert_axioms _root_.Shor.OptIn.leafHybridStep4Field_of_legacy

/-! #### The signed-product leaf (`PhaseLeaf.signedProduct`)

The leaf is an additive form: every rule above holds for it as for the default leaf (`leafRules_signedProduct`),
and two rules of its own refuse the pairs it is not priced beside. `signedProduct` is a PhaseProduct construction
with no step backend, so a policy that declares it beside a non-default primitive is refused by `leafTwice`
(`leafTwice_signedProduct`) and a PhaseTripleProduct policy by `ptpLeafForm` (`PTPLeafRule`). -/

/-- `R:signed-product-aqft`. The signed-product leaf is not priced beside an approximate-QFT driver (the driver's
cutoffs and the leaf's product are two constructions of the same register). Holds for every other leaf. -/
def signedProductAqft (a : Option _root_.Shor.AqftDriver) (l : _root_.Shor.PhaseLeaf) : Bool :=
  (_root_.Shor.AqftDriver.canon a).isNone || !l.isSignedProduct

/-- `R:signed-product-design`. The signed-product leaf is priced on the reference multiplication topology and
beside no catalytic phase-product step (a catalytic step is a construction with its own leaves). Holds for every
other leaf. -/
def signedProductDesign (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf) : Bool :=
  !l.isSignedProduct || (d.multiplier == .reference && !d.anyCatalyticStep)

theorem signedProductAqft_of_legacy (a : Option _root_.Shor.AqftDriver) (l : _root_.Shor.PhaseLeaf)
    (h : l.isSignedProduct = false) : signedProductAqft a l = true := by
  simp [signedProductAqft, h]

theorem signedProductDesign_of_legacy (d : _root_.Shor.FullRunDesign) (l : _root_.Shor.PhaseLeaf)
    (h : l.isSignedProduct = false) : signedProductDesign d l = true := by
  simp [signedProductDesign, h]

theorem signedProductAqft_iff (a : Option _root_.Shor.AqftDriver) :
    signedProductAqft a .signedProduct = true ↔ (_root_.Shor.AqftDriver.canon a).isNone = true := by
  simp [signedProductAqft, _root_.Shor.PhaseLeaf.isSignedProduct]

theorem signedProductDesign_iff (d : _root_.Shor.FullRunDesign) :
    signedProductDesign d .signedProduct = true ↔ (d.multiplier == .reference && !d.anyCatalyticStep) = true := by
  simp [signedProductDesign, _root_.Shor.PhaseLeaf.isSignedProduct]

/-- A policy that declares `signedProduct` beside a non-default primitive chooses the leaf twice. -/
theorem leafTwice_signedProduct (p : _root_.Shor.PrimitiveSynthesis) :
    leafTwice p .signedProduct = true ↔ p = .rossSelinger := by
  cases p <;> decide

#assert_axioms _root_.Shor.OptIn.signedProductAqft_of_legacy
#assert_axioms _root_.Shor.OptIn.signedProductDesign_of_legacy
#assert_axioms _root_.Shor.OptIn.signedProductAqft_iff
#assert_axioms _root_.Shor.OptIn.signedProductDesign_iff
#assert_axioms _root_.Shor.OptIn.leafTwice_signedProduct

/-- `R:primitive-default-step`. Beside `catalyticB2` (the `uniform` leaf, either spelling) an explicit
`stepN := some .rossSelinger` is an override of the primitive on that step: the document keeps the line
(`PhaseLeaf.keepsRossSelingerSteps`, `FullRunDesign.bodyBesideLeaf?`), where the legacy `catalyticB2` body
dropped it. A method override beside the primitive keeps its meaning. `p` is the effective primitive
(`PhaseLeaf.effectivePrimitive`). Holds for every pair (`primitiveDefaultStep_of_legacy`). -/
def primitiveDefaultStep (_d : _root_.Shor.FullRunDesign) (_p : _root_.Shor.PrimitiveSynthesis) : Bool := true

theorem primitiveDefaultStep_of_legacy (d : _root_.Shor.FullRunDesign) (p : _root_.Shor.PrimitiveSynthesis)
    (_h : (p != .catalyticB2 || !(d.steps.any fun (_, b) => b == some .rossSelinger)) = true) :
    primitiveDefaultStep d p = true := rfl

#assert_axioms _root_.Shor.OptIn.primitiveDefaultStep_of_legacy

/-- The readout rule beside a leaf that names the steps, with its own message: the leaf alone takes either
readout, and what the readout rule refuses is the declared design. The rule is the wide one
(`semiclassicalOnlyWide`), the one `fullRun_semiclassical` decides. With no such leaf this is `true` and
`fullRun_semiclassical` decides with its message as before; the two together are `semiclassicalOnlyWide`. Every
declaration the earlier rule (`!l.namesSteps || semiclassicalOnly c d r`) accepted is still accepted
(`leafDeclaredSemiclassical_of_legacy`). -/
def leafDeclaredSemiclassical (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (l : _root_.Shor.PhaseLeaf) (r : _root_.Shor.SubmissionReadout) : Bool :=
  !l.namesSteps || semiclassicalOnlyWide c d r

theorem leafDeclaredSemiclassical_of_legacy (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (l : _root_.Shor.PhaseLeaf) (r : _root_.Shor.SubmissionReadout)
    (h : (!l.namesSteps || semiclassicalOnly c d r) = true) : leafDeclaredSemiclassical c d l r = true := by
  unfold leafDeclaredSemiclassical
  cases hn : l.namesSteps
  · rfl
  · rw [hn] at h
    have h' : semiclassicalOnly c d r = true := by simpa using h
    simp [semiclassicalOnlyWide_of_legacy c d r h']

theorem semiclassicalOnly_split (c : _root_.Shor.ComparatorChoice) (d : _root_.Shor.FullRunDesign)
    (l : _root_.Shor.PhaseLeaf) (r : _root_.Shor.SubmissionReadout) :
    ((semiclassicalOnlyWide c d r || l.namesSteps) && leafDeclaredSemiclassical c d l r) = semiclassicalOnlyWide c d r := by
  unfold leafDeclaredSemiclassical; cases semiclassicalOnlyWide c d r <;> cases l.namesSteps <;> rfl

/-- `uniform` with the default primitive is decided by every rule that reads the primitive, and by the leaf
rules, exactly as the legacy `submittedPrimitive := .catalyticB2` with no leaf is. -/
theorem uniform_decides_as_catalyticB2 (d : _root_.Shor.FullRunDesign) (c : _root_.Shor.ComparatorChoice)
    (a : Option _root_.Shor.AqftDriver) (r : _root_.Shor.SubmissionReadout) :
    let rules := fun (p : _root_.Shor.PrimitiveSynthesis) (l : _root_.Shor.PhaseLeaf) =>
      exclusive d p && comparatorExclusive c p && catalyticStepPrimitive d p && primitiveGlobalSynthesis d p
        && aqftExclusive a p && primitiveDefaultStep d (_root_.Shor.PhaseLeaf.effectivePrimitive p l)
        && leafTwice p l && leafRest l && leafMaxLeafBits l && leafUniformCmaStep d l && leafAttestable d l
        && leafAqft a l && leafAqftSynthesis c a l && leafHybridStep4Field c d l
        && (semiclassicalOnlyWide c d r || l.namesSteps) && leafDeclaredSemiclassical c d l r
    rules .rossSelinger .uniform = rules .catalyticB2 (.rotations .rossSelinger) := by
  intro rules
  simp only [rules, exclusive, comparatorExclusive, catalyticStepPrimitive, primitiveGlobalSynthesis,
    aqftExclusive, leafTwice, leafRest, leafMaxLeafBits, leafUniformCmaStep, leafAttestable, leafAqft,
    leafAqftSynthesis, leafHybridStep4Field, leafDeclaredSemiclassical, _root_.Shor.PhaseLeaf.effectivePrimitive,
    _root_.Shor.PhaseLeaf.isDefault,
    _root_.Shor.PhaseLeaf.namesSteps, _root_.Shor.PhaseLeaf.stepBackend?]
  have h₃ : (_root_.Shor.PrimitiveSynthesis.rossSelinger == .rossSelinger) = true := rfl
  have h₄ : (_root_.Shor.PrimitiveSynthesis.catalyticB2 == .rossSelinger) = false := rfl
  simp only [h₃, h₄, Bool.or_true, Bool.or_false, Bool.true_and, Bool.and_true]

#assert_axioms _root_.Shor.OptIn.leafDeclaredSemiclassical_of_legacy
#assert_axioms _root_.Shor.OptIn.semiclassicalOnly_split
#assert_axioms _root_.Shor.OptIn.uniform_decides_as_catalyticB2

/-- Every rule of the leaf family above, and the two of its own, hold for the signed-product leaf when it is
declared alone: no catalytic step, the reference topology, no driver, the default primitive, either readout. -/
theorem leafRules_signedProduct (d : _root_.Shor.FullRunDesign) (c : _root_.Shor.ComparatorChoice)
    (r : _root_.Shor.SubmissionReadout) (hd : (d.multiplier == .reference && !d.anyCatalyticStep) = true) :
    leafTwice .rossSelinger .signedProduct && leafRest .signedProduct && leafMaxLeafBits .signedProduct
      && leafUniformCmaStep d .signedProduct && leafAttestable d .signedProduct
      && leafAqft none .signedProduct && leafAqftSynthesis c none .signedProduct
      && leafHybridStep4Field c d .signedProduct && leafDeclaredSemiclassical c d .signedProduct r
      && signedProductAqft none .signedProduct && signedProductDesign d .signedProduct = true := by
  have h1 : leafTwice .rossSelinger .signedProduct = true := by decide
  simp [h1, leafRest, leafMaxLeafBits, leafUniformCmaStep, leafAttestable, leafAqft, leafAqftSynthesis,
    leafHybridStep4Field, leafDeclaredSemiclassical, signedProductAqft, signedProductDesign,
    _root_.Shor.AqftDriver.canon, _root_.Shor.PhaseLeaf.isSignedProduct, _root_.Shor.PhaseLeaf.namesSteps,
    _root_.Shor.PhaseLeaf.stepBackend?, hd]

/-- Every leaf rule holds for the default leaf, whatever the other declarations. -/
theorem leafRules_default (p : _root_.Shor.PrimitiveSynthesis) (d : _root_.Shor.FullRunDesign)
    (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) (r : _root_.Shor.SubmissionReadout) :
    leafTwice p (.rotations .rossSelinger) && leafRest (.rotations .rossSelinger) && leafMaxLeafBits (.rotations .rossSelinger)
      && leafUniformCmaStep d (.rotations .rossSelinger) && leafAttestable d (.rotations .rossSelinger)
      && leafAqft a (.rotations .rossSelinger)
      && leafAqftSynthesis c a (.rotations .rossSelinger) && leafHybridStep4Field c d (.rotations .rossSelinger)
      && leafDeclaredSemiclassical c d (.rotations .rossSelinger) r = true := by
  simp [leafTwice, leafRest, leafMaxLeafBits, leafUniformCmaStep, leafAttestable,
    leafAqft, leafAqftSynthesis, leafHybridStep4Field, leafDeclaredSemiclassical,
    _root_.Shor.PhaseLeaf.isDefault,
    _root_.Shor.PhaseLeaf.namesSteps, _root_.Shor.PhaseLeaf.stepBackend?]

#assert_axioms _root_.Shor.OptIn.leafUniformCmaStep_of_legacy
#assert_axioms _root_.Shor.OptIn.leafUniformCmaStep_eq
#assert_axioms _root_.Shor.OptIn.leafRules_default
#assert_axioms _root_.Shor.OptIn.leafRules_signedProduct
#assert_axioms _root_.Shor.OptIn.leafAttestable_iff
#assert_axioms _root_.Shor.OptIn.leafAttestable_of_legacy
#assert_axioms _root_.Shor.FullRunDesign.body?_eq_none_of_step2
#assert_axioms _root_.Shor.FullRunDesign.body?_of_synthesisWithKicks
#assert_axioms _root_.Shor.FullRunDesign.body?_eq_none_of_step1_kick
#assert_axioms _root_.Shor.FullRunDesign.body?_eq_none_of_step5_kick
#assert_axioms _root_.Shor.FullRunDesign.body?_eq_none_of_catalytic_step2_kick_step4
#assert_axioms _root_.Shor.FullRunDesign.jsonWithKicks_of_no_kick

open Lean Elab Tactic in
elab "leaf_twice_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedPrimitive and {_root_.Shor.PhaseLeaf.declaration} are both set (Shor.OptIn.leafTwice, R:leaf-twice): each chooses the PhaseProduct leaf of the run, and submittedPrimitive := .catalyticB2 is the legacy spelling of {_root_.Shor.PhaseLeaf.declaration} := .uniform. Keep one of them."

open Lean Elab Tactic in
elab "leaf_rest_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"{_root_.Shor.PhaseLeaf.declaration} is refused (Shor.OptIn.leafRest, R:leaf-rest): `rest` synthesises the leaves wider than `maxLeafBits`, and without `maxLeafBits` every leaf is catalytic, so `rest` names nothing. Declare `maxLeafBits` (`.cma ceiling (some k) rest`), or drop `rest`."

open Lean Elab Tactic in
elab "leaf_max_leaf_bits_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"{_root_.Shor.PhaseLeaf.declaration} is refused (Shor.OptIn.leafMaxLeafBits, R:leaf-max-leaf-bits): a cma leaf's `maxLeafBits` must be at least 1."

open Lean Elab Tactic in
elab "leaf_uniform_cma_step_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedPhaseLeaf with this catalytic step is refused (Shor.OptIn.leafUniformCmaStep, R:catalytic-step-primitive): this combination is not accepted. See Submission/README.md for the rule."

open Lean Elab Tactic in
elab "leaf_attestable_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"{_root_.Shor.PhaseLeaf.declaration} is refused together with this submittedFullRunDesign (Shor.OptIn.leafAttestable, R:leaf-design): a rotations or cma leaf is priced on the reference multiplier topology. Remove the multiplier topology (and every profile that sets one), or the leaf. Every step backend and every QFT family's rotation backend overrides the leaf on its own sites."

open Lean Elab Tactic in
elab "leaf_hybrid_step4_field_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedComparator := .hrsPPHybrid is refused together with a catalytic or kick `step4` beside a rotations or cma {_root_.Shor.PhaseLeaf.declaration} (Shor.OptIn.leafHybridStep4Field, R:leaf-design): the leaf covers the hybrid's own Step 4 products, and only a synthesis method on `step4` overrides it there. Use a synthesis method on `step4`, or remove `step4` from submittedFullRunDesign."

open Lean Elab Tactic in
elab "primitive_default_step_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedPrimitive with this step is refused (Shor.OptIn.primitiveDefaultStep, R:primitive-default-step): this combination is not accepted. See Submission/README.md for the rule."

open Lean Elab Tactic in
elab "leaf_declared_semiclassical_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedFullRunDesign is refused beside {_root_.Shor.PhaseLeaf.declaration} on this readout (Shor.OptIn.leafDeclaredSemiclassical, R:semiclassical): the leaf alone is accepted on the coherent readout, but the declared submittedFullRunDesign (its step overrides, QFT families or rotation backends) is a full-run design, which is priced on the semiclassical readout. Set `readout := .semiclassical` in submittedDesign, or remove submittedFullRunDesign and keep the leaf. On the coherent readout a design on the reference multiplier topology is offered when it chooses synthesis methods, or sets the exponent QFT family or its rotation backend (beside the other QFT families, catalytic phase-product steps and synthesis methods); a selective kick is not offered."

open Lean Elab Tactic in
elab "leaf_aqft_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedAqftDriver with this submittedPhaseLeaf is refused (Shor.OptIn.leafAqft, R:leaf-aqft): this combination is not accepted. See Submission/README.md for the rule."

open Lean Elab Tactic in
elab "leaf_aqft_synthesis_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedAqftDriver with this rotations submittedPhaseLeaf is refused (Shor.OptIn.leafAqftSynthesis, R:leaf-aqft): this combination is not accepted. See Submission/README.md for the rule."

open Lean Elab Tactic in
elab "signed_product_aqft_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedAqftDriver with the signed-product {_root_.Shor.PhaseLeaf.declaration} is refused (Shor.OptIn.signedProductAqft, R:signed-product-aqft): the signed-product leaf is not priced beside an approximate-QFT driver. Remove one of them."

open Lean Elab Tactic in
elab "signed_product_design_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"the signed-product {_root_.Shor.PhaseLeaf.declaration} is refused together with this submittedFullRunDesign (Shor.OptIn.signedProductDesign, R:signed-product-design): the signed-product leaf is priced on the reference multiplier topology and beside no catalytic phase-product step."

end Shor.OptIn
