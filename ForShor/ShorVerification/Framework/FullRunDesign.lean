import Lean.Data.Json

namespace Shor

open Lean (Json)

/-! # The full-run design surface

This mirrors the consumer's design surface field for field, so the *type* is
orthogonal: any combination of multiplier, per-family QFT choice, per-family rotation backend
and per-step phase backend is expressible.

The *accepted set* is deliberately narrower than the type. `FullRunDesign.qualified` lists the
eight selections that have been qualified, and `FullRunDesign.label?` is `none` for everything
else. The policy check (`PolicyCheck.fullRun_attestable`) refuses at build time anything that is
neither labelled nor serializable by `body?`. Widening the accepted set is a separate change that
needs a price path and a per-point witness; it is not done here.
-/

inductive FullRunMultiplier where
  | reference | splitCompare | quotientStream
  deriving BEq

inductive QftBackend where
  | rossSelinger | catalytic
  deriving BEq

/-- Mirrors the consumer's QFT backend label. These two strings are the consumer's `BACKENDS`
    (`evaluation/export_v2/qft_overlay.py`); anything else is refused there by name. -/
def QftBackend.label : QftBackend → String
  | .rossSelinger => "ross_selinger"
  | .catalytic => "catalytic"

/-- An exact positive decimal smaller than one, serialized without a floating conversion.
    Mirrors the consumer's error-ceiling field. -/
structure ErrorCeiling where
  units : Nat
  scale : Nat
  positive : 0 < units
  belowOne : units < 10 ^ scale
  scaleBound : scale ≤ 60

/-- The ceiling in lowest terms: trailing zeros of `units` are moved into `scale`, so `250e-6` and
    `25e-5` (the same number) become the same pair. Structural on `scale`, and `units < 10 ^ scale`
    keeps `scale ≥ 1` throughout. -/
def ErrorCeiling.canon : Nat → Nat → Nat × Nat
  | 0, u => (u, 0)
  | s + 1, u => if u != 0 && u % 10 == 0 then ErrorCeiling.canon s (u / 10) else (u, s + 1)

/-- Equality of the numbers: ceilings are compared in lowest terms, so `250e-6` is `25e-5`. The
    remaining fields are proofs, so by proof irrelevance two ceilings with the same value are
    equal; comparing the proofs would be both impossible to derive and meaningless. -/
instance : BEq ErrorCeiling where
  beq a b := ErrorCeiling.canon a.scale a.units == ErrorCeiling.canon b.scale b.units

inductive QftTarget where
  | exact | approximate (ceiling : ErrorCeiling)
  deriving BEq

structure QftChoice where
  backend : QftBackend
  target : QftTarget
  deriving BEq

/-- Byte for byte the consumer's per-family QFT choice. This shape *is* the
    contract the consumer parses: `evaluation/export_v2/qft_overlay.py` `parse_design` accepts
    exactly `{"backend", "target"}` plus `"max_error"` iff the target is `"approximate"`, and the
    ceiling is spelled `<units>e-<scale>` in lowest terms (`250e-6` is written `25e-5`) because `parse_max_error` accepts that form and
    nothing else -- not a float, not `1.5e-6`, not `1E-6`. Serializing the ceiling through a
    floating conversion would be refused there, so it is written out of `Nat`s. -/
def QftChoice.json (q : QftChoice) : Json :=
  let common := [("backend", Json.str q.backend.label)]
  match q.target with
  | .exact => Json.mkObj (common ++ [("target", Json.str "exact")])
  | .approximate e => Json.mkObj (common ++ [("target", Json.str "approximate"),
      ("max_error", Json.str s!"{(ErrorCeiling.canon e.scale e.units).1}e-{(ErrorCeiling.canon e.scale e.units).2}")])

/-- The leaf shell a selective kick acts inside: the research route's signed product.
The board's own leaf product is not offered for kicks. -/
inductive KickShell where
  | signedProduct
  deriving BEq, DecidableEq, Repr

/-- The parameters of `PhaseBackend.selectiveKick`, as in the research contract
(`forshor.design-local/v1`, `phase_product.step2|step4`): `maxGradientBits` (offered 4..32, default
32; `PolicyCheck`'s `selectiveKickGradientBits` refuses anything else) and the leaf shell. The
defaults are the values the qualified `split-step4-kicks*` profiles always meant. -/
structure SelectiveKick where
  maxGradientBits : Nat := 32
  shell : KickShell := .signedProduct
  deriving BEq, DecidableEq, Repr

/-- The phase-product route for one step. Named as in the consumer's per-step backend field.

`selectiveKick` is the research route (definition A): at each policy leaf of an
uncontrolled, fixed-coefficient Step 2 or Step 4 product, a product-bit turn within the site's
Ross–Selinger allowance of a short dyadic grid point (at most `maxGradientBits` bits) is applied by a
constant kick into a shared phase gradient instead of a synthesised rotation; every other turn keeps
its rotation. Steps 1 and 5 are out of its scope (controlled, round-dependent angles). Its parameter
defaults, so `.selectiveKick` is `.selectiveKick {}`.

`catalytic` carries the step's declared error ceiling, in the same exact form as a QFT family's
ceiling; it is compared as a number, so `250e-6` equals `25e-5`. Its optional `maxLeafBits` is the
step's declared leaf-width cutoff: with it the step is priced by the per-shape rule (leaf shapes of
at most `maxLeafBits` bits catalytic, each with its own guard; the wider ones keep their
rotations), and without it by the single-shape rule. It is at least `1`.

`rossSelinger`, `fallback`, `direct` and `mixedFallback` are synthesis methods for the step's own
rotations (`PhaseBackend.method?`); `selectiveKick` and `catalytic` are constructions. -/
inductive PhaseBackend where
  | rossSelinger | fallback | selectiveKick (kick : SelectiveKick := {})
  | catalytic (ceiling : ErrorCeiling) (maxLeafBits : Option Nat := none)
  | direct | mixedFallback
  deriving BEq

/-- The step's backend is a selective kick, whatever its parameters. -/
def PhaseBackend.isSelectiveKick : Option PhaseBackend → Bool
  | some (.selectiveKick _) => true
  | _ => false

/-- Every selective kick's `maxGradientBits` on this step lies in the offered range 4..32. -/
def PhaseBackend.kickBitsOffered : Option PhaseBackend → Bool
  | some (.selectiveKick k) => 4 ≤ k.maxGradientBits && k.maxGradientBits ≤ 32
  | _ => true

/-- How a site's synthesised rotations are synthesised: a QFT family's (`<family>Rotations`), a
phase-product step's (through `PhaseBackend.method?`) or every site's (the global `synthesis`).

* `rossSelinger`: the board's formula (the default).
* `fallback`: KLMPP 2023 fallback synthesis (a projective-rotation word, one measured ancilla, and a
  classically controlled fallback word on failure); its T is an expectation.
* `mixedFallback`: KLMPP 2023 mixed fallback, a random mixture of fallback protocols drawn afresh at
  every site on every shot; its T is an expectation.
* `direct`: a certified Ross–Selinger word per angle, priced by its measured mean T per angle.

The circuit is unchanged; the two fallback methods are channels with one measured ancilla, and apply
only where a rotation is uncontrolled after its And, which is how every board rotation is built. -/
inductive RotationBackend where
  | rossSelinger | fallback | direct | mixedFallback
  deriving BEq

/-- The synthesis-method name. It is `RotationBackend`, not a second type. -/
abbrev SynthesisMethod := RotationBackend

/-- The consumer's `rotation_backend` / step `backend` / `synthesis.global` label. -/
def RotationBackend.label : RotationBackend → String
  | .rossSelinger => "ross_selinger"
  | .fallback => "fallback"
  | .direct => "direct"
  | .mixedFallback => "mixed_fallback"

/-- The value is a synthesis method other than the default (`fallback`, `direct`, `mixedFallback`). -/
def RotationBackend.isMethod : Option RotationBackend → Bool
  | some .fallback | some .direct | some .mixedFallback => true
  | _ => false

/-- The synthesis method a step backend names, or `none` for a construction (`selectiveKick`,
`catalytic`). -/
def PhaseBackend.method? : PhaseBackend → Option RotationBackend
  | .rossSelinger => some .rossSelinger
  | .fallback => some .fallback
  | .direct => some .direct
  | .mixedFallback => some .mixedFallback
  | _ => none

/-- A typed full-run selection, separate from the table policy and standalone synthesis.
    The submitter *declares* the choice: this repository checks its type and which combinations it
    admits, not that a circuit realises it. The consumer prices and checks the circuit, and a
    separate circuit checker must qualify the implementation. Nothing here is a Lean proof about
    the circuit. -/
structure FullRunDesign where
  multiplier : FullRunMultiplier := .reference
  data : Option QftChoice := none
  work : Option QftChoice := none
  scratch : Option QftChoice := none
  exponent : Option QftChoice := none
  dataRotations : Option RotationBackend := none
  workRotations : Option RotationBackend := none
  scratchRotations : Option RotationBackend := none
  exponentRotations : Option RotationBackend := none
  step1 : Option PhaseBackend := none
  step2 : Option PhaseBackend := none
  step4 : Option PhaseBackend := none
  step5 : Option PhaseBackend := none
  /-- The `comparator` QFT family: the transforms of the HRS-PP-hybrid comparator (`wide`,
      `accum`, the Step 3 dataCarry translation, `lowWork` including the `a = −M` transform).
      It names a site only with `submittedComparator := .hrsPPHybrid`; the scratch comparator's
      transform is the `scratch` family. Last, and `none` by default, so every existing value,
      constructor and serialization is unchanged when it is absent. -/
  comparator : Option QftChoice := none
  /-- The rotation backend of the `comparator` family. Like `comparator`, it names a site only
      with `submittedComparator := .hrsPPHybrid`. Last, and `none` by default. -/
  comparatorRotations : Option RotationBackend := none
  /-- The global synthesis method: every synthesised rotation of the run that no per-site field
      names takes it (the readout's feed-forward phases and a catalyst's preparation included;
      beside the HRS-PP-hybrid, every rotation of the hybrid that its family fields do not name).
      Last, and `none` by default, so every existing value and serialization is unchanged. -/
  synthesis : Option RotationBackend := none
  deriving BEq

/-- No selection at all. For the consumer this is "no compiled selection", *not* an empty
    design record: the empty selection is not a design. `compiledSelection?` below keeps that
    asymmetry, so this value never reaches the document as a design object. -/
def FullRunDesign.reference : FullRunDesign := {}

private def ceil25e5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩
private def exactDirect : QftChoice := ⟨.rossSelinger, .exact⟩
private def bandedDirect : QftChoice := ⟨.rossSelinger, .approximate ceil25e5⟩
private def apxCatalytic : QftChoice := ⟨.catalytic, .approximate ceil25e5⟩

def FullRunDesign.quotientExact : FullRunDesign :=
  { multiplier := .quotientStream, data := some exactDirect, work := some exactDirect }

def FullRunDesign.quotientCatalytic : FullRunDesign :=
  { multiplier := .quotientStream, data := some apxCatalytic, work := some apxCatalytic }

def FullRunDesign.quotientBandedDataCatalyticWork : FullRunDesign :=
  { multiplier := .quotientStream, data := some bandedDirect, work := some apxCatalytic }

def FullRunDesign.quotientFallbackDataCatalyticWork : FullRunDesign :=
  { FullRunDesign.quotientBandedDataCatalyticWork with dataRotations := some .fallback }

def FullRunDesign.quotientStep2Fallback : FullRunDesign :=
  { FullRunDesign.quotientCatalytic with step2 := some .fallback }

def FullRunDesign.splitStep4Kicks : FullRunDesign :=
  { multiplier := .splitCompare, data := some apxCatalytic, work := some apxCatalytic,
    scratch := some apxCatalytic, step4 := some .selectiveKick }

def FullRunDesign.splitStep2FallbackStep4Kicks : FullRunDesign :=
  { FullRunDesign.splitStep4Kicks with step2 := some .fallback }

/-- The qualified selections, in the order they were qualified, each with the profile name the
    document declares. A well-typed design that is not on this list is refused, never priced and
    never labelled. -/
def FullRunDesign.qualified : List (FullRunDesign × String) :=
  [(.reference, "reference"),
   (.quotientExact, "quotient-exact"),
   (.quotientCatalytic, "quotient-catalytic"),
   (.quotientBandedDataCatalyticWork, "quotient-banded-data-catalytic-work"),
   (.quotientFallbackDataCatalyticWork, "quotient-fallback-data-catalytic-work"),
   (.quotientStep2Fallback, "quotient-step2-fallback"),
   (.splitStep4Kicks, "split-step4-kicks"),
   (.splitStep2FallbackStep4Kicks, "split-step2-fallback-step4-kicks")]

/-- `some` exactly for a qualified selection. `none` means "well typed but not qualified":
    the caller refuses, and must not fall back to a neighbouring profile. -/
def FullRunDesign.label? (d : FullRunDesign) : Option String :=
  (FullRunDesign.qualified.find? fun p => p.1 == d).map Prod.snd

/-- The compiled selection, mirroring the consumer's: `none` is "no design at
    all", which is what `reference` means. A caller merging a `submitted_full_run` key must
    branch on this rather than on the record's contents, so that the default emits no key
    instead of an empty design object. -/
def FullRunDesign.compiledSelection? (d : FullRunDesign) : Option FullRunDesign :=
  if d == FullRunDesign.reference then none else some d

/-! ## The design body

A qualified selection is declared by its profile label. A well-typed selection that is *not*
qualified has no label, and rather than naming nothing it declares its own design BODY: the
serialization below, inside the envelope the compiled exports already use.

Only the QFT BACKEND AXIS and catalytic phase-product steps are serialized -- the four families'
`backend`/`target` choices and, for a step set to `.catalytic`, its declared ceiling under
`phase_product`, on the reference topology. `modmul` and the per-family `rotation_backend` are
deliberately NOT emitted, because the consumer refuses both by name
(`evaluation/export_v2/full_run_design.py`: the topology gate and the `rotation_backend`
refusal), and no other phase-product route is carried either. Emitting them would turn a
priceable design into a refusal. (A synthesis design is the one exception: it has its own body,
`jsonWithSynthesis` below, which the consumer splits off and prices.)
-/

/-- The QFT backend axis alone: no multiplier topology, no per-family rotation backend, no
    phase-product step and no `exponent` family. The `exponent` family is excluded because a
    full-run design is priced on the semiclassical readout, which has no exponent register, so an
    exponent QFT choice would declare a choice that cannot take effect. `body?` uses the wider
    `qftOnlyExceptSteps` below, which also admits default and catalytic steps.

    A design setting anything `json` does not serialize must NOT be serialized, and `body?` below
    is the only way to reach `json` for that reason. The consumer reads an absent `modmul` as the reference topology
    (`full_run_design.py` `_design_of_body`: `body.get(MULTIPLIER_KEY) or MULTIPLIER_REFERENCE`),
    so emitting a body for a `quotientStream` design would price a quotient-stream run on
    REFERENCE-topology numbers -- the silent default the release forbids. It is refused at build time
    (`PolicyCheck.fullRun_attestable`) instead. -/
def FullRunDesign.qftOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.exponent.isNone
    && d.dataRotations.isNone && d.workRotations.isNone
    && d.scratchRotations.isNone && d.exponentRotations.isNone
    && d.step1.isNone && d.step2.isNone && d.step4.isNone && d.step5.isNone
    && d.comparatorRotations.isNone && d.synthesis.isNone

/-- A step the body can carry: unset, the default route (omitted from the body, since an explicit
    default equals omission), or a catalytic step with its declared ceiling. -/
def PhaseBackend.bodyAdmissible : Option PhaseBackend → Bool
  | none | some .rossSelinger => true
  | some (.catalytic _ cutoff) => cutoff.all (1 ≤ ·)
  | some .fallback | some (.selectiveKick _) | some .direct | some .mixedFallback => false

/-- `qftOnly` with the four phase-product step conjuncts relaxed from "unset" to "unset, default
    or catalytic". Everything else the body cannot carry stays refused: the multiplier topology,
    the five rotation backends and the exponent family. -/
def FullRunDesign.qftOnlyExceptSteps (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.exponent.isNone
    && d.dataRotations.isNone && d.workRotations.isNone
    && d.scratchRotations.isNone && d.exponentRotations.isNone && d.comparatorRotations.isNone
    && d.synthesis.isNone
    && PhaseBackend.bodyAdmissible d.step1 && PhaseBackend.bodyAdmissible d.step2
    && PhaseBackend.bodyAdmissible d.step4 && PhaseBackend.bodyAdmissible d.step5

/-- The design has at least one catalytic phase-product step, and every set step is catalytic or
    the default route. -/
def FullRunDesign.phaseCatalysed (d : FullRunDesign) : Bool :=
  let steps := [d.step1, d.step2, d.step4, d.step5]
  steps.all PhaseBackend.bodyAdmissible
    && steps.any (fun
      | some (.catalytic _ _) => true
      | _ => false)

/-- The step is a catalytic phase-product step. -/
def PhaseBackend.isCatalytic : Option PhaseBackend → Bool
  | some (.catalytic _ _) => true
  | _ => false

/-- Some phase-product step is catalytic (whatever the other steps are). -/
def FullRunDesign.anyCatalyticStep (d : FullRunDesign) : Bool :=
  [d.step1, d.step2, d.step4, d.step5].any PhaseBackend.isCatalytic

/-- The design can be declared as a body: the QFT backend axis and catalytic phase-product steps,
    on the reference topology. -/
def FullRunDesign.bodyAdmissible (d : FullRunDesign) : Bool := d.qftOnlyExceptSteps

/-- The `phase_product` entry of the body: each catalytic step under its step name, with its
    ceiling in lowest terms, in step order; no entry when no step is catalytic. -/
def FullRunDesign.phaseProductEntries (d : FullRunDesign) : List (String × Json) :=
  let steps := [("step1", d.step1), ("step2", d.step2), ("step4", d.step4), ("step5", d.step5)]
  let phase := steps.filterMap fun (name, b) => match b with
    | some (.catalytic e cutoff) => some (name, Json.mkObj ([("backend", Json.str "catalytic"),
        ("max_error", Json.str s!"{(ErrorCeiling.canon e.scale e.units).1}e-{(ErrorCeiling.canon e.scale e.units).2}")]
        ++ (cutoff.map fun k => [("max_leaf_bits", (k : Json))]).getD []))
    | _ => none
  if phase.isEmpty then [] else [("phase_product", Json.mkObj phase)]

/-- The `forshor.design-local/v1` body, mirroring the consumer's design serialization
    restricted to the keys that carry the QFT families and the catalytic phase-product steps.
    A step set to the default route is omitted: an explicit default equals omission.

    `readout` is not a body key: production carries `submitted_readout` as its own top-level
    key beside `submitted_full_run`, and the consumer refuses `readout` inside the body as an
    `unknown-body-key`. A family the design leaves `none` is omitted, which the consumer reads as
    "unchanged from the engine default"; it is not written as an explicit null. The
    `comparator` family follows the same rule, so a design without it serializes byte for byte as
    before. -/
def FullRunDesign.json (d : FullRunDesign) : Json :=
  let families := [("data", d.data), ("work", d.work), ("scratch", d.scratch),
                   ("exponent", d.exponent), ("comparator", d.comparator)]
  Json.mkObj ([("schema", Json.str "forshor.design-local/v1"),
    ("qft", Json.mkObj (families.filterMap fun (name, q) => q.map fun v => (name, v.json)))]
    ++ d.phaseProductEntries)


/-! ## The rotation-fallback body

A design that sets a family's rotation backend to `fallback`, on the reference topology, with no
exponent family or exponent rotations and no phase-product step, is serialized as the QFT body with
`"rotation_backend": "fallback"` inside each such family's object (a family with no `QftChoice`
carries that key alone). This is the wire shape the consumer parses (`full_run_design.ROTATION_FIELD`
inside a family) and the one the synthesis campaign's staging verifier emits. A design that sets no
rotation backend is serialized exactly as before: `qftOnly` is tested first, and
`jsonWithRotations_eq_json` shows the two serializations agree whenever no rotation is set. An
explicit `rossSelinger` rotation backend is not serialized (it stays refused as before). -/

/-- The value is absent or `fallback`. -/
def RotationBackend.absentOrFallback : Option RotationBackend → Bool
  | none => true
  | some .fallback => true
  | some _ => false

/-- Every family that can carry a rotation backend in a body, with its QFT choice and its backend,
in the serializer's key order. -/
def FullRunDesign.rotationFamilies (d : FullRunDesign) :
    List (String × Option QftChoice × Option RotationBackend) :=
  [("data", d.data, d.dataRotations), ("work", d.work, d.workRotations),
   ("scratch", d.scratch, d.scratchRotations), ("exponent", d.exponent, d.exponentRotations),
   ("comparator", d.comparator, d.comparatorRotations)]

/-- Some family's rotations are synthesised by fallback. -/
def FullRunDesign.anyFallbackRotation (d : FullRunDesign) : Bool :=
  d.rotationFamilies.any fun (_, _, r) => r == some .fallback

/-- The axes outside the QFT backend axis and the rotation-fallback axis are unset, every rotation
backend is absent or `fallback`, and at least one is `fallback`. -/
def FullRunDesign.fallbackOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.exponent.isNone && d.exponentRotations.isNone
    && d.step1.isNone && d.step2.isNone && d.step4.isNone && d.step5.isNone
    && RotationBackend.absentOrFallback d.dataRotations
    && RotationBackend.absentOrFallback d.workRotations
    && RotationBackend.absentOrFallback d.scratchRotations
    && RotationBackend.absentOrFallback d.comparatorRotations
    && d.anyFallbackRotation

/-- One family's object: its `QftChoice` (if any), with `rotation_backend` merged in when set. -/
def FullRunDesign.familyJson (q : Option QftChoice) (r : Option RotationBackend) : Option Json :=
  match r with
  | none => q.map QftChoice.json
  | some r => some ((q.map QftChoice.json).getD (Json.mkObj []) |>.mergeObj
      (Json.mkObj [("rotation_backend", Json.str r.label)]))

/-- The body with each family's rotation backend inside its object. -/
def FullRunDesign.jsonWithRotations (d : FullRunDesign) : Json :=
  Json.mkObj [("schema", Json.str "forshor.design-local/v1"),
    ("qft", Json.mkObj (d.rotationFamilies.filterMap fun (name, q, r) =>
      (FullRunDesign.familyJson q r).map fun v => (name, v)))]

/-! ## The synthesis body

A design that chooses synthesis methods -- the global `synthesis`, a QFT family's rotation backend, or
a step's synthesis method -- on the reference topology, with no exponent family or exponent
rotations and no step construction (`selectiveKick`, `catalytic`), is serialized as the rotation body
(`rotation_backend` inside each family object) plus `"phase_product": {"<step>": {"backend": "<method>"}}`
for each step that names a method and `"synthesis": {"global": "<method>"}` when the global method is
set. Every explicitly set method is serialized, `rossSelinger` included: under a global method an
explicit `rossSelinger` at a site is an override. A rotation-fallback design (`fallbackOnly`) is
serialized byte for byte as `jsonWithRotations` serialized it. -/

/-- Some synthesis field is set. -/
def FullRunDesign.anySynthesis (d : FullRunDesign) : Bool :=
  d.synthesis.isSome || d.dataRotations.isSome || d.workRotations.isSome
    || d.scratchRotations.isSome || d.exponentRotations.isSome || d.comparatorRotations.isSome
    || d.step1.isSome || d.step2.isSome || d.step4.isSome || d.step5.isSome

/-- A step the synthesis body can carry: unset, or a synthesis method. -/
def PhaseBackend.synthesisAdmissible : Option PhaseBackend → Bool
  | none => true
  | some b => b.method?.isSome

/-- The design chooses synthesis methods and nothing the body cannot carry: the reference topology,
no `exponent` family, no exponent rotations (the semiclassical readout has no exponent QFT), every set
step a synthesis method, and some synthesis field set. -/
def FullRunDesign.synthesisOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.exponent.isNone && d.exponentRotations.isNone
    && PhaseBackend.synthesisAdmissible d.step1 && PhaseBackend.synthesisAdmissible d.step2
    && PhaseBackend.synthesisAdmissible d.step4 && PhaseBackend.synthesisAdmissible d.step5
    && d.anySynthesis

/-- The design chooses synthesis methods and nothing else: the reference topology, no QFT-family
choice (`data`, `work`, `scratch`, `comparator`, `exponent`), no catalytic or kick step, and no `scratch`
or exponent rotations. What remains is the global method, the data, work and
comparator rotations, and the Step 1, 2, 4 and 5 methods (beside the HRS-PP-hybrid the Step 4 method names the
hybrid's own streamed-comparator products). These are the sites a method prices beside the
HRS-PP-hybrid on the coherent readout, where the exponent register's inverse QFT is priced from the
global method. -/
def FullRunDesign.methodsOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.data.isNone && d.work.isNone && d.scratch.isNone
    && d.comparator.isNone && d.exponent.isNone && d.scratchRotations.isNone
    && d.exponentRotations.isNone && PhaseBackend.synthesisAdmissible d.step1
    && PhaseBackend.synthesisAdmissible d.step2 && PhaseBackend.synthesisAdmissible d.step4
    && PhaseBackend.synthesisAdmissible d.step5

/-- The steps, in the consumer's key order. -/
def FullRunDesign.steps (d : FullRunDesign) : List (String × Option PhaseBackend) :=
  [("step1", d.step1), ("step2", d.step2), ("step4", d.step4), ("step5", d.step5)]

/-- The synthesis body: the rotation body, the steps' methods under `phase_product`, and the global
method under `synthesis`. -/
def FullRunDesign.jsonWithSynthesis (d : FullRunDesign) : Json :=
  let steps : List (String × Json) := d.steps.filterMap fun (name, b) =>
    (b.bind PhaseBackend.method?).map fun m => (name, Json.mkObj [("backend", Json.str m.label)])
  let global : List (String × Json) := match d.synthesis with
    | some m => [("synthesis", Json.mkObj [("global", Json.str m.label)])]
    | none => []
  Json.mkObj ([("schema", Json.str "forshor.design-local/v1"),
    ("qft", Json.mkObj (d.rotationFamilies.filterMap fun (name, q, r) =>
      (FullRunDesign.familyJson q r).map fun v => (name, v)))]
    ++ (if steps.isEmpty then [] else [("phase_product", Json.mkObj steps)]) ++ global)

/-! ## The combined body

A catalytic phase-product step beside a synthesis method (the global `synthesis`, a family's rotation backend,
or another step's method) is serialized as the synthesis body with the catalytic steps' entries merged under the
same `phase_product` object: `{"phase_product": {"step2": {"backend": "catalytic", "max_error": ...,
"max_leaf_bits": ...}, "step5": {"backend": "<method>"}}, "qft": {...}, "synthesis": {"global": "<method>"}}`.
It is reached only when neither `json` nor `jsonWithSynthesis` serializes the design, so every earlier body is
unchanged (`body?_of_old`). A QFT family that is catalytic and carries a rotation method stays refused by
`Shor.OptIn.fallbackNotCatalytic`. -/

/-- A step the combined body can carry: unset, a synthesis method, or a catalytic step with an admissible
leaf-width cutoff. -/
def PhaseBackend.combinedAdmissible (b : Option PhaseBackend) : Bool :=
  PhaseBackend.bodyAdmissible b || PhaseBackend.synthesisAdmissible b

/-- The design combines catalytic phase-product steps with synthesis methods and nothing the body cannot carry:
the reference topology, no `exponent` family, no exponent rotations, every set step a synthesis method or an
admissible catalytic step, and some catalytic step. -/
def FullRunDesign.synthesisWithCatalytic (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && d.exponent.isNone && d.exponentRotations.isNone
    && PhaseBackend.combinedAdmissible d.step1 && PhaseBackend.combinedAdmissible d.step2
    && PhaseBackend.combinedAdmissible d.step4 && PhaseBackend.combinedAdmissible d.step5
    && d.anyCatalyticStep

/-- The combined body: the synthesis body with the catalytic steps' entries (ceiling in lowest terms, and
`max_leaf_bits` when declared) merged under the one `phase_product` object, in step order. -/
def FullRunDesign.jsonWithSynthesisAndSteps (d : FullRunDesign) : Json :=
  let steps : List (String × Json) := d.steps.filterMap fun (name, b) => match b with
    | some (.catalytic e cutoff) => some (name, Json.mkObj ([("backend", Json.str "catalytic"),
        ("max_error", Json.str s!"{(ErrorCeiling.canon e.scale e.units).1}e-{(ErrorCeiling.canon e.scale e.units).2}")]
        ++ (cutoff.map fun k => [("max_leaf_bits", (k : Json))]).getD []))
    | _ => (b.bind PhaseBackend.method?).map fun m => (name, Json.mkObj [("backend", Json.str m.label)])
  let global : List (String × Json) := match d.synthesis with
    | some m => [("synthesis", Json.mkObj [("global", Json.str m.label)])]
    | none => []
  Json.mkObj ([("schema", Json.str "forshor.design-local/v1"),
    ("qft", Json.mkObj (d.rotationFamilies.filterMap fun (name, q, r) =>
      (FullRunDesign.familyJson q r).map fun v => (name, v)))]
    ++ (if steps.isEmpty then [] else [("phase_product", Json.mkObj steps)]) ++ global)

/-- The body of the designs `json` and `jsonWithSynthesis` serialize: the serializer before the combined body. -/
def FullRunDesign.bodyOld? (d : FullRunDesign) : Option Json :=
  if d.bodyAdmissible then some d.json else if d.synthesisOnly then some d.jsonWithSynthesis else none

/-- The body to declare for an unlabelled selection, or `none` when the design sets an axis
    no serializer carries (`json`, `jsonWithSynthesis`, and for a catalytic step beside a synthesis method
    `jsonWithSynthesisAndSteps`). The caller refuses on `none`; it must never serialize the design anyway, and
    must never fall back to the reference price. -/
def FullRunDesign.body? (d : FullRunDesign) : Option Json :=
  if d.bodyAdmissible then some d.json else if d.synthesisOnly then some d.jsonWithSynthesis
  else if d.synthesisWithCatalytic then some d.jsonWithSynthesisAndSteps else none

/-- A design the earlier serializer accepted is serialized exactly as before. -/
theorem FullRunDesign.body?_of_old (d : FullRunDesign) (h : d.bodyOld?.isSome = true) :
    d.body? = d.bodyOld? := by
  unfold FullRunDesign.body? FullRunDesign.bodyOld? at *
  split <;> simp_all

/-- With no rotation backend and no phase-product step set, the rotation body is the QFT body, byte
for byte. -/
theorem FullRunDesign.jsonWithRotations_eq_json (d : FullRunDesign)
    (h₁ : d.dataRotations = none) (h₂ : d.workRotations = none) (h₃ : d.scratchRotations = none)
    (h₄ : d.exponentRotations = none) (h₅ : d.comparatorRotations = none)
    (h₆ : d.step1 = none) (h₇ : d.step2 = none) (h₈ : d.step4 = none) (h₉ : d.step5 = none) :
    d.jsonWithRotations = d.json := by
  obtain ⟨m, data, work, scratch, exponent, dr, wr, sr, er, s1, s2, s4, s5, comparator, cr, syn⟩ := d
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  cases data <;> cases work <;> cases scratch <;> cases exponent <;> cases comparator <;> rfl

/-- `qftOnly` implies `bodyAdmissible`: every step conjunct `isNone` is relaxed to `bodyAdmissible`. -/
theorem FullRunDesign.bodyAdmissible_of_qftOnly (d : FullRunDesign) (h : d.qftOnly = true) :
    d.bodyAdmissible = true := by
  obtain ⟨m, data, work, scratch, exponent, dr, wr, sr, er, s1, s2, s4, s5, comparator, cr, syn⟩ := d
  cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;>
    simp_all [FullRunDesign.qftOnly, FullRunDesign.bodyAdmissible, FullRunDesign.qftOnlyExceptSteps,
      PhaseBackend.bodyAdmissible]

/-- A design the old serializer accepted is serialized exactly as before. -/
theorem FullRunDesign.body?_of_qftOnly (d : FullRunDesign) (h : d.qftOnly = true) :
    d.body? = some d.json := by
  simp [FullRunDesign.body?, d.bodyAdmissible_of_qftOnly h]

/-- The rotation body is reached only on the reference topology. -/
theorem FullRunDesign.multiplier_of_body?_isSome (d : FullRunDesign) (h : d.body?.isSome = true) :
    d.multiplier = .reference := by
  cases hm : d.multiplier with
  | reference => rfl
  | splitCompare =>
    have hq : d.bodyAdmissible = false := by
      unfold FullRunDesign.bodyAdmissible FullRunDesign.qftOnlyExceptSteps; rw [hm]; rfl
    have hf : d.synthesisOnly = false := by unfold FullRunDesign.synthesisOnly; rw [hm]; rfl
    have hc : d.synthesisWithCatalytic = false := by unfold FullRunDesign.synthesisWithCatalytic; rw [hm]; rfl
    simp [FullRunDesign.body?, hq, hf, hc] at h
  | quotientStream =>
    have hq : d.bodyAdmissible = false := by
      unfold FullRunDesign.bodyAdmissible FullRunDesign.qftOnlyExceptSteps; rw [hm]; rfl
    have hf : d.synthesisOnly = false := by unfold FullRunDesign.synthesisOnly; rw [hm]; rfl
    have hc : d.synthesisWithCatalytic = false := by unfold FullRunDesign.synthesisWithCatalytic; rw [hm]; rfl
    simp [FullRunDesign.body?, hq, hf, hc] at h

/-- No body carries a Step 2 construction other than a catalytic step (`selectiveKick`), so such a
step backend is never serialized and never priced as if it were absent. A Step 2 synthesis method
(`fallback`, `direct`, `mixedFallback`) is carried by the synthesis body. -/
theorem FullRunDesign.body?_eq_none_of_step2 (d : FullRunDesign) (v : PhaseBackend)
    (hv : d.step2 = some v) (h : PhaseBackend.bodyAdmissible (some v) = false)
    (hm : v.method? = none) :
    d.body? = none := by
  simp [FullRunDesign.body?, FullRunDesign.bodyAdmissible, FullRunDesign.qftOnlyExceptSteps,
    FullRunDesign.synthesisOnly, FullRunDesign.synthesisWithCatalytic, PhaseBackend.combinedAdmissible,
    PhaseBackend.synthesisAdmissible, hv, h, hm]

/-- No body carries an exponent rotation backend (the full run has no exponent QFT). -/
theorem FullRunDesign.body?_eq_none_of_exponentRotations (d : FullRunDesign)
    (h : d.exponentRotations.isSome = true) : d.body? = none := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp [FullRunDesign.body?, FullRunDesign.bodyAdmissible, FullRunDesign.qftOnlyExceptSteps,
    FullRunDesign.synthesisOnly, FullRunDesign.synthesisWithCatalytic, hv]

/-- The design sets the `exponent` QFT family and nothing else: the reference multiplier topology,
    no other family, no rotation backend, no phase step. On the coherent readout the exponent
    register's inverse QFT is a QFT site of the run, so this is the one full-run choice offered
    beside that readout (`PolicyCheck`'s `Shor.OptIn.attestableOn`); the semiclassical readout
    replaces that QFT by measured feed-forward phases, so there it stays refused. Written field by
    field, so the fields it leaves unset are read off directly. -/
def FullRunDesign.exponentOnly (d : FullRunDesign) : Bool :=
  d.exponent.isSome && d.multiplier == .reference
    && d.data.isNone && d.work.isNone && d.scratch.isNone && d.comparator.isNone
    && d.dataRotations.isNone && d.workRotations.isNone
    && d.scratchRotations.isNone && d.exponentRotations.isNone && d.comparatorRotations.isNone
    && d.step1.isNone && d.step2.isNone && d.step4.isNone && d.step5.isNone && d.synthesis.isNone

/-- The body for an exponent-only design, declared beside the coherent readout only (the caller
    passes the readout). Disjoint from `body?`, which is `none` whenever `exponent` is set, so a
    design serializable before is serialized exactly as before. -/
def FullRunDesign.coherentBody? (d : FullRunDesign) : Option Json :=
  if d.exponentOnly then some d.json else none

/-! ## The coherent readout's synthesis body

On the coherent readout the exponent register's inverse QFT is a site of the run, so the exponent family's rotation
backend names a rotation there (on the semiclassical readout it names none: `Shor.OptIn.fallbackExponent`). A design
that chooses synthesis methods on the reference topology, with the exponent family and its rotation backend allowed,
is serialized by `jsonWithSynthesis` (which already carries the `exponent` family through `rotationFamilies`),
declared beside the coherent readout only. It is disjoint from `body?` (`synthesisOnly` refuses the exponent
family and its rotations), so a design serializable before is serialized exactly as before. -/

/-- Methods on the reference topology, exponent family and exponent rotations allowed: every set step a
synthesis method, and some synthesis field set. -/
def FullRunDesign.coherentSynthesisOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference
    && PhaseBackend.synthesisAdmissible d.step1 && PhaseBackend.synthesisAdmissible d.step2
    && PhaseBackend.synthesisAdmissible d.step4 && PhaseBackend.synthesisAdmissible d.step5
    && d.anySynthesis

/-- The body of a methods design beside the coherent readout (the caller passes the readout). -/
def FullRunDesign.coherentSynthesisBody? (d : FullRunDesign) : Option Json :=
  if d.coherentSynthesisOnly then some d.jsonWithSynthesis else none

/-! ## The coherent readout's wide body

On the coherent readout the exponent register's inverse QFT is a site of the run, so the exponent family and its
rotation backend can accompany anything the combined body carries: the other QFT families, catalytic phase-product
steps, synthesis methods, or catalytic steps beside methods. The body is `jsonWithSynthesisAndSteps`, which serializes
the exponent family through `rotationFamilies`. It is the last alternative of the coherent print path, so a design
that an earlier body serializes is serialized exactly as before. -/

/-- The reference topology with the exponent family or its rotation backend set, every set step a synthesis method
or an admissible catalytic step. -/
def FullRunDesign.coherentWideOnly (d : FullRunDesign) : Bool :=
  d.multiplier == .reference && (d.exponent.isSome || d.exponentRotations.isSome)
    && PhaseBackend.combinedAdmissible d.step1 && PhaseBackend.combinedAdmissible d.step2
    && PhaseBackend.combinedAdmissible d.step4 && PhaseBackend.combinedAdmissible d.step5

/-- The body of a wide design beside the coherent readout (the caller passes the readout). -/
def FullRunDesign.coherentWideBody? (d : FullRunDesign) : Option Json :=
  if d.coherentWideOnly then some d.jsonWithSynthesisAndSteps else none

end Shor
