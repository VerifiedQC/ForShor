import ForShor.ShorVerification.Framework.FullRunDesign

/-! # Tests for the orthogonal full-run design surface

Each group names the production change it would catch. Built by hand with
`lake env lean` rather than wired into `lean_lib PolicyTests`, because that target is inside the
`PolicySubmission` build closure and adding to it would widen every submission's build. This
file imports only `Framework/FullRunDesign.lean`, which has no imports of its own, so checking
it costs well under a second and needs no lakefile change.

The byte-level export-identity obligation is *not* here: `#guard` is Lean-internal and proves
nothing about compiled output. That half lives in the external harness.
-/

namespace Shor

/-! ## 1. The bundles are the values of the §1.1 mapping table

Catches a transcription error in any bundle `def`: a wrong multiplier, a wrong backend, a
wrong target, a ceiling other than 25e-5, or a field set on the wrong family. Written as
explicit field reads rather than as a comparison against a second copy of the same record
literal, which would be vacuous.
-/

private def ceil : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩
private def exactDirect : QftChoice := ⟨.rossSelinger, .exact⟩
private def bandedDirect : QftChoice := ⟨.rossSelinger, .approximate ceil⟩
private def apxCatalytic : QftChoice := ⟨.catalytic, .approximate ceil⟩

-- row 1: quotient-exact
#guard FullRunDesign.quotientExact.multiplier == .quotientStream
#guard FullRunDesign.quotientExact.data == some exactDirect
#guard FullRunDesign.quotientExact.work == some exactDirect
#guard FullRunDesign.quotientExact.scratch == none
#guard FullRunDesign.quotientExact.step2 == none
#guard FullRunDesign.quotientExact.step4 == none
#guard FullRunDesign.quotientExact.dataRotations == none

-- row 2: quotient-catalytic
#guard FullRunDesign.quotientCatalytic.multiplier == .quotientStream
#guard FullRunDesign.quotientCatalytic.data == some apxCatalytic
#guard FullRunDesign.quotientCatalytic.work == some apxCatalytic
#guard FullRunDesign.quotientCatalytic.scratch == none
#guard FullRunDesign.quotientCatalytic.step2 == none

-- row 3: quotient-banded-data-catalytic-work
#guard FullRunDesign.quotientBandedDataCatalyticWork.multiplier == .quotientStream
#guard FullRunDesign.quotientBandedDataCatalyticWork.data == some bandedDirect
#guard FullRunDesign.quotientBandedDataCatalyticWork.work == some apxCatalytic
#guard FullRunDesign.quotientBandedDataCatalyticWork.dataRotations == none

-- row 4: quotient-fallback-data-catalytic-work -- banded data, catalytic work, fallback rotations
#guard FullRunDesign.quotientFallbackDataCatalyticWork.multiplier == .quotientStream
#guard FullRunDesign.quotientFallbackDataCatalyticWork.data == some bandedDirect
#guard FullRunDesign.quotientFallbackDataCatalyticWork.work == some apxCatalytic
#guard FullRunDesign.quotientFallbackDataCatalyticWork.dataRotations == some .fallback
#guard FullRunDesign.quotientFallbackDataCatalyticWork.workRotations == none

-- row 5: quotient-step2-fallback
#guard FullRunDesign.quotientStep2Fallback.multiplier == .quotientStream
#guard FullRunDesign.quotientStep2Fallback.data == some apxCatalytic
#guard FullRunDesign.quotientStep2Fallback.work == some apxCatalytic
#guard FullRunDesign.quotientStep2Fallback.step2 == some .fallback
#guard FullRunDesign.quotientStep2Fallback.step4 == none

-- row 6: split-step4-kicks -- the only family that sets scratch
#guard FullRunDesign.splitStep4Kicks.multiplier == .splitCompare
#guard FullRunDesign.splitStep4Kicks.data == some apxCatalytic
#guard FullRunDesign.splitStep4Kicks.work == some apxCatalytic
#guard FullRunDesign.splitStep4Kicks.scratch == some apxCatalytic
#guard FullRunDesign.splitStep4Kicks.step4 == some .selectiveKick
#guard FullRunDesign.splitStep4Kicks.step2 == none

-- row 7: split-step2-fallback-step4-kicks
#guard FullRunDesign.splitStep2FallbackStep4Kicks.multiplier == .splitCompare
#guard FullRunDesign.splitStep2FallbackStep4Kicks.scratch == some apxCatalytic
#guard FullRunDesign.splitStep2FallbackStep4Kicks.step2 == some .fallback
#guard FullRunDesign.splitStep2FallbackStep4Kicks.step4 == some .selectiveKick

/-! §1.1 "fields never set by any bundle". Catches a bundle that silently acquires an
exponent family (a full run is priced on the semiclassical readout, which has no exponent register, so `body?` refuses an exponent choice too)
or a step1/step5 route, neither of which has any construction at all. -/
#guard FullRunDesign.qualified.all fun p =>
  p.1.exponent == none && p.1.exponentRotations == none && p.1.scratchRotations == none
    && p.1.step1 == none && p.1.step5 == none

/-! `workRotations` is never set by any bundle either -- only row 4's `dataRotations` is.
Catches the fallback-rotation variant being attached to the wrong family, which the
consumer hard-refuses. -/
#guard FullRunDesign.qualified.all fun p => p.1.workRotations == none

/-! ## 2. Labels round-trip

Catches a renamed or misspelt profile string, which would break the attested
`submitted_full_run.profile` and so the downstream comparison against it.
These eight strings are a wire format.
-/
#guard FullRunDesign.reference.label? == some "reference"
#guard FullRunDesign.quotientExact.label? == some "quotient-exact"
#guard FullRunDesign.quotientCatalytic.label? == some "quotient-catalytic"
#guard FullRunDesign.quotientBandedDataCatalyticWork.label?
  == some "quotient-banded-data-catalytic-work"
#guard FullRunDesign.quotientFallbackDataCatalyticWork.label?
  == some "quotient-fallback-data-catalytic-work"
#guard FullRunDesign.quotientStep2Fallback.label? == some "quotient-step2-fallback"
#guard FullRunDesign.splitStep4Kicks.label? == some "split-step4-kicks"
#guard FullRunDesign.splitStep2FallbackStep4Kicks.label?
  == some "split-step2-fallback-step4-kicks"

/-! ## 3. `reference` is the all-defaults value, and is "no design at all"

Catches a port that gives `reference` a non-default field (the perturbation used for the
non-vacuity half of the byte test), and catches `compiledSelection?` being made total, which
would make the default emit an empty design object instead of suppressing the key.
-/
#guard FullRunDesign.reference == ({} : FullRunDesign)
#guard FullRunDesign.reference.compiledSelection? == none
#guard (FullRunDesign.quotientExact.compiledSelection?.map FullRunDesign.multiplier)
  == some .quotientStream

/-! Every non-reference qualified bundle has a compiled selection. Catches `compiledSelection?`
comparing against the wrong value and silently suppressing a real selection's key. -/
#guard (FullRunDesign.qualified.filter fun p => p.1.compiledSelection?.isNone).length == 1

/-! ## 4. No two qualified entries collide

The length check alone is vacuous: `label?` uses `find?`, so two equal designs would resolve
to the first label and the length would still be 8. The second guard is the real one -- it
asserts each entry's own label round-trips, which fails if any earlier entry shadows it.
Catches a copy-paste bundle that duplicates another, e.g. `splitStep2FallbackStep4Kicks`
losing its `step2` and becoming `splitStep4Kicks`.
-/
#guard FullRunDesign.qualified.length == 8
#guard FullRunDesign.qualified.all fun p => p.1.label? == some p.2

/-! ## 5. Off-menu designs have no label

The type is orthogonal, the accepted set is not. Catches `label?` being widened to a total
function or defaulting to a neighbouring profile -- the lane doc's "a refusal must not fall
back to a different family or legacy route".
-/

-- `exactCatalytic`, a typed QFT choice no bundle reaches (§2.1).
#guard (({ multiplier := .quotientStream,
           data := some ⟨.catalytic, .exact⟩ } : FullRunDesign)).label? == none
-- Step 1, which has no construction at all.
#guard (({ step1 := some .fallback } : FullRunDesign)).label? == none
-- The reference multiplier with a QFT choice: budget-recomputable, but not qualified.
#guard (({ data := some apxCatalytic } : FullRunDesign)).label? == none
-- A ceiling other than 25e-5, refused downstream as an off-menu ceiling.
#guard (({ multiplier := .quotientStream,
           data := some ⟨.catalytic, .approximate ⟨5, 5, by decide, by decide, by decide⟩⟩,
           work := some apxCatalytic } : FullRunDesign)).label? == none
-- `quotient-catalytic` plus an unqualified extra field is not `quotient-catalytic`.
#guard ({ FullRunDesign.quotientCatalytic with step4 := some .selectiveKick }).label? == none
-- Step 4 adaptive fallback: no construction exists.
#guard ({ FullRunDesign.splitStep4Kicks with step4 := some .fallback }).label? == none

/-! ## 6. `BEq ErrorCeiling` ignores the proof fields but not the data

Catches an `ErrorCeiling` equality that compares `units` only, which would make 25e-5 and
25e-6 interchangeable and silently accept an off-menu ceiling as a qualified bundle.
-/
#guard (⟨25, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨25, 5, by decide, by decide, by decide⟩
#guard !((⟨25, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨25, 6, by decide, by decide, by decide⟩)
#guard !((⟨25, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨2, 5, by decide, by decide, by decide⟩)

/-! A ceiling is compared as a number, in lowest terms: `250e-6` is `25e-5`, so it is the ceiling a
qualified bundle spells, and it serializes the same way. Catches an equality or a serializer that
sees the spelling and not the value, which would refuse a qualified design for its zeros. -/
#guard (⟨25, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨250, 6, by decide, by decide, by decide⟩
#guard (⟨5, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨50, 6, by decide, by decide, by decide⟩
#guard !((⟨25, 5, by decide, by decide, by decide⟩ : ErrorCeiling)
  == ⟨250, 7, by decide, by decide, by decide⟩)
#guard ErrorCeiling.canon 6 250 == (25, 5)
#guard ErrorCeiling.canon 5 25 == (25, 5)
#guard ErrorCeiling.canon 2 10 == (1, 1)
#guard ErrorCeiling.canon 60 (10 ^ 59) == (1, 1)
#guard (({ multiplier := .quotientStream,
           data := some ⟨.catalytic, .approximate ⟨250, 6, by decide, by decide, by decide⟩⟩,
           work := some apxCatalytic } : FullRunDesign)).label? == some "quotient-catalytic"
#guard (QftChoice.json ⟨.rossSelinger, .approximate ⟨250, 6, by decide, by decide, by decide⟩⟩).compress
  == "{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\",\"target\":\"approximate\"}"

/-! ## 7. `QftChoice.json` is the consumer's per-family contract, character for character

The per-family value is not this repo's invention: it is the consumer's per-family QFT choice
shape, and it is
what `evaluation/export_v2/qft_overlay.py` `parse_design` reads. Each guard below pins the
compressed bytes, so it catches a renamed key, a renamed backend label, a `max_error` emitted
beside `target: "exact"` (refused there as "an exact QFT has no band"), a missing `max_error`
beside `"approximate"` (refused as "there is no band to derive"), and any floating or padded
rendering of the ceiling (`parse_max_error` accepts `<units>e-<scale>` and nothing else).
-/
#guard (QftChoice.json ⟨.rossSelinger, .exact⟩).compress
  == "{\"backend\":\"ross_selinger\",\"target\":\"exact\"}"
#guard (QftChoice.json ⟨.catalytic, .exact⟩).compress
  == "{\"backend\":\"catalytic\",\"target\":\"exact\"}"
#guard (QftChoice.json bandedDirect).compress
  == "{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\",\"target\":\"approximate\"}"
#guard (QftChoice.json apxCatalytic).compress
  == "{\"backend\":\"catalytic\",\"max_error\":\"25e-5\",\"target\":\"approximate\"}"

/-! The ceiling's scale reaches the wire. Catches a serializer that drops or hardcodes the
exponent, which would silently reprice a 25e-9 request as 25e-5. -/
#guard (QftChoice.json ⟨.rossSelinger,
    .approximate ⟨25, 9, by decide, by decide, by decide⟩⟩).compress
  == "{\"backend\":\"ross_selinger\",\"max_error\":\"25e-9\",\"target\":\"approximate\"}"
#guard (QftChoice.json ⟨.rossSelinger,
    .approximate ⟨1, 6, by decide, by decide, by decide⟩⟩).compress
  == "{\"backend\":\"ross_selinger\",\"max_error\":\"1e-6\",\"target\":\"approximate\"}"

/-! ## 8. The design body carries the QFT families and NOTHING else

`full_run_design.py` refuses `modmul` (any non-reference topology), `phase_product` (any step),
a per-family `rotation_backend` and any unknown body key including `readout`. Pinning the whole
compressed body catches an emitter that starts carrying one of them -- which would turn a
priceable design into a refusal -- and catches a dropped or misspelled `schema`, which is
refused as `body-schema`. An absent family is OMITTED, never written as an explicit null:
`parse_design` reads absent as "unchanged from the engine default".
-/
#guard (FullRunDesign.json { data := some apxCatalytic, work := some exactDirect }).compress
  == "{\"qft\":{\"data\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\","
     ++ "\"target\":\"approximate\"},\"work\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}"
#guard (FullRunDesign.json { scratch := some bandedDirect }).compress
  == "{\"qft\":{\"scratch\":{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\","
     ++ "\"target\":\"approximate\"}},\"schema\":\"forshor.design-local/v1\"}"
-- `json` itself still serializes the exponent family; `body?` is what refuses it (§9).
#guard (FullRunDesign.json { exponent := some exactDirect }).compress
  == "{\"qft\":{\"exponent\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}"

/-! All four families at once, in the consumer's family order. Catches a family wired to the
wrong key -- `data` priced at the `work` width would be a wrong price, not a refusal. -/
private def apx1e6 : QftChoice := ⟨.rossSelinger, .approximate ⟨1, 6, by decide, by decide, by decide⟩⟩

private def allFour : FullRunDesign :=
  { data := some exactDirect, work := some bandedDirect, scratch := some apxCatalytic,
    exponent := some apx1e6 }

#guard (FullRunDesign.json allFour).compress
  == "{\"qft\":{\"data\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"},"
     ++ "\"exponent\":{\"backend\":\"ross_selinger\",\"max_error\":\"1e-6\",\"target\":\"approximate\"},"
     ++ "\"scratch\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\",\"target\":\"approximate\"},"
     ++ "\"work\":{\"backend\":\"ross_selinger\",\"max_error\":\"25e-5\",\"target\":\"approximate\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}"

/-! ## 9. `body?` refuses every axis the body cannot carry

This is the gate that keeps a dropped axis from becoming a wrong price. The consumer reads an
absent `modmul` as the REFERENCE topology, so serializing a `quotientStream` design would price
a quotient-stream run on reference-topology numbers. Each guard names the axis it catches.
-/
#guard (({ multiplier := .quotientStream, data := some apxCatalytic } : FullRunDesign)).body?
  == none
#guard (({ multiplier := .splitCompare, data := some apxCatalytic } : FullRunDesign)).body? == none
-- A synthesis method on a family (data/work/scratch/comparator), on a step or globally serializes
-- (the synthesis body, §9b); a catalytic family with one is refused by `PolicyCheck`'s
-- `fallbackNotCatalytic` instead. An explicit Ross-Selinger method is serialized too: under a global
-- method it is an override.
#guard (({ data := some apxCatalytic, dataRotations := some .fallback } : FullRunDesign)).body?.isSome
#guard (({ workRotations := some .rossSelinger } : FullRunDesign)).body?.isSome
#guard (({ scratchRotations := some .fallback } : FullRunDesign)).body?.isSome
#guard (({ scratchRotations := some .fallback, workRotations := some .rossSelinger } : FullRunDesign)).body?.isSome
#guard (({ scratchRotations := some .fallback, step2 := some .rossSelinger } : FullRunDesign)).body?.isSome
#guard (({ multiplier := .quotientStream, scratchRotations := some .fallback } : FullRunDesign)).body? == none
#guard (({ multiplier := .quotientStream, synthesis := some .mixedFallback } : FullRunDesign)).body? == none
#guard (({ exponentRotations := some .fallback } : FullRunDesign)).body? == none
#guard (({ exponentRotations := some .direct, synthesis := some .fallback } : FullRunDesign)).body? == none
#guard (({ step1 := some .fallback } : FullRunDesign)).body?.isSome
#guard (({ step2 := some .mixedFallback } : FullRunDesign)).body?.isSome
#guard (({ step4 := some .selectiveKick } : FullRunDesign)).body?.isSome
#guard (({ step4 := some .selectiveKick, synthesis := some .direct } : FullRunDesign)).body?.isSome
-- The semiclassical readout the full run is priced on has no exponent register, so an exponent
-- choice would attest something that cannot take effect.
#guard (({ exponent := some exactDirect } : FullRunDesign)).body? == none
#guard (({ data := some apxCatalytic, exponent := some exactDirect } : FullRunDesign)).body? == none
-- The coherent readout keeps its exponent QFT, so an exponent-only design has a coherent body,
-- disjoint from `body?`; with any other field it has none.
#guard (({ exponent := some exactDirect } : FullRunDesign)).coherentBody?.isSome
#guard (({ exponent := some apxCatalytic } : FullRunDesign)).coherentBody? ==
  some (({ exponent := some apxCatalytic } : FullRunDesign)).json
#guard (({ data := some apxCatalytic, exponent := some exactDirect } : FullRunDesign)).coherentBody? == none
#guard (({ exponent := some exactDirect, comparator := some exactDirect } : FullRunDesign)).coherentBody? == none
#guard (({ exponent := some exactDirect, multiplier := .quotientStream } : FullRunDesign)).coherentBody? == none
#guard (({ exponent := some exactDirect, step2 := some .fallback } : FullRunDesign)).coherentBody? == none
#guard (({ data := some apxCatalytic } : FullRunDesign)).coherentBody? == none
#guard FullRunDesign.reference.coherentBody? == none
#guard FullRunDesign.qualified.all fun p => p.1.coherentBody?.isNone

/-! ## 9b. The synthesis body

Synthesis methods on the reference topology serialize through `jsonWithSynthesis`: a family's
`rotation_backend` inside its object, each step's method under `phase_product`, and the global
method under `synthesis`. Each guard pins the compressed bytes, so it catches a renamed label (the
consumer reads `RotationBackend.label`), a key emitted in the wrong place, and a synthesis design
serialized by `json`, which would drop the method and price the default. -/
#guard (({ synthesis := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some "{\"qft\":{},\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"fallback\"}}"
#guard (({ data := some exactDirect, dataRotations := some .mixedFallback } : FullRunDesign)).body?.map
    Lean.Json.compress
  == some ("{\"qft\":{\"data\":{\"backend\":\"ross_selinger\","
     ++ "\"rotation_backend\":\"mixed_fallback\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}")
#guard (({ comparatorRotations := some .direct } : FullRunDesign)).body?.map Lean.Json.compress
  == some "{\"qft\":{\"comparator\":{\"rotation_backend\":\"direct\"}},\"schema\":\"forshor.design-local/v1\"}"
#guard (({ step1 := some .fallback, step5 := some .rossSelinger, synthesis := some .direct } :
    FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step1\":{\"backend\":\"fallback\"},"
     ++ "\"step5\":{\"backend\":\"ross_selinger\"}},\"qft\":{},"
     ++ "\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"direct\"}}")
-- a rotation-fallback design is serialized exactly as the rotation body serialized it
#guard (({ dataRotations := some .fallback, comparatorRotations := some .fallback } : FullRunDesign)).body?.map
    Lean.Json.compress
  == some (({ dataRotations := some .fallback, comparatorRotations := some .fallback } : FullRunDesign)).jsonWithRotations.compress
-- a QFT-only design is still serialized by `json`; a global method is never serialized away
#guard (({ data := some apxCatalytic } : FullRunDesign)).body?.map Lean.Json.compress
  == some (FullRunDesign.json { data := some apxCatalytic }).compress
#guard !(({ data := some apxCatalytic, synthesis := some .fallback } : FullRunDesign)).bodyAdmissible
#guard !(({ exponent := some exactDirect, synthesis := some .fallback } : FullRunDesign)).exponentOnly
-- a step construction is not a method
#guard PhaseBackend.selectiveKick.method? == none
#guard (PhaseBackend.catalytic ceil).method? == none
#guard PhaseBackend.fallback.method? == some .fallback
#guard PhaseBackend.direct.method? == some .direct
#guard PhaseBackend.mixedFallback.method? == some .mixedFallback
#guard RotationBackend.mixedFallback.label == "mixed_fallback" && RotationBackend.direct.label == "direct"
#guard RotationBackend.isMethod (some .direct) && !RotationBackend.isMethod (some .rossSelinger)
  && !RotationBackend.isMethod none

/-! Every one of the seven non-reference qualified bundles selects a topology, so NONE of them is
body-serializable: all seven stay on the profile path. Catches a `qftOnly` that ignores the
multiplier, which would start emitting a body beside (or instead of) a qualified label. -/
#guard (FullRunDesign.qualified.filter fun p => p.1.body?.isSome).length == 1
#guard FullRunDesign.reference.body?.isSome

/-! The QFT backend axis on the reference topology does serialize. Catches a `qftOnly` that is
`false` everywhere, which would refuse the whole working path. -/
#guard (({ data := some apxCatalytic, work := some exactDirect } : FullRunDesign)).body?.isSome
#guard (({ data := some ⟨.catalytic, .exact⟩ } : FullRunDesign)).body?.isSome

/-! ## 10. `profile` and `design` are alternatives, exactly one

`full_run_design.design_of` refuses a selection naming both (`profile-and-design`) and a
selection naming neither. `PolicyMain` chooses on `label?` first, so the obligation here is that
every body-serializable design is either unlabelled or is `reference` -- and `reference` is
suppressed by `compiledSelection?` before either key is written. Catches a new bundle being
added with the reference topology, which would make a label and a body both available.
-/
#guard FullRunDesign.qualified.all fun p => p.1.body?.isNone || p.1 == FullRunDesign.reference
#guard FullRunDesign.reference.compiledSelection?.isNone

/-! The `reference` body is well formed but unreachable: `compiledSelection?` is `none`, so the
default emits no key at all rather than this empty-`qft` object. Pinned so that a port which
makes `compiledSelection?` total is visibly emitting THIS. -/
#guard (FullRunDesign.json FullRunDesign.reference).compress
  == "{\"qft\":{},\"schema\":\"forshor.design-local/v1\"}"

/-! ## 11. The `comparator` family is a defaulted key that changes nothing when absent

Catches a port that gives the new field a non-`none` default (every existing design would then
carry a `comparator` family and serialize differently), a qualified bundle that acquires it, and a
serializer that writes it as an explicit null or under another family's key. The byte strings of
§§7-10 are unchanged and still pass: they are the byte-identity half for the existing designs. -/
#guard ({} : FullRunDesign).comparator == none
#guard FullRunDesign.qualified.all fun p => p.1.comparator == none
-- a design written without the field is the same value as one that names its default
#guard ({ data := some apxCatalytic } : FullRunDesign)
  == { data := some apxCatalytic, comparator := none }
#guard (FullRunDesign.json { data := some apxCatalytic, comparator := none }).compress
  == (FullRunDesign.json { data := some apxCatalytic }).compress
-- the family serializes under its own key, in the consumer's key order
#guard (FullRunDesign.json { comparator := some exactDirect }).compress
  == "{\"qft\":{\"comparator\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}"
-- not qualified, so never labelled; the design-level refusals are in `PolicyCheck` (`Shor.OptIn`)
#guard ({ comparator := some exactDirect } : FullRunDesign).label? == none
#guard ({ FullRunDesign.quotientExact with comparator := some exactDirect }).label? == none
#guard ({ comparator := some exactDirect } : FullRunDesign).compiledSelection?.isSome

/-- For EVERY design without the new family, the body is the four-family serialization it was before
the field existed (this right-hand side is the pre-change definition of `FullRunDesign.json`, with
its phase-product entries). -/
example (d : FullRunDesign) (h : d.comparator = none) :
    d.json = Lean.Json.mkObj ([("schema", Lean.Json.str "forshor.design-local/v1"),
      ("qft", Lean.Json.mkObj ([("data", d.data), ("work", d.work), ("scratch", d.scratch),
        ("exponent", d.exponent)].filterMap fun (name, q) => q.map fun v => (name, v.json)))]
      ++ d.phaseProductEntries) := by
  have absent : ∀ l : List (String × Option QftChoice),
      (l ++ [("comparator", none)]).filterMap
          (fun x : String × Option QftChoice => x.2.map fun v => (x.1, QftChoice.json v)) =
        l.filterMap (fun x : String × Option QftChoice => x.2.map fun v => (x.1, QftChoice.json v)) := by
    intro l
    simp [List.filterMap_append]
  simp only [FullRunDesign.json, h]
  exact congrArg (fun q => Lean.Json.mkObj ([("schema", Lean.Json.str "forshor.design-local/v1"),
      ("qft", Lean.Json.mkObj q)] ++ d.phaseProductEntries))
    (absent [("data", d.data), ("work", d.work), ("scratch", d.scratch), ("exponent", d.exponent)])

/-! ## 12. `selectiveKick` carries its research parameters, defaulted to what the profiles meant

Catches a port that drops the parameter default (the qualified `split-step4-kicks*` profiles would
change value and lose their labels), one that ignores the parameters in equality (a
`maxGradientBits := 8` kick would take a qualified profile's label), and a serializer that starts
writing a selective kick into the body outside the kick body (§14). -/
#guard (PhaseBackend.selectiveKick : PhaseBackend) == .selectiveKick { maxGradientBits := 32, shell := .signedProduct }
#guard FullRunDesign.splitStep4Kicks.label? == some "split-step4-kicks"
#guard ({ FullRunDesign.splitStep4Kicks with step4 := some (.selectiveKick {}) }).label? == some "split-step4-kicks"
#guard ({ FullRunDesign.splitStep4Kicks with step4 := some (.selectiveKick { maxGradientBits := 8 }) }).label? == none
#guard (({ step2 := some (.selectiveKick { maxGradientBits := 8 }) } : FullRunDesign)).body?.isSome
#guard PhaseBackend.isSelectiveKick (some (.selectiveKick { maxGradientBits := 5 }))
#guard !PhaseBackend.isSelectiveKick (some .fallback) && !PhaseBackend.isSelectiveKick none
#guard [3, 4, 32, 33].map (fun b => PhaseBackend.kickBitsOffered (some (.selectiveKick { maxGradientBits := b })))
  == [false, true, true, false]
#guard PhaseBackend.kickBitsOffered (some .rossSelinger) && PhaseBackend.kickBitsOffered none

/-! ## 13. A catalytic phase-product step carries its own declared ceiling

A step set to `.catalytic` is serialized under `phase_product`, beside the QFT families, with the
ceiling spelled `<units>e-<scale>` in lowest terms like every other ceiling. An explicit
`.rossSelinger` step is the default, so it is omitted: explicit default equals omission.
Every other phase-product construction stays refused (`body? = none`), and so does every
non-reference topology, and every synthesis method beside a catalytic step (the `comparator` family's
included); a step synthesis method without a catalytic step is the synthesis body's (§9b).
-/
private def ceil1e3 : ErrorCeiling := ⟨1, 3, by decide, by decide, by decide⟩
private def ceil250e6 : ErrorCeiling := ⟨250, 6, by decide, by decide, by decide⟩

#guard (({ data := some apxCatalytic, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"data\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\","
     ++ "\"target\":\"approximate\"}},\"schema\":\"forshor.design-local/v1\"}")
-- 250e-6 is 25e-5
#guard (({ step4 := some (.catalytic ceil250e6) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step4\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\"}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")
-- all four steps, in step order
#guard (({ step1 := some (.catalytic ceil1e3), step2 := some (.catalytic ceil1e3),
           step4 := some (.catalytic ceil1e3), step5 := some (.catalytic ceil1e3) }
         : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{"
     ++ "\"step1\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"},"
     ++ "\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"},"
     ++ "\"step4\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"},"
     ++ "\"step5\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")

-- a step synthesis method is the synthesis body's (§9b), a catalytic step beside a method is the combined
-- body's (§13b), a selective kick on Step 2 or Step 4 is the kick body's (§14); a kick beside a catalytic step
-- has no body
#guard (({ step2 := some .fallback } : FullRunDesign)).body?.isSome
#guard (({ step4 := some .selectiveKick } : FullRunDesign)).body?.isSome
#guard (({ step2 := some (.catalytic ceil1e3), step4 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ multiplier := .splitCompare, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body? == none
#guard (({ multiplier := .quotientStream, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), exponent := some exactDirect } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), exponent := some exactDirect } : FullRunDesign)).coherentBody? == none

/-! ## 13b. The combined body: a catalytic step beside a synthesis method

`jsonWithSynthesisAndSteps`: the synthesis body with the catalytic steps merged under the one `phase_product`
object. Reached only when neither `json` nor `jsonWithSynthesis` serializes the design, so every earlier body is
byte-equal (`body?_of_old`). -/
-- a catalytic step beside the global method
#guard (({ step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"fallback\"}}")
-- the leaf-width cutoff beside a method on another step and a family's rotation backend: both survive
#guard (({ step2 := some (.catalytic ceil1e3 (some 40)), step5 := some .fallback, dataRotations := some .direct,
           synthesis := some .mixedFallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\",\"max_leaf_bits\":40},"
     ++ "\"step5\":{\"backend\":\"fallback\"}},"
     ++ "\"qft\":{\"data\":{\"rotation_backend\":\"direct\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"mixed_fallback\"}}")
-- all four steps in step order, two catalytic and two methods (an explicit Ross-Selinger step is kept, as in the synthesis body)
#guard (({ step1 := some .direct, step2 := some (.catalytic ceil250e6), step4 := some .rossSelinger,
           step5 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step1\":{\"backend\":\"direct\"},"
     ++ "\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\"},"
     ++ "\"step4\":{\"backend\":\"ross_selinger\"},"
     ++ "\"step5\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")
-- the comparator family's rotation backend beside a catalytic step
#guard (({ step1 := some (.catalytic ceil1e3), comparatorRotations := some .fallback } : FullRunDesign)).body?.isSome
-- a QFT family choice beside a catalytic step and a method on another family
#guard (({ data := some apxCatalytic, step2 := some (.catalytic ceil1e3), workRotations := some .fallback } :
    FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"data\":{\"backend\":\"catalytic\",\"max_error\":\"25e-5\",\"target\":\"approximate\"},"
     ++ "\"work\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}")
-- still no body: a kick, a topology, the exponent family or its rotations beside either
#guard (({ step2 := some (.catalytic ceil1e3), step4 := some .selectiveKick, synthesis := some .fallback } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), step1 := some (.selectiveKick { maxGradientBits := 8 }) } : FullRunDesign)).body? == none
#guard (({ multiplier := .quotientStream, step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).body? == none
#guard (({ multiplier := .splitCompare, step2 := some (.catalytic ceil1e3), step1 := some .direct } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), exponentRotations := some .fallback } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), exponent := some exactDirect, synthesis := some .fallback } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3 (some 0)), synthesis := some .fallback } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).coherentBody? == none
-- the earlier bodies are byte-equal (`body?_of_old`): catalytic only, synthesis only, qft only, reference
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.map Lean.Json.compress
  == (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).bodyOld?.map Lean.Json.compress
#guard (({ step1 := some .fallback, synthesis := some .direct } : FullRunDesign)).body?.map Lean.Json.compress
  == some (({ step1 := some .fallback, synthesis := some .direct } : FullRunDesign)).jsonWithSynthesis.compress
#guard (({ data := some apxCatalytic, work := some exactDirect } : FullRunDesign)).body?.map Lean.Json.compress
  == some (FullRunDesign.json { data := some apxCatalytic, work := some exactDirect }).compress
-- the combined body of a design without a catalytic step is never reached: the synthesis body serializes it
#guard !(({ step1 := some .fallback, synthesis := some .direct } : FullRunDesign)).synthesisWithCatalytic
#guard (({ step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).synthesisWithCatalytic
#guard !(({ step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).bodyAdmissible
#guard !(({ step2 := some (.catalytic ceil1e3), synthesis := some .fallback } : FullRunDesign)).synthesisOnly
-- with no method the combined body is the catalytic body, byte for byte
#guard (({ step2 := some (.catalytic ceil1e3 (some 40)) } : FullRunDesign)).jsonWithSynthesisAndSteps.compress
  == (({ step2 := some (.catalytic ceil1e3 (some 40)) } : FullRunDesign)).json.compress
-- every qualified profile is untouched
#guard FullRunDesign.qualified.all fun p => !p.1.synthesisWithCatalytic

-- the `comparator` family and a catalytic step serialize side by side (the hybrid takes the step:
-- `PolicyCheck`'s `comparatorCatalyticStep` is discharged)
#guard (({ comparator := some exactDirect, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"comparator\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\"}")
-- a parameterised selective kick is refused beside a catalytic step, like the default one
#guard (({ step2 := some (.catalytic ceil1e3), step4 := some (.selectiveKick { maxGradientBits := 8 }) } : FullRunDesign)).body? == none

-- an explicit default step is omitted: the body is byte-equal to the design without it
#guard (({ data := some apxCatalytic, step1 := some .rossSelinger } : FullRunDesign)).body?.map Lean.Json.compress
  == ({ data := some apxCatalytic } : FullRunDesign).body?.map Lean.Json.compress
#guard (({ step5 := some .rossSelinger } : FullRunDesign)).body?.map Lean.Json.compress
  == FullRunDesign.reference.body?.map Lean.Json.compress
#guard (({ step1 := some .rossSelinger, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.map Lean.Json.compress
  == ({ step2 := some (.catalytic ceil1e3) } : FullRunDesign).body?.map Lean.Json.compress

-- the predicates
#guard !FullRunDesign.reference.phaseCatalysed
#guard !(({ step2 := some .rossSelinger } : FullRunDesign)).phaseCatalysed
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).phaseCatalysed
#guard (({ step1 := some .rossSelinger, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).phaseCatalysed
#guard !(({ step2 := some (.catalytic ceil1e3), step4 := some .fallback } : FullRunDesign)).phaseCatalysed
#guard !(({ step2 := some (.catalytic ceil1e3), step5 := some .selectiveKick } : FullRunDesign)).phaseCatalysed
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).bodyAdmissible
#guard (({ step2 := some .rossSelinger } : FullRunDesign)).bodyAdmissible
#guard !(({ step2 := some .fallback } : FullRunDesign)).bodyAdmissible
-- a declared leaf-width cutoff is carried in the body, and is at least one bit
#guard (({ step2 := some (.catalytic ceil1e3 (some 40)) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\",\"max_leaf_bits\":40}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ step2 := some (.catalytic ceil1e3 (some 40)) } : FullRunDesign)).phaseCatalysed
#guard !(({ step2 := some (.catalytic ceil1e3 (some 0)) } : FullRunDesign)).bodyAdmissible

-- the seven labelled designs (and `reference`) keep their labels, and none gains a body
#guard FullRunDesign.qualified.all fun p => p.1.label? == some p.2
#guard (FullRunDesign.qualified.filter fun p => p.1.body?.isSome).length == 1
#guard FullRunDesign.qualified.all fun p => !p.1.phaseCatalysed

-- a catalytic step compares by ceiling value, not spelling
#guard (PhaseBackend.catalytic ceil250e6) == .catalytic ⟨25, 5, by decide, by decide, by decide⟩
#guard !((PhaseBackend.catalytic ceil1e3) == .catalytic ceil250e6)
#guard !((PhaseBackend.catalytic ceil1e3) == .rossSelinger)
-- a catalytic step makes the design unlabelled
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).label? == none

-- a catalytic step beside a family's rotation backend now has the combined body (the earlier none-guards of §13 for
-- `dataRotations`, `comparatorRotations` and `scratchRotations` are replaced by these)
#guard (({ step2 := some (.catalytic ceil1e3), dataRotations := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"data\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ step2 := some (.catalytic ceil1e3), comparatorRotations := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"comparator\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ step2 := some (.catalytic ceil1e3), scratchRotations := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"scratch\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}")

/-! ## 14. The coherent readout's synthesis body

`coherentSynthesisBody?` is the synthesis body of a methods design beside the coherent readout, the exponent family
and its rotation backend included; `body?` stays `none` for those (§9), so the earlier bodies are unchanged. -/
#guard (({ exponentRotations := some .fallback } : FullRunDesign)).coherentSynthesisBody?.map Lean.Json.compress
  == some "{\"qft\":{\"exponent\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}"
#guard (({ exponent := some exactDirect, exponentRotations := some .mixedFallback, synthesis := some .direct } : FullRunDesign)).coherentSynthesisBody?.map Lean.Json.compress
  == some ("{\"qft\":{\"exponent\":{\"backend\":\"ross_selinger\",\"rotation_backend\":\"mixed_fallback\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"direct\"}}")
-- where the synthesis body already exists the two agree
#guard (({ synthesis := some .fallback, step2 := some .direct } : FullRunDesign)).coherentSynthesisBody?.map Lean.Json.compress
  == (({ synthesis := some .fallback, step2 := some .direct } : FullRunDesign)).body?.map Lean.Json.compress
-- still none: a kick, a catalytic step, a topology, and a design with no synthesis field
#guard (({ exponentRotations := some .fallback, step4 := some .selectiveKick } : FullRunDesign)).coherentSynthesisBody? == none
#guard (({ exponentRotations := some .fallback, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).coherentSynthesisBody? == none
#guard (({ exponentRotations := some .fallback, multiplier := .splitCompare } : FullRunDesign)).coherentSynthesisBody? == none
#guard (({ exponent := some exactDirect } : FullRunDesign)).coherentSynthesisBody? == none
#guard FullRunDesign.reference.coherentSynthesisBody? == none
#guard FullRunDesign.qualified.all fun p => p.1.coherentSynthesisBody?.isNone
-- the earlier exponent guards are unchanged
#guard (({ exponentRotations := some .fallback } : FullRunDesign)).body? == none
#guard (({ exponentRotations := some .fallback } : FullRunDesign)).coherentBody? == none

/-! ## 15. The coherent readout's wide body

`coherentWideBody?` carries the exponent family or its rotation backend beside the other families, catalytic steps and
methods (the combined body's serializer). Disjoint from `body?`, which stays `none` for these designs. -/
#guard (({ exponent := some exactDirect, data := some exactDirect } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == some ("{\"qft\":{\"data\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"},"
     ++ "\"exponent\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ exponent := some exactDirect, step2 := some (.catalytic ceil1e3 (some 40)), step5 := some .fallback,
           synthesis := some .direct } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\",\"max_leaf_bits\":40},"
     ++ "\"step5\":{\"backend\":\"fallback\"}},"
     ++ "\"qft\":{\"exponent\":{\"backend\":\"ross_selinger\",\"target\":\"exact\"}},"
     ++ "\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"direct\"}}")
#guard (({ exponentRotations := some .fallback, step2 := some (.catalytic ceil1e3) } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"catalytic\",\"max_error\":\"1e-3\"}},"
     ++ "\"qft\":{\"exponent\":{\"rotation_backend\":\"fallback\"}},\"schema\":\"forshor.design-local/v1\"}")
-- where the methods body already serializes the design, the wide body is byte-equal
#guard (({ exponentRotations := some .fallback } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == (({ exponentRotations := some .fallback } : FullRunDesign)).coherentSynthesisBody?.map Lean.Json.compress
#guard (({ exponent := some exactDirect, exponentRotations := some .mixedFallback, synthesis := some .direct } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == (({ exponent := some exactDirect, exponentRotations := some .mixedFallback, synthesis := some .direct } : FullRunDesign)).coherentSynthesisBody?.map Lean.Json.compress
-- and where the exponent-only body exists
#guard (({ exponent := some exactDirect } : FullRunDesign)).coherentWideBody?.map Lean.Json.compress
  == (({ exponent := some exactDirect } : FullRunDesign)).coherentBody?.map Lean.Json.compress
-- none: a kick, a topology, no exponent field
#guard (({ exponent := some exactDirect, step4 := some .selectiveKick } : FullRunDesign)).coherentWideBody? == none
#guard (({ exponent := some exactDirect, multiplier := .quotientStream } : FullRunDesign)).coherentWideBody? == none
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).coherentWideBody? == none
#guard FullRunDesign.reference.coherentWideBody? == none
#guard (({ exponent := some exactDirect, data := some exactDirect } : FullRunDesign)).body? == none

/-! ## 14. The kick body

A selective kick on Step 2 or Step 4 is the step's entry under `phase_product`
(`{"backend":"selective_kick","max_gradient_bits":b}`), beside the synthesis body's own entries. The goldens pin the
spelling; the refusals are the designs the kick body does not carry: a kick on Step 1 or Step 5, a bits value outside
4..32, a kick beside a catalytic step, a multiplier topology, the exponent family, and a non-signed-product shell
(there is none to write). The kick body adds the kick entries to the synthesis body and nothing else. -/
#guard (({ step4 := some (.selectiveKick { maxGradientBits := 8 }) } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step4\":{\"backend\":\"selective_kick\",\"max_gradient_bits\":8}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ step2 := some .selectiveKick, step4 := some .selectiveKick } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step2\":{\"backend\":\"selective_kick\",\"max_gradient_bits\":32},"
     ++ "\"step4\":{\"backend\":\"selective_kick\",\"max_gradient_bits\":32}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\"}")
#guard (({ step1 := some .fallback, step2 := some (.selectiveKick { maxGradientBits := 4 }), synthesis := some .direct } : FullRunDesign)).body?.map Lean.Json.compress
  == some ("{\"phase_product\":{\"step1\":{\"backend\":\"fallback\"},"
     ++ "\"step2\":{\"backend\":\"selective_kick\",\"max_gradient_bits\":4}},"
     ++ "\"qft\":{},\"schema\":\"forshor.design-local/v1\",\"synthesis\":{\"global\":\"direct\"}}")
#guard (({ data := some exactDirect, step4 := some (.selectiveKick { maxGradientBits := 32 }) } : FullRunDesign)).body?.isSome
-- the kick body is the synthesis body when the design sets no kick
#guard (({ step2 := some .fallback, synthesis := some .direct } : FullRunDesign)).jsonWithKicks.compress
  == (({ step2 := some .fallback, synthesis := some .direct } : FullRunDesign)).jsonWithSynthesis.compress
-- bodies that were serialized before are unchanged by the kick body
#guard (({ step2 := some (.catalytic ceil1e3) } : FullRunDesign)).body?.isSome
#guard (({ step2 := some .fallback } : FullRunDesign)).body?.map Lean.Json.compress
  == (({ step2 := some .fallback } : FullRunDesign)).bodyOld?.map Lean.Json.compress
-- refused: Step 1 and Step 5, bits outside 4..32, a catalytic step beside a kick, a topology, the exponent family
#guard (({ step1 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ step5 := some (.selectiveKick { maxGradientBits := 8 }) } : FullRunDesign)).body? == none
#guard (({ step4 := some (.selectiveKick { maxGradientBits := 3 }) } : FullRunDesign)).body? == none
#guard (({ step4 := some (.selectiveKick { maxGradientBits := 33 }) } : FullRunDesign)).body? == none
#guard (({ step2 := some (.catalytic ceil1e3), step4 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ multiplier := .splitCompare, step4 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ multiplier := .quotientStream, step2 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ exponent := some exactDirect, step4 := some .selectiveKick } : FullRunDesign)).body? == none
#guard (({ exponentRotations := some .fallback, step4 := some .selectiveKick } : FullRunDesign)).body? == none
-- the qualified profiles keep their labels and are not declared by a body
#guard FullRunDesign.splitStep4Kicks.label? == some "split-step4-kicks"
#guard FullRunDesign.splitStep4Kicks.body? == none

end Shor
