import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.PrimitiveSynthesis

/-! # The PhaseProduct leaf

One declaration, `submittedPhaseLeaf : Shor.PhaseLeaf`, chooses how every PhaseProduct leaf phase of
the run is realised: the leaves of the reference multiplier's Step 1, 2, 4 and 5 products, the native
QFT twiddle products, and the HRS-PP-hybrid's product rows (its `qft`, `scaled_qft`, `approx_qft`,
`(c)phase_product` and balanced product rows). These are the sites `catalyticB2` covers.

* `rotations m`: synthesised rotations by the method `m`; `rotations .rossSelinger` is the default
  and is the same submission as omitting the declaration.
* `uniform`: `catalyticB2`'s rule (an automatic gradient width, worst-case carry). It is the same
  submission as `submittedPrimitive := .catalyticB2` and prints the same document.
* `cma ceiling maxLeafBits rest`: constant-multiply-accumulate leaves within the declared absolute
  error `ceiling`; with `maxLeafBits` only leaves of at most that many bits are catalytic and the
  wider ones keep rotations synthesised by `rest`.
* `signedProduct`: every leaf product is built by the signed-product arithmetic (`KickShell.signedProduct`)
  instead of the board's digital product: the same unitary, the same rotations and error budget, no
  phase-gradient register, no method and no ceiling. It prices fewer T and charges the extra qubits its
  leaves hold (`Shor.PhaseLeaf.charge`, `Framework/PhaseLeafQubits.lean`).

The full-run design's `stepN` fields keep their meaning and override the leaf on their step
(`FullRunDesign.withLeaf`). The leaf is a declaration, as the other selectors are: nothing here proves
the price. -/

namespace Shor

open Lean (Json)

/-- How every PhaseProduct leaf phase of the run is realised. -/
inductive PhaseLeaf where
  | rotations (method : RotationBackend := .rossSelinger)
  | uniform
  | cma (ceiling : ErrorCeiling) (maxLeafBits : Option Nat := none) (rest : RotationBackend := .rossSelinger)
  | signedProduct
  deriving BEq

namespace PhaseLeaf

/-- The declaration's name inside a submission's namespace. The one place it is spelled. -/
def declaration : Lean.Name := `submittedPhaseLeaf

/-- The document key the leaf is printed under. -/
def jsonKey : String := "submitted_phase_leaf"

/-- The default leaf, which omitting the declaration chooses: Ross–Selinger rotations. -/
def defaultLeaf : PhaseLeaf := .rotations .rossSelinger

/-- The leaf is the default one, the same as no declaration. -/
def isDefault : PhaseLeaf → Bool
  | .rotations .rossSelinger => true
  | _ => false

def isUniform : PhaseLeaf → Bool
  | .uniform => true
  | _ => false

def isCma : PhaseLeaf → Bool
  | .cma .. => true
  | _ => false

def isSignedProduct : PhaseLeaf → Bool
  | .signedProduct => true
  | _ => false

/-- The form string the signed-product leaf prints under `form`. The one place it is spelled. -/
def signedProductForm : String := "signed_product"

/-- The synthesis method of a `rotations` leaf other than the default. -/
def rotationMethod? : PhaseLeaf → Option RotationBackend
  | .rotations .rossSelinger => none
  | .rotations m => some m
  | _ => none

/-- The standalone-board primitive the leaf is: `uniform` is `catalyticB2`, so `submittedPrimitive`
is the legacy spelling of that one leaf. With a leaf other than `uniform` the declared primitive
stands (`leafTwice` refuses a non-default primitive beside a declared leaf). -/
def effectivePrimitive (p : PrimitiveSynthesis) : PhaseLeaf → PrimitiveSynthesis
  | .uniform => .catalyticB2
  | _ => p

/-- The step backend the leaf puts on a step the design leaves unset, or `none` when the leaf sets
no step field: the default (an unset step already is Ross–Selinger) and `uniform` (the primitive).
`rest` has no step-backend spelling: the per-step catalytic backend keeps the wide leaves on
Ross–Selinger rotations. `signedProduct` sets no step field (it is the leaf arithmetic, not a step backend). -/
def stepBackend? : PhaseLeaf → Option PhaseBackend
  | .rotations .rossSelinger => none
  | .rotations .fallback => some .fallback
  | .rotations .direct => some .direct
  | .rotations .mixedFallback => some .mixedFallback
  | .uniform => none
  | .cma c k _ => some (.catalytic c k)
  | .signedProduct => none

/-- The printed object, `none` for the forms that print no `submitted_phase_leaf`: the default
(nothing at all) and `uniform` (the legacy `submitted_primitive` object, `attestWith`). `max_error`
is the catalytic step's exact form, in lowest terms; `max_leaf_bits` and a default `rest` are
omitted. -/
def json? : PhaseLeaf → Option Json
  | .rotations .rossSelinger => none
  | .rotations m => some (Json.mkObj [("schema", Json.str "forshor.phase-leaf/v1"),
      ("form", Json.str "rotations"), ("method", Json.str m.label)])
  | .uniform => none
  | .cma e k r => some (Json.mkObj ([("schema", Json.str "forshor.phase-leaf/v1"),
      ("form", Json.str "cma"),
      ("max_error", Json.str s!"{(ErrorCeiling.canon e.scale e.units).1}e-{(ErrorCeiling.canon e.scale e.units).2}")]
      ++ (k.map fun k => [("max_leaf_bits", (k : Json))]).getD []
      ++ (if r == .rossSelinger then [] else [("rest", Json.str r.label)])))
  | .signedProduct => some (Json.mkObj [("schema", Json.str "forshor.phase-leaf/v1"),
      ("form", Json.str signedProductForm)])

/-- The document with `submitted_phase_leaf` added when the leaf prints one. -/
def attest (l : PhaseLeaf) (out : Json) : Json :=
  match l.json? with
  | none => out
  | some j => out.mergeObj (Json.mkObj [(jsonKey, j)])

/-- The document with the primitive and the leaf declared: the effective primitive's
`submitted_primitive` object (so `uniform` prints exactly what `catalyticB2` prints), then the leaf's
own object. -/
def attestWith (l : PhaseLeaf) (p : PrimitiveSynthesis) (scope : AttestScope) (out : Json) : Json :=
  l.attest ((effectivePrimitive p l).attest scope out)

/-- No leaf, or the default one: the document is the one the primitive alone printed. -/
theorem attestWith_default (p : PrimitiveSynthesis) (scope : AttestScope) (out : Json) :
    attestWith (.rotations .rossSelinger) p scope out = p.attest scope out := rfl

/-- `uniform` is the legacy `submittedPrimitive := .catalyticB2`, byte for byte. -/
theorem attestWith_uniform (scope : AttestScope) (out : Json) :
    attestWith .uniform .rossSelinger scope out = PrimitiveSynthesis.attest .catalyticB2 scope out := rfl

/-- The signed-product leaf prints exactly its two keys and is not the default. -/
theorem json?_signedProduct : PhaseLeaf.signedProduct.json? = some (Json.mkObj
    [("schema", Json.str "forshor.phase-leaf/v1"), ("form", Json.str "signed_product")]) := rfl

theorem isDefault_signedProduct : PhaseLeaf.signedProduct.isDefault = false := rfl

/-- The signed-product leaf sets no step field of the design and names no rotation method. -/
theorem stepBackend?_signedProduct : PhaseLeaf.signedProduct.stepBackend? = none := rfl

theorem rotationMethod?_signedProduct : PhaseLeaf.signedProduct.rotationMethod? = none := rfl

theorem effectivePrimitive_signedProduct (p : PrimitiveSynthesis) :
    PhaseLeaf.effectivePrimitive p .signedProduct = p := rfl

/-- The signed-product leaf prints the primitive's document plus `submitted_phase_leaf`. -/
theorem attestWith_signedProduct (p : PrimitiveSynthesis) (scope : AttestScope) (out : Json) :
    attestWith .signedProduct p scope out
      = (p.attest scope out).mergeObj (Json.mkObj [(jsonKey, Json.mkObj
          [("schema", Json.str "forshor.phase-leaf/v1"), ("form", Json.str "signed_product")])]) := rfl

end PhaseLeaf

/-- The effective design: the leaf on every phase-product step the design leaves unset. A step the
design sets is an override and keeps its value; every other field is the design's. The leaf's other
sites (the QFT twiddle products, the hybrid's product rows) have no field here; the rules that read
them read the leaf (`Shor.OptIn`). -/
def FullRunDesign.withLeaf (d : FullRunDesign) (l : PhaseLeaf) : FullRunDesign :=
  match l.stepBackend? with
  | none => d
  | some b => { d with step1 := some (d.step1.getD b), step2 := some (d.step2.getD b),
                       step4 := some (d.step4.getD b), step5 := some (d.step5.getD b) }

/-- The leaf sets step fields of the effective design: a `rotations` leaf other than the default, or a
`cma` leaf. Beside such a leaf an explicit `stepN := some .rossSelinger` is an override, not omission. -/
def PhaseLeaf.namesSteps (l : PhaseLeaf) : Bool := l.stepBackend?.isSome

/-- The document keeps an explicit Ross–Selinger step in the design body: beside a leaf that names the steps (it
overrides the leaf on its step), and beside the `uniform` leaf or `catalyticB2` (it overrides the primitive on its
step: the body does not drop the line, `FullRunDesign.bodyBesideLeaf?`). `p` is the declared primitive. With the
default leaf and the default primitive this is `false`, so the document is the one printed before. -/
def PhaseLeaf.keepsRossSelingerSteps (p : PrimitiveSynthesis) (l : PhaseLeaf) : Bool :=
  l.namesSteps || (PhaseLeaf.effectivePrimitive p l == .catalyticB2)

theorem PhaseLeaf.keepsRossSelingerSteps_default : PhaseLeaf.keepsRossSelingerSteps .rossSelinger (.rotations .rossSelinger) = false := rfl

/-- The steps the design sets to the Ross–Selinger default, as `phase_product` entries in the synthesis
body's spelling (`{"backend": "ross_selinger"}`). -/
def FullRunDesign.rossSelingerStepEntries (d : FullRunDesign) : List (String × Json) :=
  d.steps.filterMap fun (name, b) => match b with
    | some .rossSelinger => some (name, Json.mkObj [("backend", Json.str RotationBackend.rossSelinger.label)])
    | _ => none

/-- The design body beside a leaf that names the steps. `body?` omits an explicit Ross–Selinger step from
the catalytic body (an explicit default equals omission there); beside the leaf it overrides the leaf on
its step, so it is kept, under `phase_product` beside the catalytic steps. The synthesis body already
keeps it. A design without an explicit Ross–Selinger step has the body `body?` gives it. -/
def FullRunDesign.bodyBesideLeaf? (d : FullRunDesign) : Option Json :=
  if d.bodyAdmissible then
    let rs := d.rossSelingerStepEntries
    if rs.isEmpty then some d.json
    else some (d.json.mergeObj (Json.mkObj
      [("phase_product", (d.json.getObjValD "phase_product").mergeObj (Json.mkObj rs))]))
  else d.body?

/-- Without an explicit Ross–Selinger step the body beside a leaf is the body. -/
theorem FullRunDesign.bodyBesideLeaf?_eq (d : FullRunDesign) (h : d.rossSelingerStepEntries = []) :
    d.bodyBesideLeaf? = d.body? := by
  unfold FullRunDesign.bodyBesideLeaf? FullRunDesign.body?
  split <;> simp_all

theorem FullRunDesign.withLeaf_default (d : FullRunDesign) : d.withLeaf (.rotations .rossSelinger) = d := rfl

theorem FullRunDesign.withLeaf_uniform (d : FullRunDesign) : d.withLeaf .uniform = d := rfl

theorem FullRunDesign.withLeaf_signedProduct (d : FullRunDesign) : d.withLeaf .signedProduct = d := rfl

theorem PhaseLeaf.namesSteps_signedProduct : PhaseLeaf.signedProduct.namesSteps = false := rfl

/-- The leaf changes the steps only. -/
theorem FullRunDesign.withLeaf_steps_only (d : FullRunDesign) (l : PhaseLeaf) :
    { d.withLeaf l with step1 := d.step1, step2 := d.step2, step4 := d.step4, step5 := d.step5 } = d := by
  unfold FullRunDesign.withLeaf; cases l.stepBackend? <;> rfl

/-- A step the design sets is an override: the leaf does not change it. -/
theorem FullRunDesign.withLeaf_override (d : FullRunDesign) (l : PhaseLeaf) :
    (d.step1.isSome → (d.withLeaf l).step1 = d.step1) ∧ (d.step2.isSome → (d.withLeaf l).step2 = d.step2) ∧
    (d.step4.isSome → (d.withLeaf l).step4 = d.step4) ∧ (d.step5.isSome → (d.withLeaf l).step5 = d.step5) := by
  unfold FullRunDesign.withLeaf
  cases l.stepBackend? with
  | none => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | some b =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h <;> simp [hv]

end Shor
