import ForShor.Emit.Reflect.AFSymbolic
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed
import ForShor.ShorVerification.Submission.TreeDocument
import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.PhaseLeaf

/-!
# The records an ancilla-free document binds its circuit to

* **`bands`** (PP and full-board `.shave` documents, `forshor.shave/v2`): the bands the lowerer
  `ofPolicyShaved P` reads, widest first, in the policy-JSON shape the submissions checker parses
  (`shave_law.bands_of`): `[{threshold, k, point_order}]`, a point spelled `"0"`, `"-2"`, `"inf"`, `"1/2"`,
  `"-1/4"` (`Point.int z`, `Point.frac 0`, `Point.frac m` for `1/m`). The `shave_ir`'s `coeff(phi, l, W)`
  indexes these bands' concatenated points in this order.
* **`raw`** (the tree's `.shave` document, `forshor.shave-tree/v1`): the tree record `TreeDoc.raw s`, the same
  record the tree's `.grow` document prints (`TreeDoc.jRaw`; `TreeRouteCanary.docBinding` binds it by kernel):
  bands with points and ops, `exact_widths`, `scratch_negation`, the preorder `tree`.

`bandsOf_ofPolicyShaved` and `treeRecord_binds` say the printed records are what the lowerers
(`ofPolicyShaved P`, `ofTreeShaved s.policy s.tree`) read. Cells: `Emit/Tests/ShaveRecords.lean`.
-/

namespace Shor
namespace AFSym

open Lean (Json toJson)
open Operations

/-- A point as the policy JSON spells it. -/
def pointString : Point → String
  | .int z => toString z
  | .frac m => if m = 0 then "inf" else if 0 < m then s!"1/{m}" else s!"-1/{-m}"

/-- The bands a lowerer reads: threshold, arity and points, widest first. -/
def bandsOf (L : PhaseProductLowerer) : List (ℕ × ℕ × List Point) :=
  L.policy.bands.map fun b => (b.threshold, b.table.k, b.table.pts)

theorem bandsOf_ofPolicyShaved (P : ShorLoweringPolicy) :
    bandsOf (PhaseProductLowerer.ofPolicyShaved P) = P.bands.map fun b => (b.threshold, b.table.k, b.table.pts) :=
  rfl

theorem bandsOf_ofTreeShaved (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    bandsOf (PhaseProductLowerer.ofTreeShaved P t) = bandsOf (PhaseProductLowerer.ofPolicyShaved P) :=
  rfl

def bandsJsonOf (bs : List (ℕ × ℕ × List Point)) : Json :=
  Json.arr (bs.map fun b => Json.mkObj [("threshold", toJson b.1), ("k", toJson b.2.1),
    ("point_order", Json.arr (b.2.2.map fun p => Json.str (pointString p)).toArray)]).toArray

/-- **The `bands` key** of a `.shave` document of `P`: the bands `ofPolicyShaved P` lowers with. -/
def bandsJson (P : ShorLoweringPolicy) : Json :=
  bandsJsonOf (bandsOf (PhaseProductLowerer.ofPolicyShaved P))

/-- The checker's reading of a point (`shave_law.parse_point`); used by the agreement cells. -/
def parsePoint (s : String) : Option Point :=
  if s = "inf" then some (.frac 0)
  else match s.splitOn "/" with
    | [n, d] => do
        let n ← n.toInt?
        let d ← d.toInt?
        if n.natAbs = 1 ∧ d ≠ 0 then some (.frac (n * d)) else none
    | [z] => Point.int <$> z.toInt?
    | _ => none

/-- The checker's reading of a `bands` key; used by the agreement cells. -/
def parseBands (j : Json) : Option (List (ℕ × ℕ × List Point)) := do
  let arr ← j.getArr?.toOption
  arr.toList.mapM fun b => do
    let th ← (b.getObjValAs? ℕ "threshold").toOption
    let k ← (b.getObjValAs? ℕ "k").toOption
    let pts ← (b.getObjValAs? (Array String) "point_order").toOption
    let ps ← pts.toList.mapM parsePoint
    pure (th, k, ps)

/-- `TreeDoc.jRaw` as a `Json` value (the same keys and values). -/
def rawJson (r : TreeDoc.Raw) : Json :=
  Json.mkObj
    [("bands", Json.arr (r.bands.map fun b =>
        Json.mkObj [("threshold", toJson b.threshold), ("k", toJson b.k),
          ("points", Json.arr (b.points.map fun p => Json.arr #[toJson p.1, toJson p.2]).toArray),
          ("ops", Json.arr (b.ops.map fun op => Json.arr (op.map toJson).toArray).toArray)]).toArray),
     ("exact_widths", toJson r.exactWidths),
     ("scratch_negation", toJson r.scratchNegation),
     ("tree", Json.arr (r.tree.map toJson).toArray)]

/-- **The tree record** of a tree submission (`raw`). -/
def treeRecordJson (s : ShorTreeSubmission) : Json := rawJson (TreeDoc.raw s)

/-- The printed tree record is what `ofTreeShaved s.policy s.tree` lowers with: its preorder is `s.tree`'s and its
bands (thresholds, arities, points) are the lowerer's. -/
theorem treeRecord_binds (s : ShorTreeSubmission) :
    (TreeDoc.raw s).tree = TreeDoc.rawTree s.tree ∧
      (TreeDoc.raw s).bands.map (fun b => (b.threshold, b.k, b.points)) =
        (bandsOf (PhaseProductLowerer.ofTreeShaved s.policy s.tree)).map
          (fun b => (b.1, b.2.1, b.2.2.map TreeDoc.rawPoint)) := by
  refine ⟨rfl, ?_⟩
  simp only [TreeDoc.raw, bandsOf, PhaseProductLowerer.ofTreeShaved_policy, ShorTreeSubmission.policy,
    ShorPolicySubmission.policy_bands, List.map_map]
  rfl

/-! ## Qubit labels (`BUILD_SCOPE.md` §1b: Q as (convention, synthesis, `register_width`))

Every printed label has the same keys. `lean_qubits` is the board figure under Ross–Selinger (the theorem's value).
`synthesis` names the method the figures are for (`synthesisOf`: a `rotations` leaf's method, else the full-run
design's global method, else Ross–Selinger) and `synthesis_scoped` whether the design sets per-family or per-step
methods (priced by the consumer). A **measured** method (`fallback`, `mixedFallback`: one measured synthesis ancilla,
live only while a rotation runs) adds the board's window extra to `qubits` (derived, not Lean-certified) and "plus one
measured ancilla" to the chip `label`; `direct` adds no qubit. `qubits_strict` is `qubits` + 1 on the same synthesis
(a convention, `strict_status`). -/

/-- The synthesis methods that hold one measured ancilla while a rotation runs. -/
def measuredAncilla : RotationBackend → Bool
  | .fallback | .mixedFallback => true
  | _ => false

/-- Mixed fallback or the default, from a flag (the agreement cells' spelling of the MF rows). -/
def mfm (mf : Bool) : RotationBackend := if mf then .mixedFallback else .rossSelinger

/-- The printed synthesis name. -/
def synthesisName : RotationBackend → String
  | .rossSelinger => "ross-selinger"
  | .fallback => "fallback"
  | .direct => "direct"
  | .mixedFallback => "mixed-fallback"

/-- The method a document's figures are for: a `rotations` leaf's (if not the default), else the design's global
`synthesis`, else Ross–Selinger. -/
def synthesisOf (l : PhaseLeaf) (d : FullRunDesign) : RotationBackend :=
  match l with
  | .rotations m => if m == .rossSelinger then d.synthesis.getD .rossSelinger else m
  | _ => d.synthesis.getD .rossSelinger

/-- The method of a `rotations` leaf (the default for every other leaf): what the PhaseProduct board's figures are
for. The PP board is priced without the full-run design, so its label reads the leaf only. -/
def leafMethod (l : PhaseLeaf) : RotationBackend :=
  match l with
  | .rotations m => m
  | _ => .rossSelinger

/-- The design sets a measured method on some family or step (the consumer prices it per window). -/
def scopedMeasured (d : FullRunDesign) : Bool :=
  [d.dataRotations, d.workRotations, d.scratchRotations, d.exponentRotations, d.comparatorRotations].any
    (fun o => o.any measuredAncilla) ||
  [d.step1, d.step2, d.step4, d.step5].any fun o => o.any fun b => (b.method?.map measuredAncilla).getD false

/-- The design sets a per-family or per-step method at all. -/
def scopedMethods (d : FullRunDesign) : Bool :=
  [d.dataRotations, d.workRotations, d.scratchRotations, d.exponentRotations, d.comparatorRotations].any (·.isSome) ||
  [d.step1, d.step2, d.step4, d.step5].any fun o => o.any fun b => b.method?.isSome

/-- The label keys shared by every `.shave` document. `rm` is the synthesis, `scopedM` whether a per-scope measured
method is set (it counts as measured for the window extra). -/
def labelJson (design chipBase convention : String) (lean mfExtra : ℕ) (rm : RotationBackend)
    (leanStatus scope thm mfArgument : String) (extra : List (String × Json) := []) (scopedM : Bool := false) :
    Json :=
  let measured := measuredAncilla rm || scopedM
  let q := lean + (if measured then mfExtra else 0)
  Json.mkObj ([("design", Json.str design), ("convention", Json.str convention)] ++ extra ++
    [("lean_qubits", toJson lean),
     ("lean_qubits_rule", Json.str "Ross-Selinger rotations (no synthesis ancilla); the theorem's value"),
     ("lean_qubits_status", Json.str leanStatus),
     ("synthesis", Json.str (synthesisName rm)),
     ("synthesis_scoped", toJson scopedM),
     ("label", Json.str (chipBase ++ (if measured then ", plus one measured ancilla" else ""))),
     ("synthesis_ancilla", Json.mkObj [("qubits", toJson (if measured then mfExtra else 0)),
        ("measured", toJson measured),
        ("status", Json.str "derived (not Lean-certified): Lean models no synthesis ancilla"),
        ("argument", Json.str mfArgument)]),
     ("mixed_fallback", Json.mkObj [("qubits", toJson (if rm == .mixedFallback then mfExtra else 0)),
        ("status", Json.str "derived (not Lean-certified): Lean models no mixed-fallback ancilla"),
        ("argument", Json.str mfArgument)]),
     ("qubits", toJson q),
     ("qubits_status", Json.str (if measured then
        "derived (not Lean-certified): measured-synthesis figure, plus one measured ancilla where a rotation is live; see synthesis_ancilla.argument"
        else if rm == .direct then leanStatus ++ " (direct synthesis adds no qubit)" else leanStatus)),
     ("qubits_strict", toJson (q + 1)),
     ("strict_rule", Json.str "qubits + 1 on the same synthesis: a 4-T in-place Toffoli with its clean ancilla (ReferenceAF.strictQubits)"),
     ("strict_status", Json.str "convention: the board figure + 1, not Lean-modelled; an upper bound"),
     ("scope", Json.str scope), ("theorem", Json.str thm)])

/-- **The product label** of the PP board (`tree = false`: `ofPolicyShaved P`; `tree = true`: `ofTreeShaved P t`) at
`n = 2048`: `2n` from the operands (every policy, every tree), plus the measured ancilla under a measured method. -/
def productLabel (tree : Bool) (rm : RotationBackend) (scopedM : Bool := false) : Json :=
  labelJson (if tree then "ancilla-free PhaseProduct, tree lowerer (ofTreeShaved)" else "ancilla-free PhaseProduct (ofPolicyShaved)")
    "ancilla-free" "board: a Toffoli takes no extra qubit; the product's peak from its operands" 4096 1 rm
    "Lean-certified: the theorem's value (peak = x.width + z.width from the operands)"
    "the signed phase product's peak at n = 2048 (2n)"
    (if tree then "Shor.PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits"
      else "Shor.PhaseProductLowerer.ofPolicyShaved_signedPhaseProductQubits")
    "the measured synthesis ancilla (fallback, mixed fallback) is live while the product's rotations are synthesized: it adds one qubit (4,097)"
    [] scopedM

/-- **The PTP label** at `n = 2048`: at most `3n` used qubits (a bound on the touched qubits, not a peak). -/
def ptpLabel (rm : RotationBackend) : Json :=
  labelJson "ancilla-free PhaseTripleProduct (PTP.AF.lower, slices through ofPolicyShaved AfPp2048)" "ancilla-free"
    "board: a Toffoli takes no extra qubit; used qubits (the operands only)" 6144 1 rm
    "Lean-certified upper bound: at most 3n used qubits (Shor.PTP.AF.shaved_card, with Shor.PTP.AF.shaved_qubits: only the operands); 3n by count"
    "the used qubits of the PTP lowering at n = 2048: at most 3n (not a peak theorem)"
    "Shor.PTP.AF.shaved_card"
    "the measured synthesis ancilla (fallback, mixed fallback) is live while a rotation is synthesized: it adds one qubit (6,145)"

/-- The certificate of the tree document's printed product (`shave_ir`, entries `shave_tree` / `shave_ctree`). The
full board's is `full_board.certificate`. -/
def treeProductCertificate : String × String :=
  ("Shor.AF.treePlan_ready",
    "proved: Shor.AF.treePlan_ready : AF.TreePlanReadyStmt P t ∧ AF.TreeCPlanReadyStmt P t, every policy and tree (the printed product's lowering is correct); the full board's certificate is full_board.certificate")

/-- The tree's `.shave` document (`treeDocumentJson`) with the certificate of its printed product, its record (`raw`),
the bands key and the product's label. -/
def treeDocumentJsonWithRecord (s : ShorTreeSubmission) (rm : RotationBackend := .rossSelinger) (scopedM : Bool := false) :
    Json :=
  (treeDocumentJson s.policy s.tree treeProductCertificate.1).mergeObj
    (Json.mkObj [("certificate_status", Json.str treeProductCertificate.2),
      ("pp_certificate", Json.str "Shor.PhaseProductLowerer.ofTreeShaved (ready: Shor.AF.treePlan_ready; 2n: Shor.PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits)"),
      ("pp_qubit_label", productLabel true rm scopedM),
      ("raw", treeRecordJson s), ("bands", bandsJson s.policy)])

end AFSym
end Shor
