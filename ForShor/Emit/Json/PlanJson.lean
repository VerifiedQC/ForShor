import ForShor.Emit.Json.LowGateJson
import ForShor.ShorVerification.Implementation.QFT.Statement

/-!
# Annotated plan printer

A printer over `PhaseLoweringPlan` (constructor for constructor) and
`QFTLoweringPlan` (`split` carries the twiddle). Unlike `lowGateJson` (which
walks the flat `LowGate` term `lowerGateRec`/`lowerQFTPlan` produce), this
walks the *plan* term those functions consume, so the recursive structure —
where each phase-product/QFT level begins and what its layout data was — is
still visible. It is not a mirror: `signedStep`/`cSignedStep` print exactly
the fields `standardSignedPhaseLoweringPlan`'s `.signedStep`/`.cSignedStep`
constructor carries (`phi, x, z, input_size, next_width, limb_width, coeffs`)
plus the nested `body`; the ancilla-free `signedBy`/`cSignedBy` print
`SignedPhaseProdBy`/`CSignedPhaseProdBy` (tagged `node: "signed_by"`, `kind: "shave"`) with their
operands and the nested `body`, and its
`CNOT`/`Toffoli` print as `lowGateJson` does; `signedBase`/`cSignedBase` print
`NaiveSignedPhaseProd`/`NaiveCSignedPhaseProd` together with their flat
`CPhase` expansion (obtained by handing this same leaf to `lowGateJson`)
under `expansion`, so a consumer can compare census on the same footing
without re-deriving the expansion itself.
-/

namespace Shor

open Lean (Json)
open Operations

/-- Printer over `PhaseLoweringPlan`, constructor for constructor. -/
partial def planJson {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate} :
    PhaseLoweringPlan P initSize U → Json
  | .id _ => Json.mkObj [("op", Json.str "id")]
  | .seq left right =>
      Json.mkObj [("op", Json.str "seq"), ("body", Json.arr #[planJson left, planJson right])]
  | .H _ q => Json.mkObj [("op", Json.str "H"), ("q", (q : Json))]
  | .X _ q => Json.mkObj [("op", Json.str "X"), ("q", (q : Json))]
  | .ShiftL _ r n => Json.mkObj [("op", Json.str "ShiftL"), ("r", extRegJson r), ("n", (n : Json))]
  | .ShiftR _ r n => Json.mkObj [("op", Json.str "ShiftR"), ("r", extRegJson r), ("n", (n : Json))]
  | .Negate _ r => Json.mkObj [("op", Json.str "Negate"), ("r", extRegJson r)]
  | .AddScaled _ dst src negSrc shift =>
      Json.mkObj [
        ("op", Json.str "AddScaled"), ("dst", extRegJson dst), ("src", extRegJson src),
        ("negSrc", Json.bool negSrc), ("shift", (shift : Json))
      ]
  | .zeroExtend _ r n =>
      Json.mkObj [("op", Json.str "zeroExtend"), ("r", extRegJson r), ("n", (n : Json))]
  | .signExtend _ r n =>
      Json.mkObj [("op", Json.str "signExtend"), ("r", extRegJson r), ("n", (n : Json))]
  | .zeroDealloc _ r n =>
      Json.mkObj [("op", Json.str "zeroDealloc"), ("r", extRegJson r), ("n", (n : Json))]
  | .signDealloc _ r n =>
      Json.mkObj [("op", Json.str "signDealloc"), ("r", extRegJson r), ("n", (n : Json))]
  | .RadixReverse _ r m =>
      Json.mkObj [("op", Json.str "RadixReverse"), ("r", regJson r), ("m", (m : Json))]
  | .signedBase phi x z =>
      Json.mkObj [
        ("op", Json.str "NaiveSignedPhaseProd"),
        ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("expansion", lowGateJson (LowGate.Naive_SignedPhaseProd phi x z))
      ]
  | .signedStep phi x z T _layout child =>
      Json.mkObj [
        ("op", Json.str "SignedPhaseProd"),
        ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("input_size", (initSize : Json)),
        ("next_width", ((nextSignedWidthBy P.widthRule x z T.ops : ℕ) : Json)),
        ("limb_width", ((phaseLimbWidth x z T.k : ℕ) : Json)),
        ("coeffs",
          Json.arr
            (((List.finRange (q T.k)).map
              (fun l => ratJson (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts l))).toArray)),
        ("body", planJson child)
      ]
  | .cSignedBase ctrl phi x z =>
      Json.mkObj [
        ("op", Json.str "NaiveCSignedPhaseProd"),
        ("ctrl", (ctrl : Json)), ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("expansion", lowGateJson (LowGate.Naive_CSignedPhaseProd ctrl phi x z))
      ]
  | .cSignedStep ctrl phi x z T _layout child =>
      Json.mkObj [
        ("op", Json.str "CSignedPhaseProd"),
        ("ctrl", (ctrl : Json)), ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("input_size", (initSize : Json)),
        ("next_width", ((nextSignedWidthBy P.widthRule x z T.ops : ℕ) : Json)),
        ("limb_width", ((phaseLimbWidth x z T.k : ℕ) : Json)),
        ("coeffs",
          Json.arr
            (((List.finRange (q T.k)).map
              (fun l => ratJson (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts l))).toArray)),
        ("body", planJson child)
      ]
  | .signedVia _ _ _ _ _ child => planJson child
  | .cSignedVia _ _ _ _ _ _ child => planJson child
  | .CNOT _ c t => lowGateJson (LowGate.CNOT c t)
  | .Toffoli _ c₁ c₂ t => lowGateJson (LowGate.Toffoli c₁ c₂ t)
  | .signedBy phi x z _ child =>
      Json.mkObj [
        ("op", Json.str "SignedPhaseProdBy"),
        ("node", Json.str "signed_by"), ("kind", Json.str "shave"),
        ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("input_size", (initSize : Json)),
        ("body", planJson child)
      ]
  | .cSignedBy ctrl phi x z _ child =>
      Json.mkObj [
        ("op", Json.str "CSignedPhaseProdBy"),
        ("node", Json.str "signed_by"), ("kind", Json.str "shave"),
        ("ctrl", (ctrl : Json)), ("phi", angleJson phi), ("x", extRegJson x), ("z", extRegJson z),
        ("input_size", (initSize : Json)),
        ("body", planJson child)
      ]

/-- Check 1's deep flattener: splice `seq` nodes fully (matching
`LowGate.flattenSeq`), substitute `SignedPhaseProd`/`CSignedPhaseProd`
annotations with their `expansion`/`body`, drop `id`. Used by
`pp`/`cpp`'s `annotated_eq_flat` check, which has nothing to do with the
extracted `Doc`. -/
partial def deepFlattenPlanJsonList (j : Json) : List Json :=
  match (j.getObjValD "op").getStr?.toOption with
  | some "id" => []
  | some "seq" =>
      match (j.getObjValD "body").getArr?.toOption with
      | some arr => arr.toList.flatMap deepFlattenPlanJsonList
      | none => [j]
  | some "SignedPhaseProd" | some "CSignedPhaseProd"
  | some "SignedPhaseProdBy" | some "CSignedPhaseProdBy" =>
      deepFlattenPlanJsonList (j.getObjValD "body")
  | some "NaiveSignedPhaseProd" | some "NaiveCSignedPhaseProd" =>
      -- `expansion` is itself `lowGateJson`'s output for a `LowGate.seq` term
      -- (or a single leaf) — splice it the same way, don't embed it opaquely.
      deepFlattenPlanJsonList (j.getObjValD "expansion")
  | _ => [j]

/-- Canonicalize a flattened list the same way `lowGateJson` would present a
top-level term: a single item as itself, `id` (an empty list) as `{"op":
"id"}`, otherwise as one `seq` node wrapping the whole n-ary list. -/
def wrapFlattened (items : List Json) : Json :=
  match items with
  | [] => Json.mkObj [("op", Json.str "id")]
  | [single] => single
  | _ => Json.mkObj [("op", Json.str "seq"), ("body", Json.arr items.toArray)]

/-- Check 1: deep-flattening the annotated plan's JSON equals `lowGateJson`
of the independently-computed flat term. -/
def check1_annotatedEqFlat (planJ : Json) (flat : LowGate) : Bool :=
  wrapFlattened (deepFlattenPlanJsonList planJ) == lowGateJson flat

/-- Printer over `QFTLoweringPlan`: `split` carries the twiddle angle and the
recursive left/right plans; the phase-product body between them is printed
through `planJson` (it is itself a `StandardPhaseLoweringPlan`, so its
`seq`/`zeroExtend`/`signedStep`/`zeroDealloc` shape prints exactly as any
other plan node — no special case is needed for it). -/
partial def qftPlanJsonOf
    {P : ShorLoweringPolicy} {r : Reg} :
    QFTLoweringPlan P r → Json
  | .empty r _ => Json.mkObj [("op", Json.str "id"), ("r", regJson r)]
  | .singleton r _ => Json.mkObj [("op", Json.str "H"), ("r", regJson r)]
  | .split r _hsize _ws _phaseInitSize phasePlan rightPlan leftPlan =>
      Json.mkObj [
        ("op", Json.str "QFT"),
        ("r", regJson r),
        ("left", regJson (leftReg r)),
        ("right", regJson (rightReg r)),
        ("phi", angleJson (qftPhi (regSize r))),
        ("phase_body", planJson phasePlan),
        ("right_body", qftPlanJsonOf rightPlan),
        ("left_body", qftPlanJsonOf leftPlan),
        ("radix_reverse_m", ((regSize r / 2 : ℕ) : Json))
      ]

end Shor
