import CoreFixture
import Hybrid.CircuitIR
import ForShor.Emit.Json.Common

namespace Hybrid.CoreExport

open Shor Lean ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

/-- The flattened sequence and lowGateJson bodies below are sourced from
ForShor/Emit/Json/LowGateJson.lean at the documented pin (SHA256
6699d8122f651fb84729d38a1bdaF30892ea100265a0a31b9198ca723e521cdb).
The upstream printer module's prebuilt closure is unavailable. The expressions
are unchanged except for the local name of flattenSeq. -/

def flattenSeq : LowGate → List LowGate
  | .id => []
  | .seq a b => flattenSeq a ++ flattenSeq b
  | g => [g]

/-- Serialize a lowered gate tree. Op names are exactly the `LowGate`
constructor names. `partial`: this is a plain structural tree traversal with
no proof obligations, and the equation compiler's ordinary termination check
does not see through the `flattenSeq` helper used for the `seq` case. -/
partial def lowGateJson : LowGate → Json
  | .id => Json.mkObj [("op", Json.str "id")]
  | .seq a b =>
      Json.mkObj [
        ("op", Json.str "seq"),
        ("body", Json.arr ((flattenSeq (.seq a b)).map lowGateJson).toArray)
      ]
  | .adj g =>
      Json.mkObj [("op", Json.str "adj"), ("body", lowGateJson g)]
  | .H q =>
      Json.mkObj [("op", Json.str "H"), ("q", (q : Json))]
  | .X q =>
      Json.mkObj [("op", Json.str "X"), ("q", (q : Json))]
  | .Phase q a =>
      Json.mkObj [("op", Json.str "Phase"), ("q", (q : Json)), ("angle", angleJson a)]
  | .CNOT ctrl target =>
      Json.mkObj [("op", Json.str "CNOT"), ("ctrl", (ctrl : Json)), ("target", (target : Json))]
  | .Toffoli c1 c2 target =>
      Json.mkObj [
        ("op", Json.str "Toffoli"),
        ("c1", (c1 : Json)), ("c2", (c2 : Json)), ("target", (target : Json))
      ]
  | .ShiftL r n =>
      Json.mkObj [("op", Json.str "ShiftL"), ("r", extRegJson r), ("n", (n : Json))]
  | .ShiftR r n =>
      Json.mkObj [("op", Json.str "ShiftR"), ("r", extRegJson r), ("n", (n : Json))]
  | .Negate r =>
      Json.mkObj [("op", Json.str "Negate"), ("r", extRegJson r)]
  | .AddScaled dst src negSrc shift =>
      Json.mkObj [
        ("op", Json.str "AddScaled"),
        ("dst", extRegJson dst), ("src", extRegJson src),
        ("negSrc", Json.bool negSrc), ("shift", (shift : Json))
      ]
  | .zeroExtend r n =>
      Json.mkObj [("op", Json.str "zeroExtend"), ("r", extRegJson r), ("n", (n : Json))]
  | .signExtend r n =>
      Json.mkObj [("op", Json.str "signExtend"), ("r", extRegJson r), ("n", (n : Json))]
  | .zeroDealloc r n =>
      Json.mkObj [("op", Json.str "zeroDealloc"), ("r", extRegJson r), ("n", (n : Json))]
  | .signDealloc r n =>
      Json.mkObj [("op", Json.str "signDealloc"), ("r", extRegJson r), ("n", (n : Json))]
  | .RadixReverse r m =>
      Json.mkObj [("op", Json.str "RadixReverse"), ("r", regJson r), ("m", (m : Json))]


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem candidate_encodes : (CircuitIR.encode CoreFixture.emitted).isSome = true := by
  decide +kernel

def fixtureMeta : Json := Json.mkObj [
  ("modulus", toJson ctx.N), ("multiplier", toJson ctx.c), ("data", regJson ctx.data.active),
  ("work", regJson ctx.work.active), ("control", toJson ctx.ctrl), ("flag", toJson ctx.flag),
  ("data_top", toJson (dataTop ctx)), ("step3_helper", toJson (step3Helper ctx)),
  ("step4_helper", toJson (step4Helper ctx)), ("kept", toJson (coreOwned ctx)),
  ("removed", toJson ctx.scratch.ownedQubits), ("addressed", toJson ((coreOwned ctx).filter fun q => q ∈ CoreFixture.emitted.usedQubits))
]

def exportCore : IO Unit := do
  match CircuitIR.encode CoreFixture.emitted with
  | none => throw (IO.userError "core fixture is not encodable")
  | some candidate =>
    let baseline := Json.mkObj [
      ("schema", .str "forshor.lowgate/v2"), ("bit_order", .str "lsb_first"),
      ("angle_unit", .str "pi"), ("circuit", lowGateJson CoreFixture.baseline)
    ]
    IO.println ("HYBRID_CORE_EXPORT " ++ (Json.mkObj [
      ("fixture", fixtureMeta), ("candidate", candidate.document), ("baseline", baseline)
    ]).compress)

#print axioms candidate_encodes
#print axioms CoreFixture.emitted_matches_baseline
#eval exportCore

end Hybrid.CoreExport

