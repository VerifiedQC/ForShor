import ForShor.Emit.Json.Common

namespace ArithmeticAQFT.Emit
open Shor Lean

private def instruction (op : String) (fields : List (String × Json)) :=
  Json.mkObj (("op", Json.str op) :: fields)

private def sequence (body : List Json) := instruction "seq" [("body", toJson body)]

/-- Flatten sequence association while retaining explicit adjoint nodes. -/
private def instructions : LowGate → List Json
  | .id => []
  | .seq a b => instructions a ++ instructions b
  | .adj g => [instruction "adj" [("body", sequence (instructions g))]]
  | .H q => [instruction "H" [("q", toJson q)]]
  | .X q => [instruction "X" [("q", toJson q)]]
  | .Phase q θ => [instruction "Phase" [("q", toJson q), ("angle", angleJson θ)]]
  | .CNOT c t => [instruction "CNOT" [("ctrl", toJson c), ("target", toJson t)]]
  | .Toffoli a b t => [instruction "Toffoli" [("c1", toJson a), ("c2", toJson b), ("target", toJson t)]]
  | .RadixReverse r m => [instruction "RadixReverse" [("r", regJson r), ("m", toJson m)]]
  | .Negate r => [instruction "Negate" [("r", extRegJson r)]]
  | .AddScaled dst src negSrc shift => [instruction "AddScaled" [("dst", extRegJson dst),
      ("src", extRegJson src), ("negSrc", toJson negSrc), ("shift", toJson shift)]]
  | .ShiftL r n => [instruction "ShiftL" [("r", extRegJson r), ("n", toJson n)]]
  | .ShiftR r n => [instruction "ShiftR" [("r", extRegJson r), ("n", toJson n)]]
  | .zeroExtend r n => [instruction "zeroExtend" [("r", extRegJson r), ("n", toJson n)]]
  | .signExtend r n => [instruction "signExtend" [("r", extRegJson r), ("n", toJson n)]]
  | .zeroDealloc r n => [instruction "zeroDealloc" [("r", extRegJson r), ("n", toJson n)]]
  | .signDealloc r n => [instruction "signDealloc" [("r", extRegJson r), ("n", toJson n)]]

def circuitJson (g : LowGate) : Json := sequence (instructions g)

end ArithmeticAQFT.Emit
