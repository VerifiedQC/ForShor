import Lean.Elab.Deriving.FromToJson
import ForShor.ShorVerification.Framework.AbstractMachine.LowGate

namespace Shor
open Lean

-- These positional encodings use register projections directly, independently
-- of the production register/angle JSON printers.
local instance : ToJson Reg := ⟨fun r => toJson r.qubits⟩
local instance : ToJson ExtReg := ⟨fun r => Json.arr #[toJson r.active, toJson r.reserve]⟩
local instance : ToJson Angle := ⟨fun θ => Json.arr #[toJson θ.num, toJson θ.den]⟩

-- Lean generates the constructor tags and operand packing from the pinned datatype.
deriving instance ToJson for LowGate

/-- The original admitted syntax in physical execution order. Each leaf retains
    the accumulated adjoint parity even on a self-adjoint primitive. -/
def LowGate.referenceInstructions (g : LowGate) (inverse : Bool := false) : List Json :=
  match g with
  | .id => []
  | .adj u => referenceInstructions u (!inverse)
  | .seq u v =>
    if inverse then referenceInstructions v true ++ referenceInstructions u true
    else referenceInstructions u false ++ referenceInstructions v false
  | leaf => [Json.arr #[toJson inverse, toJson leaf]]

attribute [-instance] instToJsonLowGate_approxQFT

end Shor
