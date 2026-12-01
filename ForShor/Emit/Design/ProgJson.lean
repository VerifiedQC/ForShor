import ForShor.Emit.Json.Common
import ForShor.ShorVerification.ElemGate.DesignParameters.Statement

/-!
# Design JSON printer

Serializes a design's programs (`DesignParam.add` and `DesignParam.negate`) at one operand width, on placeholder
registers, as the `forshor.design/v1` document. An external tool builds the full circuit by putting these programs,
renamed, in place of each `AddScaled` and `Negate` of a `forshor.lowgate/v2` circuit. Renaming maps qubits and
classical bits by the same injective map, as `Prog.rename` does; `DesignParam.RenameInvariant` is the theorem that
this gives the design's program on the real registers.

A program is printed as a flat list of ops. Elementary circuits are flattened to their gates, with every adjoint
pushed to the leaves: a sequence is reversed, `Phase` takes the opposite angle, and the other gates are their own
inverses. Output-only tooling, with no proof obligations.
-/

namespace Shor

open Lean (Json)

/-- The gates of an elementary circuit in order, or of its adjoint when `inv`, with no `id`, `seq` or `adj` left. -/
def ElemGate.leaves (inv : Bool) : ElemGate → List ElemGate
  | .id => []
  | .seq U V => if inv then leaves inv V ++ leaves inv U else leaves inv U ++ leaves inv V
  | .adj U => leaves (!inv) U
  | .Phase q θ => [.Phase q (if inv then -θ else θ)]
  | g => [g]

/-- One elementary gate, with the op names and fields of `lowGateJson`. -/
def elemLeafJson : ElemGate → Json
  | .H q => Json.mkObj [("op", Json.str "H"), ("q", (q : Json))]
  | .X q => Json.mkObj [("op", Json.str "X"), ("q", (q : Json))]
  | .Phase q a => Json.mkObj [("op", Json.str "Phase"), ("q", (q : Json)), ("angle", angleJson a)]
  | .CNOT c t => Json.mkObj [("op", Json.str "CNOT"), ("ctrl", (c : Json)), ("target", (t : Json))]
  | .Toffoli c₁ c₂ t =>
    Json.mkObj [("op", Json.str "Toffoli"), ("c1", (c₁ : Json)), ("c2", (c₂ : Json)), ("target", (t : Json))]
  | .SWAP p q => Json.mkObj [("op", Json.str "SWAP"), ("p", (p : Json)), ("q", (q : Json))]
  | .id => Json.mkObj [("op", Json.str "id")]
  | .seq _ _ => Json.mkObj [("op", Json.str "seq")]
  | .adj _ => Json.mkObj [("op", Json.str "adj")]

/-- A branch condition as a JSON expression tree. -/
def condJson : Cond → Json
  | .const v => Json.mkObj [("op", Json.str "const"), ("value", Json.bool v)]
  | .bit c => Json.mkObj [("op", Json.str "bit"), ("c", (c : Json))]
  | .not e => Json.mkObj [("op", Json.str "not"), ("arg", condJson e)]
  | .and e e' => Json.mkObj [("op", Json.str "and"), ("args", Json.arr #[condJson e, condJson e'])]
  | .or e e' => Json.mkObj [("op", Json.str "or"), ("args", Json.arr #[condJson e, condJson e'])]

/-- The ops of a program in order: gates, `measure` and `if`, with every sequence flattened. -/
def Prog.opsJson : Prog → List Json
  | .skip => []
  | .gate E => (E.leaves false).map elemLeafJson
  | .seq P Q => P.opsJson ++ Q.opsJson
  | .measure q c => [Json.mkObj [("op", Json.str "measure"), ("q", (q : Json)), ("c", (c : Json))]]
  | .ifc e P Q => [Json.mkObj [("op", Json.str "if"), ("cond", condJson e),
      ("then", Json.arr P.opsJson.toArray), ("else", Json.arr Q.opsJson.toArray)]]

/-- A resource vector, with the field names of `Resources`. -/
def resourcesJson (r : Resources) : Json :=
  Json.mkObj [("toffoli", (r.toffoli : Json)), ("cnot", (r.cnot : Json)), ("h", (r.h : Json)),
    ("x", (r.x : Json)), ("rotation", (r.rotation : Json)), ("measure", (r.measure : Json))]

/-- One program with its placeholder registers and its resources. -/
def designProgJson (regs : List (String × Reg)) (P : Prog) : Json :=
  Json.mkObj [
    ("registers", Json.mkObj (regs.map fun (n, r) => (n, regJson r))),
    ("resources", resourcesJson P.resources),
    ("program", Json.arr P.opsJson.toArray)]

/-- The placeholder registers of the adder at width `w`: `a` on `[0, w)`, `b` on `[w, 2w)`, `anc` after them. -/
def DesignParam.addRegs (D : DesignParam) (w : ℕ) : Reg × Reg × Reg :=
  (Reg.interval 0 w, Reg.interval w w, Reg.interval (2 * w) (D.addAnc w))

/-- The placeholder registers of the negation at width `w`: `r` on `[0, w)`, `anc` after it. -/
def DesignParam.negateRegs (D : DesignParam) (w : ℕ) : Reg × Reg :=
  (Reg.interval 0 w, Reg.interval w (D.negateAnc w))

/-- The `forshor.design/v1` document of the design `D`, named `name`, at operand width `w`. -/
def emitDesign (name : String) (D : DesignParam) (w : ℕ) : Json :=
  let (a, b, anc) := D.addRegs w
  let (r, ranc) := D.negateRegs w
  let addRegs := [("a", a), ("b", b), ("anc", anc)]
  Json.mkObj [
    ("schema", Json.str "forshor.design/v1"),
    ("design", Json.str name),
    ("width", (w : Json)),
    ("bit_order", Json.str "lsb_first"),
    ("angle_unit", Json.str "pi"),
    ("add", designProgJson addRegs (D.add false a b anc)),
    ("sub", designProgJson addRegs (D.add true a b anc)),
    ("negate", designProgJson [("r", r), ("anc", ranc)] (D.negate r ranc))]

/-- The designs `forshor_design` can print, by name. -/
def designsByName : List (String × DesignParam) := [("cuccaro", cuccaroDesign), ("gidney", gidneyDesign)]

end Shor
