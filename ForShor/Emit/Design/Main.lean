import ForShor.Emit.Design.ProgJson

/-!
# `forshor_design` executable

`forshor_design <design> <w>` prints the `forshor.design/v1` document of a design at operand width `w`.
-/

open Shor

def designUsage : String :=
  "usage: forshor_design <design> <w>\n" ++
  "  design : " ++ ", ".intercalate (designsByName.map Prod.fst) ++ "\n" ++
  "  w : operand width (a natural number)\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | [name, wStr] =>
    match designsByName.lookup name, wStr.toNat? with
    | some D, some w =>
      IO.println (emitDesign name D w).compress
      return 0
    | _, _ =>
      IO.eprint designUsage
      return 1
  | _ =>
    IO.eprint designUsage
    return 1
