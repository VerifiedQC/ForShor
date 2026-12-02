import ApproxQFT.Examples.CompleteCore

def main (args : List String) : IO UInt32 := do
  let [mode] := args |
    IO.eprintln "usage: CompleteCoreRun.lean {summary|ir}"
    return 2
  unless ["summary", "ir"].contains mode do
    IO.eprintln "unknown complete AQFT example output mode"
    return 2
  match ArithmeticAQFT.Examples.CompleteCore.diagnosticReport (mode == "ir") with
  | .ok json =>
    IO.println json.compress
    return 0
  | .error message =>
    IO.eprintln message
    return 1
