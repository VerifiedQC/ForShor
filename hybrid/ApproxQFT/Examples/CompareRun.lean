import ApproxQFT.Comparison.Diagnostic

open ArithmeticAQFT.Comparison

def main : IO Unit := IO.println (report Diagnostic.frame Diagnostic.candidates).compress
