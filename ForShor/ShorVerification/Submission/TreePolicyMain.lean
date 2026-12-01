import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Submission.TreeDocument

/-!
# Print the document of a tree submission

Run after `TreePolicyCheck.lean` has built. Arguments are operand widths to
price at. A width written `p64` is also priced by walking the real plan, and
`m32` also from the built circuit, as cross-checks of the recurrence.

    lean --run TreePolicyMain.lean 2048 p64 m24

Evaluation only. The checker binds the printed `raw` field to the submitted
object by a kernel proof in a generated audit module.
-/

open Shor Shor.TreeDoc

def parseWidth (arg : String) : Option (ℕ × ℕ) :=
  if arg.startsWith "m" then (arg.drop 1).toNat?.map fun n => (n, 2)
  else if arg.startsWith "p" then (arg.drop 1).toNat?.map fun n => (n, 1)
  else arg.toNat?.map fun n => (n, 0)

def main (args : List String) : IO UInt32 := do
  let s := TreePolicySubmission.policy
  let mut prices : List Price := []
  for arg in args do
    match parseWidth arg with
    | none =>
        IO.eprintln s!"not a width: {arg}"
        return 2
    | some (n, level) =>
        match price s n level with
        | .ok p => prices := prices ++ [p]
        | .error e =>
            IO.eprintln e
            return 2
  IO.println (document s prices)
  return 0
