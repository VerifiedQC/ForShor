import ForShor.Emit.Reflect.AFFullDoc
import ForShor.Emit.Reflect.AFQuotient
import ForShor.Emit.Tests.Common

/-!
# The printed `.shave` document of a quotient-stream profile (lane Q)

`AFSym.fullBoardDocumentJson … (quotient := true)` with `AFSym.Quotient.quotientDoc` as `shave_ir` (the
`forshor_policy_submission` print path): the entry is the quotient round, neither of J5's rounds (`shave_shor`,
`shave_readout_round`) is printed, the W1 templates are, the label is 4,412 (RS = MF, strict 4,413), and the certificate
is pending. The J5 document (`quotient := false`) is unchanged.
-/

namespace Shor.Emit.Tests.ShaveQuotientDoc

open Shor Lean

def has (s pat : String) : Bool := (s.splitOn pat).length > 1

def qdoc : Json :=
  AFSym.fullBoardDocumentJson Emit.Tests.smallPolicy [(6, 6)] [(6, 6)] false true .rossSelinger
    (some (AFSym.Quotient.quotientDoc Emit.Tests.smallPolicy)) (scopedM := false) (quotient := true)
def jdoc : Json :=
  AFSym.fullBoardDocumentJson Emit.Tests.smallPolicy [(6, 6)] [(6, 6)] false true .rossSelinger
    (some (AFSym.fullDoc Emit.Tests.smallPolicy)) (scopedM := false)

def irText (d : Json) : String := ((d.getObjVal? "shave_ir").toOption.map (·.compress)).getD ""

#guard has (irText qdoc) "\"shave_quotient_readout_round\"" && has (irText qdoc) "\"shave_q_step4\""
#guard !has (irText qdoc) "\"shave_shor\"" && !has (irText qdoc) "\"shave_readout_round\""
#guard has (irText jdoc) "\"shave_readout_round\"" && !has (irText jdoc) "\"shave_q_step4\""
#guard ((qdoc.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? Nat "qubits").toOption) == some 4412
#guard ((qdoc.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? Nat "qubits_strict").toOption) == some 4413
#guard (qdoc.getObjValAs? String "certificate").toOption == some "Shor.AF.Quotient.quotientSemiclassicalCorrect"
#guard ((jdoc.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? Nat "qubits").toOption) == some 8799
#guard (qdoc.getObjVal? "quotient_stream").isOk && !(jdoc.getObjVal? "quotient_stream").isOk

end Shor.Emit.Tests.ShaveQuotientDoc
