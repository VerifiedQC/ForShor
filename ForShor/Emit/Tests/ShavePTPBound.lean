import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.KickCensus
import ForShor.Emit.Reflect.AFRecords

/-!
# The PTP board's qubit labels under the owner's m1 rule (lane G)

The plain PTP's `3n` is `Lean-certified upper bound: Q ≤ 6,144 (Shor.PTP.AF.shaved_card)`, the kick-form PTP's
`3n + 1 + |cat| + |car|` the same under `Shor.PTP.AF.PTPKick.ptpKick_peak` (AF-B2u; AF-B3 derived); a measured synthesis
ancilla keeps the label derived. The kick-form label states the kick-form PTP's `Q`, the plain 6,144 as `qubits_plain`.
-/

namespace Shor.PTP.AF.PTPKick.BoundTests

open Shor Shor.AF

def str (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def nat (j : Lean.Json) (k : String) : Option ℕ := (j.getObjValAs? ℕ k).toOption

#guard (str (plainLabel (AFSym.ptpLabel .rossSelinger)) "qubits_status").startsWith
  "Lean-certified upper bound: Q ≤ 6,144 (Shor.PTP.AF.shaved_card)" &&
  (str (plainLabel (AFSym.ptpLabel .rossSelinger)) "lean_qubits_status").startsWith "Lean-certified upper bound: Q ≤ 6,144"
-- measured synthesis: derived (the ancilla is outside the bound)
#guard (str (plainLabel (AFSym.ptpLabel .mixedFallback)) "qubits_status").startsWith "derived"
-- direct synthesis keeps its note
#guard (str (plainLabel (AFSym.ptpLabel .direct)) "qubits_status").endsWith "(direct synthesis adds no qubit)"

/-- A kick-form choice at AF-B2u, `b = 40`: `Q = 3n + 1 + 2 (b − 3)`. -/
def kU : KickDoc.PPKick :=
  { form := .b2u, p := some { W := 40, g := 0 }, mstar := none, lay := layout 2048 37 37, census := {}, claim := 0,
    rounding := 0, Q := 3 * 2048 + 1 + 2 * 37 }

def kB3 : KickDoc.PPKick := { kU with form := .b3, p := none, Q := 3 * 2048 + 1 }

#guard let l := kickLabel kU (plainLabel (AFSym.ptpLabel .rossSelinger))
  nat l "qubits" == some 6219 && nat l "qubits_plain" == some 6144 && str l "theorem" == "Shor.PTP.AF.PTPKick.ptpKick_peak" &&
    str l "theorem_plain" == "Shor.PTP.AF.shaved_card" &&
    (str l "qubits_status").startsWith "Lean-certified upper bound: Q ≤ 6,219 (Shor.PTP.AF.PTPKick.ptpKick_peak)"
#guard let l := kickLabel kB3 (plainLabel (AFSym.ptpLabel .rossSelinger))
  nat l "qubits" == some 6145 && str l "theorem" == "none (derived)" && (str l "qubits_status").startsWith "derived"
#guard ((kickJsonPTP .defaultLeaf kU).getObjValD "qubits").getObjValAs? String "status" |>.toOption |>.any
  (·.startsWith "Lean-certified upper bound: Q ≤ 6,219")

end Shor.PTP.AF.PTPKick.BoundTests
