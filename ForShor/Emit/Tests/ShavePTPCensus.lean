import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.AFPTPCensus
import ForShor.ShorVerification.Submission.Policies.AfPtp2048

/-!
# The PTP `.shave` document's census and keys: small-width agreement cells

The PTP bands of `AfPtp2048` are moved down (k3 from 9, k2 from 4), as in `Tests/ShavePTP.lean`, and the PP
children are lowered by `ofPolicyShaved` of Karatsuba. At each call, four counts must agree:

* the structural count of the printed IR (`docCount3`);
* `census3`, the count from the circuit generator;
* `LowGate.resources` of the instantiated entry (an arbitrary weight oracle);
* `LowGate.resources` of the real circuit (`PTP.AF.lowerW`, same weights).

The keys `shaveJson3` prints are checked too: the schema, the lowerer, one census row at the top call with
`census_agrees = true`, and the IR under `shave_ptp_ir`. A negative control: a census off by one CNOT is refused.
Widths stay at most 6 (interpreted).
-/

namespace Shor.Emit.Tests.ShavePTPCensus

open Shor PTP PolicySubmission.Policies AFPTPIR

def ptpSmall : PTPPolicy where
  bands := [⟨9, AfPtp2048.tbl0⟩, ⟨4, AfPtp2048.tbl1⟩]

def ppSmall : ShorLoweringPolicy := smallPolicy

def testW (T : PTPTable) (W l : ℕ) : ℚ := ((T.k * 7 + l + 1 : ℕ) : ℚ) / ((W + 3 : ℕ) : ℚ)

def counts (wx wy wz : ℕ) : Option (GateResources × GateResources × GateResources × GateResources) :=
  let s : Sig3 := ⟨wx, wy, wz, true, true, true⟩
  match doc ppSmall ptpSmall [(wx, wy, wz)] with
  | .error _ => none
  | .ok d => match docCount3 ppSmall d s, instantiateAt ppSmall ptpSmall testW d wx wy wz (3 / 7) with
    | .ok dc, .ok g =>
        some (dc, census3 ppSmall ptpSmall s, LowGate.resources shorGateResourceModel g,
          LowGate.resources shorGateResourceModel (realAt ppSmall ptpSmall testW wx wy wz (3 / 7)))
    | _, _ => none

def allAgree (wx wy wz : ℕ) : Bool :=
  match counts wx wy wz with
  | some (a, b, c, e) => a == b && b == c && c == e
  | none => false

-- Leaf (below every band), k2 nodes at equal and unequal widths (with empty residues).
#guard allAgree 3 3 3
#guard allAgree 4 4 4
#guard allAgree 5 4 6
#guard allAgree 4 5 6 && allAgree 5 5 5 && allAgree 6 6 6
-- Non-trivial: the 4x4x4 node has Toffolis and PP children (CCPhase-level counts), not just a grid.
#guard match counts 4 4 4 with
  | some (a, _, _, _) => 0 < a.toffoli && 0 < a.cnot && 0 < a.rz
  | none => false
-- Negative control: a count one CNOT off disagrees.
#guard match counts 4 4 4 with
  | some (a, b, _, _) => !(GateResources.seq a { cnot := 1 } == b)
  | none => false

/-- The printed keys at a small top call. -/
def keysOK (n : ℕ) : Bool :=
  match shaveJson3 ppSmall ptpSmall "PTPPolicySubmission.correct_shave" n with
  | .error _ => false
  | .ok kvs =>
      let j := Lean.Json.mkObj kvs
      (j.getObjValAs? String "schema" |>.toOption) == some "forshor.shave/v2" &&
      (j.getObjValAs? String "lowerer" |>.toOption) == some "Shor.PTP.AF.lower" &&
      (j.getObjValAs? String "submitted_overflow" |>.toOption) == some "shave" &&
      (match j.getObjVal? "shave_census" with
        | .ok (.arr rows) => rows.size == 1 && rows.all fun r =>
            (r.getObjValAs? Bool "census_agrees" |>.toOption) == some true &&
            (r.getObjValAs? Nat "wx" |>.toOption) == some n &&
            (r.getObjValAs? Nat "cnot" |>.toOption).isSome
        | _ => false) &&
      (j.getObjVal? "shave_ptp_ir" |>.toOption).isSome

#guard keysOK 4 && keysOK 5

end Shor.Emit.Tests.ShavePTPCensus
