import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.AFPTPSymbolic
import ForShor.ShorVerification.Submission.Policies.AfPtp2048
import ForShor.ShorVerification.Submission.Policies.NonDyadicPtp
import ForShor.ShorVerification.Submission.PTPShave

/-!
# The symbolic `shave_ptp_ir`: small-width agreement cells

The PTP bands of `AfPtp2048` are moved down (k3 from 9, k2 from 4), as in `Tests/ShavePTP.lean`; the PP children
are lowered by `ofPolicyShaved` of Karatsuba; the weight oracle is arbitrary (`testW`).
* The symbolic entry, instantiated, agrees gate by gate with `PTP.AF.lowerW` (the real circuit at the same
  weights), at leaves and at k2 and k3 nodes, equal and unequal widths.
* `countAt` (the structural count) = `census3` = the resources of the real circuit.
* The document has the same templates at every top call (its size does not depend on `n`).
* The printed keys (`shaveJsonSym`): one census row with `census_agrees = true`.
* **Non-dyadic points (upstream #99, COMPAT #36):** the same three checks on `NonDyadicPtp` (`k = 2` on `0, ∞, 1, 3`),
  its band moved down to 4. The AF rule `ptpShaveObligation` (a ±1 entry in every point row) holds for it.
-/

namespace Shor.Emit.Tests.ShavePTPSym

open Shor PTP PolicySubmission.Policies

def ptpSmall : PTPPolicy where
  bands := [⟨9, AfPtp2048.tbl0⟩, ⟨4, AfPtp2048.tbl1⟩]

def ppSmall : ShorLoweringPolicy := smallPolicy

def testW (T : PTPTable) (W l : ℕ) : ℚ := ((T.k * 7 + l + 1 : ℕ) : ℚ) / ((W + 3 : ℕ) : ℚ)

def D := AFPTPSym.doc ppSmall ptpSmall

def agrees (wx wy wz : ℕ) : Bool :=
  match AFPTPSym.instantiateAt ppSmall ptpSmall testW D wx wy wz (3 / 7) with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (AFPTPIR.realAt ppSmall ptpSmall testW wx wy wz (3 / 7))

-- leaves (below every band), k2 nodes, a k3 node, unequal widths and empty residues
#guard agrees 3 3 3 && agrees 2 3 1
#guard agrees 4 4 4 && agrees 5 4 6 && agrees 4 5 6
#guard agrees 5 5 5 && agrees 6 6 6 && agrees 4 4 6
#guard agrees 9 9 9

def countsAgree (wx wy wz : ℕ) : Bool :=
  let s : AFPTPIR.Sig3 := ⟨wx, wy, wz, true, true, true⟩
  match AFPTPSym.countAt D "shave_ptp" [wx, wy, wz] with
  | .error _ => false
  | .ok c => c == AFPTPIR.census3 ppSmall ptpSmall s &&
      c == LowGate.resources shorGateResourceModel (AFPTPIR.realAt ppSmall ptpSmall testW wx wy wz (3 / 7))

#guard countsAgree 3 3 3 && countsAgree 4 4 4 && countsAgree 5 4 6 && countsAgree 6 6 6 && countsAgree 9 9 9
-- a larger call: structural count against the generator count only (no gates built)
#guard match AFPTPSym.countAt D "shave_ptp" [40, 40, 40] with
  | .ok c => c == AFPTPIR.census3 ppSmall ptpSmall ⟨40, 40, 40, true, true, true⟩ && 0 < c.toffoli
  | .error _ => false
-- negative control: one CNOT off is refused
#guard match AFPTPSym.countAt D "shave_ptp" [4, 4, 4] with
  | .ok c => !(GateResources.seq c { cnot := 1 } == AFPTPIR.census3 ppSmall ptpSmall ⟨4, 4, 4, true, true, true⟩)
  | .error _ => false

-- the document does not depend on the top call: one template list for every n
#guard (D.templates.map (·.name)).length == (AFPTPSym.doc ppSmall ptpSmall).templates.length
#guard (D.templates.map (·.name)).Nodup

/-- The printed keys at a small top call. -/
def keysOK (n : ℕ) : Bool :=
  match AFPTPSym.shaveJsonSym ppSmall ptpSmall "PTPPolicySubmission.correct_shave" n with
  | .error _ => false
  | .ok kvs =>
      let j := Lean.Json.mkObj kvs
      (j.getObjValAs? String "schema" |>.toOption) == some "forshor.shave/v2" &&
      (j.getObjValAs? String "lowerer" |>.toOption) == some "Shor.PTP.AF.lower" &&
      (match j.getObjVal? "shave_census" with
        | .ok (.arr rows) => rows.size == 1 && rows.all fun r =>
            (r.getObjValAs? Bool "census_agrees" |>.toOption) == some true
        | _ => false) &&
      (j.getObjVal? "shave_ptp_ir" |>.toOption).isSome

#guard keysOK 6 && keysOK 12

/-! ## A non-dyadic PTP table (upstream #99): the point `3` -/

def ptpND : PTPPolicy where
  bands := [⟨4, NonDyadicPtp.table⟩]

def DND := AFPTPSym.doc ppSmall ptpND

def agreesND (wx wy wz : ℕ) : Bool :=
  match AFPTPSym.instantiateAt ppSmall ptpND testW DND wx wy wz (3 / 7) with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (AFPTPIR.realAt ppSmall ptpND testW wx wy wz (3 / 7))

#guard agreesND 3 3 3 && agreesND 4 4 4 && agreesND 5 4 6 && agreesND 6 6 6 && agreesND 8 8 8

def countsAgreeND (wx wy wz : ℕ) : Bool :=
  let s : AFPTPIR.Sig3 := ⟨wx, wy, wz, true, true, true⟩
  match AFPTPSym.countAt DND "shave_ptp" [wx, wy, wz] with
  | .error _ => false
  | .ok c => c == AFPTPIR.census3 ppSmall ptpND s &&
      c == LowGate.resources shorGateResourceModel (AFPTPIR.realAt ppSmall ptpND testW wx wy wz (3 / 7))

#guard countsAgreeND 4 4 4 && countsAgreeND 5 4 6 && countsAgreeND 8 8 8
#guard match AFPTPSym.shaveJsonSym ppSmall ptpND "PTPPolicySubmission.correct_shave" 8 with
  | .ok kvs => ((Lean.Json.mkObj kvs).getObjVal? "shave_ptp_ir" |>.toOption).isSome
  | .error _ => false
-- the AF PTP rule: every point row of the non-dyadic table has a ±1 entry (the board instance, 2048)
#guard Board.ptpShaveObligation NonDyadicPtp.policy
#guard !NonDyadicPtp.policy.allDyadic

end Shor.Emit.Tests.ShavePTPSym
