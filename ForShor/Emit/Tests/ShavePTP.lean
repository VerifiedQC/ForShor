import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.AFPTPTargets
import ForShor.ShorVerification.Submission.PTPShave
import ForShor.ShorVerification.Submission.Policies.AfPtp2048

/-!
# `shave_ptp_ir` and the PTP board's AF clause: small-width canaries

* **`shave_ptp_ir`** (`Reflect/AFPTPTargets.lean`). At small widths, with the PTP bands of
  `AfPtp2048` moved down (k3 from 9, k2 from 4) and the PP children lowered by `ofPolicyShaved` of
  Karatsuba, the instantiated entry must agree gate by gate with `PTP.AF.lowerW` at the same weights.
  The weight oracle is arbitrary (`testW`). The mirror is parametric, so this checks the extraction
  for every weight function. `lower_eq_W` (proved) ties the mirror at the real weights to the
  certified circuit.
* **The board clause** (`Shor.Board.ptpShaveObligation`): it holds for the shipped AF PTP ladder.
  A policy whose 2048 band would be the leaf fails it.

Widths stay at most 6: these run in the interpreter.
-/

namespace Shor.Emit.Tests.ShavePTP

open Shor PTP PolicySubmission.Policies

def ptpSmall : PTPPolicy where
  bands := [⟨9, AfPtp2048.tbl0⟩, ⟨4, AfPtp2048.tbl1⟩]

def ppSmall : ShorLoweringPolicy := smallPolicy

/-- An arbitrary weight oracle (not the real weights). -/
def testW (T : PTPTable) (W l : ℕ) : ℚ := ((T.k * 7 + l + 1 : ℕ) : ℚ) / ((W + 3 : ℕ) : ℚ)

def agrees (wx wy wz : ℕ) : Bool :=
  match AFPTPIR.doc ppSmall ptpSmall [(wx, wy, wz)] with
  | .error _ => false
  | .ok d => match AFPTPIR.instantiateAt ppSmall ptpSmall testW d wx wy wz (3 / 7) with
    | .error _ => false
    | .ok g => Reflect.lowGateAgrees g (AFPTPIR.realAt ppSmall ptpSmall testW wx wy wz (3 / 7))

-- Leaf (below every band), k2 nodes at equal and unequal widths (with empty residues).
#guard agrees 3 3 3
#guard agrees 4 4 4
#guard agrees 5 4 6
#guard agrees 4 5 6 && agrees 5 5 5 && agrees 4 4 6
-- The node really is a node, and its document carries the symbolic PP document it calls.
#guard match AFPTPIR.doc ppSmall ptpSmall [(4, 4, 4)] with
  | .ok d => d.templates.any (fun t => t.name == "shave_ptp_w4_4_4_sss") &&
      d.templates.any (fun t => t.name == "shave_cproduct") &&
      d.templates.any (fun t => t.name == "shave_cband_0")
  | .error _ => false

-- The board clause holds for the shipped AF PTP ladder, and fails where the 2048 band is the leaf.
example : Shor.Board.ptpShaveObligation AfPtp2048.policy = true := by decide +kernel
#guard !Shor.Board.ptpShaveObligation { bands := [⟨4096, AfPtp2048.tbl0⟩] }

end Shor.Emit.Tests.ShavePTP
