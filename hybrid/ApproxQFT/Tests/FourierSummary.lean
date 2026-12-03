import ApproxQFT.Proofs.FourierSummary
import ApproxQFT.Step5Residue
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.Decide

namespace ArithmeticAQFT.FourierSummaryChecks

open Shor

example : step5Residue 2 5 = 3 ∧ Shor.step5Constant 2 5 % 5 = 3 ∧
    step5Residue 3 10 = 4 ∧ Shor.step5Constant 3 10 % 10 = 4 ∧
    step5Residue 1 (2^2048-1) = 0 := by
  rw [← step5Residue_eq 2 5 (by decide) (by decide), ← step5Residue_eq 3 10 (by decide) (by decide)]
  decide +kernel

private def P : ShorLoweringPolicy := { bands := [], sorted := by simp }
private def r : Reg := ⟨[7,2,11], by decide⟩
private def e := ExtReg.withReserve r ⟨[13,17], by decide⟩ (by simp [Shor.Disjoint, r])
private theorem he : Policy.QFTReserveOK P e := ⟨by decide +kernel⟩
private def table (t : ℕ) := tableCT (PhaseProductLowerer.ofPolicy P) t e.active
  (qftXWorkOf (tableWorkspaceNeed (PhaseProductLowerer.ofPolicy P) t) e)
  (qftZWorkOf (tableWorkspaceNeed (PhaseProductLowerer.ofPolicy P) t) e)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

example : (policyQFTSummary P 3).resources = { h := 3, cnot := 20, rz := 30 } ∧
    LowGate.resources P.resourceModel (Policy.lowerQFT P e he) = { h := 3, cnot := 20, rz := 30 } ∧
    (policyQFTSummary P 3).frequency.multiplicity (1/8) = 2 ∧
    (phaseHistogram (Policy.lowerQFT P e he)).count (1/8) = 2 ∧
    (policyQFTSummary P 3).adjoint.frequency.multiplicity (1/8) = 1 ∧
    (phaseHistogram (Policy.lowerQFT P e he).adj).count (1/8) = 1 := by decide +kernel

example : (arithmeticCTSummary P 0 3).resources = { h := 3, cnot := 4, rz := 6 } ∧
    LowGate.resources P.resourceModel (table 0) = { h := 3, cnot := 4, rz := 6 } ∧
    (arithmeticCTSummary P 0 3).frequency.multiplicity 1 = 4 ∧
    (phaseHistogram (table 0)).count 1 = 4 ∧
    (arithmeticCTSummary P 0 3).adjoint.frequency.multiplicity 1 = 2 ∧
    (phaseHistogram (table 0).adj).count 1 = 2 := by decide +kernel

example : (arithmeticCTSummary P 1 3).resources = { h := 3, cnot := 16, rz := 24 } ∧
    LowGate.resources P.resourceModel (table 1) = { h := 3, cnot := 16, rz := 24 } ∧
    (arithmeticCTSummary P 1 3).frequency.multiplicity (1/4) = 4 ∧
    (phaseHistogram (table 1)).count (1/4) = 4 := by decide +kernel

/-- Width-only diagnostic with an equal split at every level. -/
example : (arithmeticCTSummary P 0 2048).resources = { h := 2048, cnot := 19454, rz := 6141 } ∧
    (arithmeticCTSummary P 0 2048).frequency.multiplicity 1 = 4094 := by decide +kernel

/-- Same width-only diagnostic at the retained-bit fixture t=17. -/
example : (arithmeticCTSummary P 17 2048).resources = { h := 2048, cnot := 144120, rz := 193140 } := by
  decide +kernel

example : (policyQFTSummary P 0).resources = {} ∧
    (arithmeticCTSummary P 0 1).resources = { h := 1 } ∧
    (arithmeticCTSummary P 1 1).frequency.occurrences = 0 := by decide +kernel

/-- Structural compiler test. Two zero Cramer coefficients survive as literal
zero-angle instructions. Width seven splits into different child sizes. -/
private def zeroTable : ToomCookTable :=
  ⟨2, by decide, [.int 0, .int 4, .frac 0], rfl,
    [.negate 0, .phaseProduct 0, .phaseProduct 0, .phaseProduct 1]⟩

private def recursiveP : ShorLoweringPolicy :=
  { bands := [⟨5, zeroTable⟩], sorted := by decide }

private def large : ExtReg :=
  ExtReg.withReserve ⟨[0,1,2,3,4,5,6], by decide⟩
    ⟨[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25], by decide⟩ (by simp [Shor.Disjoint])

private theorem hlarge : Policy.QFTReserveOK recursiveP large := ⟨by decide +kernel⟩

private def recTable := tableCT (PhaseProductLowerer.ofPolicy recursiveP) 4 large.active
  (qftXWorkOf (tableWorkspaceNeed (PhaseProductLowerer.ofPolicy recursiveP) 4) large)
  (qftZWorkOf (tableWorkspaceNeed (PhaseProductLowerer.ofPolicy recursiveP) 4) large)

private def recPrice : GateResources :=
  { h := 7, x := 34, cnot := 254, toffoli := 40, rz := 225, cleanAnc := 1 }

example : (policyQFTSummary recursiveP 7).resources = recPrice ∧
    LowGate.resources recursiveP.resourceModel (Policy.lowerQFT recursiveP large hlarge) = recPrice ∧
    (arithmeticCTSummary recursiveP 4 7).resources = recPrice ∧
    LowGate.resources recursiveP.resourceModel recTable = recPrice := by decide +kernel

example : (policyQFTSummary recursiveP 7).frequency.multiplicity 0 = 96 ∧
    (phaseHistogram (Policy.lowerQFT recursiveP large hlarge)).count 0 = 96 ∧
    (arithmeticCTSummary recursiveP 4 7).adjoint.frequency.multiplicity 0 = 96 ∧
    (phaseHistogram recTable.adj).count 0 = 96 := by decide +kernel

end ArithmeticAQFT.FourierSummaryChecks

#assert_axioms _root_.ArithmeticAQFT.step5Residue_eq
#assert_axioms _root_.ArithmeticAQFT.unsignedProductSummary_models
#assert_axioms _root_.ArithmeticAQFT.policyQFTPlan_models
#assert_axioms _root_.ArithmeticAQFT.arithmeticCTSummary_full
#assert_axioms _root_.ArithmeticAQFT.policyQFT_models
#assert_axioms _root_.ArithmeticAQFT.arithmeticCT_models
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.Models.adjoint
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.Models.multiplicity
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.Models.occurrences
