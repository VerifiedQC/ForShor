import ApproxQFT.Proofs.SignedLeaf
import ForShor.ShorVerification.Submission.Audit

namespace ArithmeticAQFT.SignedLeafChecks

open Shor PhaseFrequency

private def x : ExtReg := .ofReg ⟨[7,2], by decide⟩
private def z : ExtReg := .ofReg ⟨[9,1,8], by decide⟩
private def other : ExtReg := .ofReg (.singleton 3)
private def model := upstreamAbstractModel { bands := [], sorted := by simp }

/-- The expected counts come from six signed products 1, 2, -4, -2, -4, 8.
Both explicit upstream IR and compact width calculations are checked by reduction. -/
private def ordinary : List (Angle × ℕ) :=
  [(-4,1),(-2,4),(-1,3),(-1/2,1),(1/2,2),(1,3),(2,2),(4,2)]
private def controlled : List (Angle × ℕ) :=
  [(-4,1),(-2,3),(-1,6),(-1/2,4),(-1/4,1),(1/4,2),(1/2,4),(1,4),(2,4),(4,1)]

set_option maxRecDepth 4000 in
example : (signedLeafFrequency false 1 2 3).toList = ordinary ∧
    phaseHistogram (LowGate.Naive_SignedPhaseProd 1 x z) = binHistogram ordinary := by decide +kernel

set_option maxRecDepth 4000 in
example : (signedLeafFrequency true 1 2 3).toList = controlled ∧
    phaseHistogram (LowGate.Naive_CSignedPhaseProd 4 1 x z) = binHistogram controlled := by decide +kernel

set_option maxRecDepth 4000 in
example : (signedLeafFrequency true 1 2 3 true).multiplicity (-1) = 4 ∧
    (phaseHistogram (LowGate.Naive_CSignedPhaseProd 4 1 x z).adj).count (-1) = 4 ∧
    (phaseHistogram (LowGate.Naive_SignedPhaseProd 1 x z).adj).count 4 = 1 ∧
    (signedLeafFrequency false 1 2 3 true).multiplicity 4 = 1 := by decide +kernel

example : (signedLeafFrequency false 0 2 3).toList = [(0,18)] ∧
    (signedLeafFrequency true 0 2 3 true).toList = [(0,30)] ∧
    (push 0 (collect ordinary)).toList = [(0,18)] := by decide +kernel

example : (signedLeafFrequency true (-3/7) 0 4).toList = [] ∧
    (signedLeafFrequency false 3 1 0 true).toList = [] ∧
    (signedLeafFrequency false 0 0 0).occurrences = 0 ∧
    (signedLeafFrequency true (-3/7) 1 1).occurrences = 5 := by decide +kernel

example : signedLeafResources false 2 3 = { cnot := 12, rz := 18 } ∧
    LowGate.resources model (LowGate.Naive_SignedPhaseProd 0 x z) = { cnot := 12, rz := 18 } ∧
    signedLeafResources true 2 3 = { cnot := 12, toffoli := 12, rz := 30 } ∧
    LowGate.resources model (LowGate.Naive_CSignedPhaseProd 4 0 x z) =
      { cnot := 12, toffoli := 12, rz := 30 } := by decide +kernel

/-- Aliased operands and aliased controls each trigger upstream shortcuts. -/
example : (phaseHistogram (LowGate.Naive_SignedPhaseProd 1 other other)).card = 1 ∧
    (signedLeafResources false 1 1).rz = 3 ∧
    (phaseHistogram (LowGate.Naive_CSignedPhaseProd 3 1 other x)).card = 6 ∧
    (signedLeafResources true 1 2).rz = 10 := by decide +kernel

example : (union (collect [(1/3,2),(0,0)]) (collect [(1/3,3),(-1/3,1)])).toList =
    [(-1/3,1),(1/3,5)] ∧ (collect [(0,1),(0,0)]).support = [0] := by decide +kernel

end ArithmeticAQFT.SignedLeafChecks

#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.count_histogram
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.count_collect
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.histogram_union
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.histogram_push
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.histogram_push_push
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.histogram_inverse
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.occurrences_eq
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.mem_support
#assert_axioms _root_.ArithmeticAQFT.PhaseFrequency.multiplicity_ofGate
#assert_axioms _root_.ArithmeticAQFT.sum_rectangle_diagonals
#assert_axioms _root_.ArithmeticAQFT.signedLeafFrequency_push
#assert_axioms _root_.ArithmeticAQFT.signedLeafBins_histogram
#assert_axioms _root_.ArithmeticAQFT.signedLeafResources_eq
#assert_axioms _root_.ArithmeticAQFT.signedLeafFrequency_eq
#assert_axioms _root_.ArithmeticAQFT.signedLeafMultiplicity_eq
