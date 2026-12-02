import ApproxQFT.Proofs.CanonicalPhase
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.Decide

namespace ArithmeticAQFT.CanonicalPhaseChecks

open Shor Operations

/-- Selecting the interpolation radix itself as a point gives two zero
coefficients. This structural compiler fixture deliberately exercises literal
phase counting independently of the table's arithmetic semantics. -/
private def table : ToomCookTable :=
  ⟨2, by decide, [.int 0, .int 4, .frac 0], rfl,
    [.negate 0, .phaseProduct 0, .phaseProduct 0, .phaseProduct 1]⟩

private def policy (m : NegationMethod) : ShorLoweringPolicy :=
  { bands := [⟨5, table⟩], sorted := by decide, negation := m }

private def x := ExtReg.withReserve ⟨[0,1,2,3,4], by decide⟩ ⟨[10,11,12], by decide⟩ (by simp [Shor.Disjoint])
private def z := ExtReg.withReserve ⟨[20,21,22,23], by decide⟩ ⟨[30,31,32,33], by decide⟩ (by simp [Shor.Disjoint])

private def v : GateResources := { x := 34, cnot := 194, toffoli := 40, rz := 144, cleanAnc := 1 }
private def cv : GateResources := { x := 16, cnot := 128, toffoli := 106, rz := 240, cleanAnc := 5 }

example : RecursivePhaseWorkspace.nextWidthBy .scan table.ops 5 4 = 4 ∧
    SignedPhaseSummary.growth 2 2 4 5 4 = 3 := by decide +kernel

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem ready (m : NegationMethod) : Policy.CWorkspaceOK (policy m) 7 x z := by
  have apart : x.OwnedDisjoint z := by
    simp [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, x, z, ExtReg.withReserve]
  cases m <;> exact ⟨⟨apart, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

example : (canonicalPhaseSummary (policy .oneQubit) false 5 4).resources = v ∧
    (canonicalPhaseSummary (policy .scratch) true 5 4).resources = cv := by decide +kernel

example : LowGate.resources (policy .oneQubit).resourceModel (Policy.lowerSignedPhaseProd (policy .oneQubit) 1 x z) = v ∧
    LowGate.resources (policy .scratch).resourceModel (Policy.lowerCSignedPhaseProd (policy .scratch) 7 1 x z) = cv := by
  decide +kernel

example : (canonicalPhaseSummary (policy .oneQubit) false 5 4).frequency.multiplicity 0 = 96 ∧
    (canonicalPhaseSummary (policy .scratch) true 5 4).frequency.multiplicity 0 = 160 := by decide +kernel

example : (phaseHistogram (Policy.lowerSignedPhaseProd (policy .oneQubit) 1 x z)).count 0 = 96 ∧
    (phaseHistogram (Policy.lowerCSignedPhaseProd (policy .scratch) 7 1 x z).adj).count 0 = 160 ∧
    (phaseHistogram (Policy.lowerCSignedPhaseProd (policy .scratch) 7 1 x z).adj).count (1/4) = 1 ∧
    (CanonicalPhase.frequency (canonicalPhaseSummary (policy .scratch) true 5 4) 1 false).multiplicity (1/4) = 2 ∧
    (CanonicalPhase.frequency (canonicalPhaseSummary (policy .scratch) true 5 4) 1 true).multiplicity (1/4) = 1 := by
  decide +kernel

/-- Five shrinking levels reuse the equal child. The 243 controlled 4×4
leaves contribute 19,440 phase occurrences. No large explicit IR is built. -/
example : (canonicalPhaseSummary (policy .scratch) true 32 32).resources =
    { x := 2470, cnot := 12312, toffoli := 9342, rz := 19440, cleanAnc := 19 } := by
  decide +kernel

/-- Chosen-table nonshrinking fallback despite a positive-width pair. -/
example : RecursivePhaseWorkspace.nextWidthBy .scan table.ops 5 1 = 6 ∧
    (canonicalPhaseSummary (policy .scratch) true 5 1).resources = signedLeafResources true 5 1 := by
  decide +kernel

example (φ θ : Angle) :
    (CanonicalPhase.frequency (canonicalPhaseSummary (policy .scratch) true 5 4) φ true).multiplicity θ =
      (phaseHistogram (Policy.lowerCSignedPhaseProd (policy .scratch) 7 φ x z).adj).count θ :=
  CanonicalPhase.multiplicity_eq _ (some 7) φ x z (ready .scratch) true θ

/-- An admitted Karatsuba program exercises the paired addition macro under the
exact width rule separately from the structural zero-coefficient fixture. -/
private def karatsuba : ToomCookTable :=
  ⟨2, by decide, [.int 0, .int 1, .frac 0], rfl,
    [.phaseProduct 0, .addScaled 0 1 false 0, .phaseProduct 0,
     .addScaled 0 1 true 0, .phaseProduct 1]⟩

private def exactPolicy : ShorLoweringPolicy :=
  { bands := [⟨8, karatsuba⟩], sorted := by decide, widthRule := .exact }

example : karatsuba.Admissible := by
  refine ⟨goodToomCookPoints_of_distinct _ (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

example : RecursivePhaseWorkspace.nextWidthBy .exact karatsuba.ops 8 8 < 8 ∧
    (canonicalPhaseSummary exactPolicy false 8 8).resources.cleanAnc = 1 := by decide +kernel

example : let a : AnnotatedOp 2 := ⟨.phaseProduct 0, none⟩
  let s := SignedPhaseSummary.body .scratch 4 (fun _ => 1)
    (SignedPhaseSummary.leaf true 4 4) [a]
  s.resources = {} ∧ s.frequency.occurrences = 0 := by decide +kernel

end ArithmeticAQFT.CanonicalPhaseChecks

#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.agrees_bookkeeping
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.bookkeepingPasses
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.agreesBody
#assert_axioms _root_.ArithmeticAQFT.SignedPhaseSummary.agreesCBody
#assert_axioms _root_.ArithmeticAQFT.CanonicalPhase.agrees
#assert_axioms _root_.ArithmeticAQFT.CanonicalPhase.resources_eq
#assert_axioms _root_.ArithmeticAQFT.CanonicalPhase.resources_adj_eq
#assert_axioms _root_.ArithmeticAQFT.CanonicalPhase.histogram_eq
#assert_axioms _root_.ArithmeticAQFT.CanonicalPhase.multiplicity_eq
