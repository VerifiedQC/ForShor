import ForShor.Extensions.VE2.D4Selected

/- Integration check for VE-frame; not needed as a build target. -/
namespace Shor.VE2.Native.RunLayout
open D4

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  [GateSemanticsFacts qs] [MeasureClass qs]

theorem Linked.selectedReferenceInputs (h : R.Linked S) (hi : i < R.sched.length) :
    let p := (h.selectedArithmetic hi qs).plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    (S i).site1 = circuit p.u1.cells → (S i).site2 = circuit p.u2.cells →
    (S i).site5 = circuit p.u5.cells → R.PhaseInputs S qs i :=
  h.referenceInputs hi (h.selectedArithmetic hi qs)

#print axioms ledger1
#print axioms ledger2
#print axioms ledger5
#print axioms Linked.selectedReferenceInputs
end Shor.VE2.Native.RunLayout
