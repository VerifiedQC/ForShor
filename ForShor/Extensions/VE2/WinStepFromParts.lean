import ForShor.Extensions.VE2.MeasuredToCoherent

namespace Shor.VE2.Setup

/-- VE-P26: assemble the measured window bound from the coherent bound and
the two measured-step laws, with the signed-U4 instance required by the claim. -/
theorem winStepFromParts {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] : s.WinStepFromPartsClaim qs :=
  fun u hC he hall => s.winStep_of qs u hC (s.measuredToCoherent qs he hall)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.winStepFromParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.winStepFromParts
