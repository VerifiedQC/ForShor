import ForShor.Extensions.VE2.WindowStep
import ForShor.Extensions.VE2.Proofs.Step4Swap
import ForShor.Extensions.VE2.Proofs.QroamConj
import ForShor.Extensions.VE2.WinRelabel
import ForShor.Extensions.VE2.Proofs.MiddleActsOff

/-! Discharge the four window component claims using the checked VE-P21–P24 proofs. -/

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
  [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The window estimate for the actual signed U4 workspace. The phase-site
and input-state conditions remain exactly those of `WinStepClaim`. -/
theorem winStepCertified (u : U4Inst s) : s.WinStepClaim qs :=
  s.winStep qs u (s.w.sf_step4_swap qs) (sf_qroamConj_holds η s qs)
    (s.winRelabel qs) (s.sf_C2 qs)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.winStepCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.winStepCertified
