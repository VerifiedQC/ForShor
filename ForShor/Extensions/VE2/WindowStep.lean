/-
Handoff (lane ve, uncommitted): **the VE-2 window step**, `WinStepClaim` for every setup with a signed-U4
instance. It follows from VE-P25 (`winCoherentFromParts`, ve) and VE-P26 (`winStepFromParts`, VE-P26 helper).
The package results enter as hypotheses here; the integrator plugs in the promoted names:
- `h21 := Shor.W1.Setup.sf_step4_swap s.w qs` (VE-P21);
- `h22 := sf_qroamConj_holds η s qs` (VE-P22);
- `h23 := Shor.VE2.Setup.winRelabel s qs` (VE-P23 C3);
- `h24 := Shor.VE2.Setup.sf_C2 …` (VE-P24 C2).

VE-P13 (`ve_p13_main`), VE-P19 (`ve_p19_main`) and `u4StepAll` are promoted and used directly.
Intended path: ForShor/Extensions/VE2/WindowStep.lean.
-/
import ForShor.Extensions.VE2.WinCoherentFromParts
import ForShor.Extensions.VE2.WinStepFromParts

open Shor Shor.W1

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **The VE-2 measured window is within `winBudget` of the ideal window with auxiliary slots** (`WinStepClaim`),
for every setup with a signed-U4 instance. -/
theorem winStep (u : U4Inst s) (h21 : s.w.Step4SwapClaim qs) (h22 : s.QroamConjClaim qs)
    (h23 : s.WinRelabelClaim qs) (h24 : s.MiddleActsOffClaim qs) : s.WinStepClaim qs :=
  s.winStepFromParts qs u
    (s.winCoherentFromParts qs u h21 h22 h23 h24 (Shor.VE2.Reference.ve_p13_main qs))
    (Shor.VE2.Reference.ve_p19_main s qs) (s.u4StepAll qs)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.winStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.winStep
