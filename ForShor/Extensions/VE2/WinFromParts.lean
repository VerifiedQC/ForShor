/-
Provenance (VE-2, V0 window assembly: statement layer; by hand). The two window theorems as implications from
their parts, so that the assembly can run as packages in parallel with the parts:
`WinCoherentClaim` from VE-P21 (Step4Swap), VE-P22 (QroamConj), VE-P23 (Relabel C3), VE-P24 (MiddleActsOff), the
U4 circuit (VE-P13) and the proved facts (VE-P9 phase sites via `diagOnSpan`, VE-P18 pgQFT bounds, `revGate_ket`,
`qftRevBuild`); `WinStepClaim` from `WinCoherentClaim`, VE-P19 (EraseStep), VE-P20 (U4Step).
-/
import ForShor.Extensions.VE2.WinAssembly
import ForShor.Extensions.VE2.RevGate
import ForShor.Extensions.VE2.DiagOnSpan
import ForShor.Extensions.VE2.U4StepAll

/-!
# Window assembly as implications (VE-P25, VE-P26 targets)

* `WinCoherentFromPartsClaim` (VE-P25): for a setup with a signed-U4 instance (`U4Inst`), the parts imply
  `WinCoherentClaim`. The route: telescope the approximations (sites by `diagOnSpan`, pgQFTs by VE-P18 C2/C3 with
  `qftRevBuild`, the four centring phases cancelling in pairs); QROAM to `LKJ` (VE-P22, with VE-P24 for the middle);
  the relabelling (VE-P23); W1's sharp bound with the swapped step 4 (VE-P21, the agreement on `GoodK` from
  `U4Glue.signedU4_eq_cmpLtNW` and `U4.u4Pred_zero`); the final work reversal fixes the ideal output (work 0).
* `WinStepFromPartsClaim` (VE-P26): `WinCoherentClaim`, `EraseStepClaim` and `U4StepAllClaim` (the measured U4
  equals `sU4 ;; auxFlag` on every clean state, proved in `VE2/U4StepAll`) imply `WinStepClaim`. VE-P20's weaker
  `U4StepClaim` (flag = predicate) does not suffice: on bad t the flag is not the predicate.
-/

open Shor Shor.W1

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **VE-P25.** -/
def WinCoherentFromPartsClaim : Prop :=
  U4Inst s → s.w.Step4SwapClaim qs → s.QroamConjClaim qs → s.WinRelabelClaim qs → s.MiddleActsOffClaim qs →
    U4C.U4CircuitClaim qs → s.WinCoherentClaim qs

/-- **VE-P26.** -/
def WinStepFromPartsClaim : Prop :=
  U4Inst s → s.WinCoherentClaim qs → s.EraseStepClaim qs → s.U4StepAllClaim qs → s.WinStepClaim qs

end Shor.VE2.Setup
