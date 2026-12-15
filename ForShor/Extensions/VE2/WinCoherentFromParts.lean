/-
Handoff (lane ve, uncommitted): **VE-P25 proved**, `Setup.WinCoherentFromPartsClaim`. Intended path:
ForShor/Extensions/VE2/WinCoherentFromParts.lean. Inputs: `coherentToChainG` and `winCoherent_of` (ve), and
`signed_swap_uniform` (VE-witness `EpsilonBridge`, from VE-P21 and VE-P13).
-/
import ForShor.Extensions.VE2.CoherentToChainG
import ForShor.Extensions.VE2.EpsilonBridge

open Shor Shor.W1

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **VE-P25.** The parts imply the coherent-window bound. -/
theorem winCoherentFromParts : s.WinCoherentFromPartsClaim qs := by
  intro u h21 h22 h23 h24 _h13
  exact s.winCoherent_of qs u (s.coherentToChainG qs h22 h24) h23
    (fun hN hg => s.signed_swap_uniform qs u h21 hN hg)

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.winCoherentFromParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.winCoherentFromParts
