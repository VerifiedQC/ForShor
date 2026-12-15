import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardRound
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2S
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2J5

/-!
# The J5 kick board peaks at 2048, closed (policy board; lane K2)

* `AF.j5_semiclassical_kick_peak P : KickCert.J5SemiclassicalKickPeak2048Stmt P`;
* `AF.j5_coherent_kick_peak P : KickCert.J5CoherentKickPeak2048Stmt P`.

The workbench statements verbatim, every policy, no hypotheses. Assembled from the proved nodes: lane K's
`site_proof`, `qft_proof`, `qftPre_proof` (`KickBoardHand`, `KickBoardQFT`), `round_of` (`KickBoardRound`),
`setupSC_proof` / `setupCoh_proof` (`KickBoardSetup`), `j5_semiclassical_peak_of` (`KickBoardSkel`); K2's
`LaneK.step3_proof`, `LaneK.diff_proof` (`KickBoardK2S`) and `LaneK.j5_coherent_peak` (`KickBoardK2J5`).
-/

set_option autoImplicit false

namespace Shor
namespace AF

/-- The J5 multiplication node, closed. -/
theorem j5_kick_round : SF17p.round_Stmt :=
  SF17p.round_of SF17p.site_proof SF17p.qft_proof SF17p.qftPre_proof LaneK.step3_proof LaneK.diff_proof

/-- **The semiclassical J5 kick board peak at 2048.** -/
theorem j5_semiclassical_kick_peak (P : ShorLoweringPolicy) : KickCert.J5SemiclassicalKickPeak2048Stmt P :=
  SF17p.j5_semiclassical_peak_of j5_kick_round SF17p.setupSC_proof P

/-- **The coherent J5 kick board peak at 2048.** -/
theorem j5_coherent_kick_peak (P : ShorLoweringPolicy) : KickCert.J5CoherentKickPeak2048Stmt P :=
  LaneK.j5_coherent_peak j5_kick_round SF17p.qft_proof SF17p.setupCoh_proof P

end AF
end Shor
