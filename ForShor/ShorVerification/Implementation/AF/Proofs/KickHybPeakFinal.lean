import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybCoreM
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybCoreC
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Hyb

/-!
# The two hybrid kick board peaks at 2048, closed (lane K)

* `SF17p.hybCoreM_closed : hybCoreM_Stmt`, `SF17p.hybCoreC_closed : hybCoreC_Stmt`: P-AF17pHM's `PHM.hybCoreM_proof`
  and P-AF17pHC's `PHC.hybCoreC_proof`, their three hypotheses discharged by lane K's `mid_proof`, `root_proof`,
  `ct_proof` (`KickHybPeakHand`).
* `AF.hybrid_measured_kick_peak P : KickCert.HybridMeasuredKickPeak2048Stmt P` and
  `AF.hybrid_coherent_kick_peak P : KickCert.HybridCoherentKickPeak2048Stmt P`, the workbench statements with no
  hypotheses: lane K2's assemblies `LaneK.hybrid_measured_peak` / `hybrid_coherent_peak` (`KickBoardK2Hyb`, K2_20) with
  the closed cores and `qft_proof` (`KickBoardQFT`).
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

/-- **hybCoreM**, closed. -/
theorem hybCoreM_closed : hybCoreM_Stmt := PHM.hybCoreM_proof mid_proof root_proof ct_proof

/-- **hybCoreC**, closed. -/
theorem hybCoreC_closed : hybCoreC_Stmt := PHC.hybCoreC_proof mid_proof root_proof ct_proof

end Shor.AF.SF17p

namespace Shor.AF

/-- **The measured hybrid kick board peak at 2048**: the workbench statement, no hypotheses. -/
theorem hybrid_measured_kick_peak (P : ShorLoweringPolicy) : KickCert.HybridMeasuredKickPeak2048Stmt P :=
  LaneK.hybrid_measured_peak SF17p.hybCoreM_closed P

/-- **The coherent hybrid kick board peak at 2048**: the workbench statement, no hypotheses. -/
theorem hybrid_coherent_kick_peak (P : ShorLoweringPolicy) : KickCert.HybridCoherentKickPeak2048Stmt P :=
  LaneK.hybrid_coherent_peak SF17p.hybCoreC_closed SF17p.qft_proof P

end Shor.AF
