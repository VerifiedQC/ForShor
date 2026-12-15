import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickPieces
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRun

namespace Hybrid.J5Aqft.KickCert

open Shor

/-- Record-probability bound for the measured tree driver with kick forms. -/
theorem j5AqftTreeK_measured (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5AqftTreeKickMeasuredStmt P t :=
  (j5AqftTreeK_run_of_pieces j5AqftTreeKickPieces P t).1

/-- State-norm bound for the coherent tree driver with kick forms. -/
theorem j5AqftTreeK_coherent (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5AqftTreeKickCoherentStmt P t :=
  (j5AqftTreeK_run_of_pieces j5AqftTreeKickPieces P t).2

end Hybrid.J5Aqft.KickCert
