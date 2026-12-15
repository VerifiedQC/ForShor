import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickPieces
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickSites
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickRun

/-!
# J5 + driver + kick forms (policy board): the certificates (lane B, build 20)

The construction is `j5AqftCoreRK` (B17a). Its statements are in `Submission/ShaveJ5AqftKickCert.lean` (B19c). Every
node is a theorem:
* D0 and D3 `planAll_attPiece`, `j5AqftK_core_error_of`: by hand (B19c, `Proofs/ShaveJ5AqftKick.lean`);
* D1 `j5AqftKickPieces`: P-AF22d1 run 1, promoted (`Proofs/ShaveJ5AqftKickPieces.lean`);
* D2 and Dc `j5AqftKickDriverSites`, `j5AqftKickSpectator`: by hand (lanes D2clean / D2tree,
  `Proofs/ShaveJ5AqftKickSites.lean`);
* D4 `j5AqftK_run`: by hand (lane D4, `Proofs/ShaveJ5AqftKickRun.lean`).

So the three claims hold with no hypothesis beyond their statements:
* `j5AqftK_core_error P : J5AqftKickCoreErrorStmt P`: one core, within `kickEps + coreQFTBudget + stepErr 1600 η`
  on the catalyst-attached state;
* `j5AqftK_measured P : J5AqftKickMeasuredStmt P`: P-AF21's measured loop of kicked driver cores, from the attached
  input, `≤ 2 Σ_j (kickEps_j + coreQFTBudget_j + stepErr 1600 η)` (record distribution);
* `j5AqftK_coherent P : J5AqftKickCoherentStmt P`: the coherent **multiplier chain** (`lowSteps`), `≤ (Σ_i …) ‖ψ‖`.
  It excludes the Hadamards, the data preparation and the exponent IQFT (kicked under the `qftExponent` scope).

These are error estimates of the kicked driver circuit. They say nothing about its qubit count, and the coherent one
is not a whole-circuit success bound. The `_of_pieces` forms remain for callers that pass D1 explicitly.
-/

namespace Hybrid.J5Aqft.KickCert

/-- The core claim from D1. -/
theorem j5AqftK_core_error_of_pieces (h1 : J5AqftKickPiecesStmt) (P : Shor.ShorLoweringPolicy) :
    J5AqftKickCoreErrorStmt P :=
  j5AqftK_core_error_of h1 j5AqftKickDriverSites j5AqftKickSpectator P

/-- The measured claim from D1. -/
theorem j5AqftK_measured_of_pieces (h1 : J5AqftKickPiecesStmt) (P : Shor.ShorLoweringPolicy) :
    J5AqftKickMeasuredStmt P :=
  (j5AqftK_run P (j5AqftK_core_error_of_pieces h1 P)).1

/-- The coherent claim from D1. -/
theorem j5AqftK_coherent_of_pieces (h1 : J5AqftKickPiecesStmt) (P : Shor.ShorLoweringPolicy) :
    J5AqftKickCoherentStmt P :=
  (j5AqftK_run P (j5AqftK_core_error_of_pieces h1 P)).2

/-- **The kicked driver core's error.** -/
theorem j5AqftK_core_error (P : Shor.ShorLoweringPolicy) : J5AqftKickCoreErrorStmt P :=
  j5AqftK_core_error_of_pieces j5AqftKickPieces P

/-- **The measured loop of kicked driver cores.** -/
theorem j5AqftK_measured (P : Shor.ShorLoweringPolicy) : J5AqftKickMeasuredStmt P :=
  j5AqftK_measured_of_pieces j5AqftKickPieces P

/-- **The coherent chain of kicked driver cores** (the multiplier chain only). -/
theorem j5AqftK_coherent (P : Shor.ShorLoweringPolicy) : J5AqftKickCoherentStmt P :=
  j5AqftK_coherent_of_pieces j5AqftKickPieces P

end Hybrid.J5Aqft.KickCert
