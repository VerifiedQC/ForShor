import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCovered
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree

/-!
# The tree driver label's theorem name (lane B, build 20)

On T-20jk's configuration `treeShaveDriverDoc` prints `AFSym.Driver.t20jkPeakTheorem` as the label's `theorem`. The
`#guard` below resolves that name against the environment: it is D4tree's `TreeMenu.t20jk_covered_peak`, whose peak is
`8792 + 2 p.W` (the printer checks the printed figure against that expression at the printed W).
-/

#guard Shor.AFSym.Driver.t20jkPeakTheorem == toString ``Hybrid.J5Aqft.KickCert.TreeMenu.t20jk_covered_peak
