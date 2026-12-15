import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCertD
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCore2

/-!
# #17h: the cut and flag kick certificates on the policy board, closed (lane K)

The four workbench statements with no hypotheses: P-AF17hD's run-level theorems (`KickCutCertD.lean`, `…_of_core`)
with the core transports `SF17h.cutCore2_proof` / `flagCore2_proof` of the clean-room hand proof
(`KickCutCore2.lean` = `build_scope/lanes/HKclean/HKclean.lean`, SHA-256 `c37ba5db…7b75e2a`). The tree board's twins
are D1tree's `AF.tree_cut_measured_kick` … (`KickTreeCutFinal.lean`).
-/

set_option autoImplicit false

namespace Shor.AF

open PhaseProductLowerer

/-- **The measured cut hybrid in kick form** (policy board): `KickCert.CutHybridMeasuredKickCorrectStmtL`. -/
theorem cut_measured_kick (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) a flag :=
  cut_measured_kick_of_core SF17h.cutCore2_proof P a flag

/-- **The coherent cut hybrid in kick form** (policy board). -/
theorem cut_coherent_kick (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) a flag :=
  cut_coherent_kick_of_core SF17h.cutCore2_proof P a flag

/-- **The measured flag hybrid in kick form** (policy board). -/
theorem flag_measured_kick (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) :=
  flag_measured_kick_of_core SF17h.flagCore2_proof P

/-- **The coherent flag hybrid in kick form** (policy board). -/
theorem flag_coherent_kick (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) :=
  flag_coherent_kick_of_core SF17h.flagCore2_proof P

end Shor.AF
