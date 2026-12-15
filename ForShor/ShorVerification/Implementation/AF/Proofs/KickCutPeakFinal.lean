import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCoreW
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT

/-!
# #17h: the cut and flag kick board peaks at 2048 (policy board), closed (lane K)

The four core-walk nodes with their hypotheses discharged by lane K's `mid_proof`, `root_proof`, `ct_proof`
(`SF17h.cut/flagCoreM/C_closed`), and the four workbench peak statements with no hypotheses
(`AF.cut_measured_kick_peak` …): the assemblies `SF17h.cut/flag_{measured,coherent}_peak` (`KickCutPeakA.lean`) with
the closed cores and `SF17p.qft_proof`. The tree board's twins are D1tree's `AF.tree_cut_{measured,coherent}_kick_peak`
(`Tree17hPeak.md`).
-/

set_option autoImplicit false

namespace Shor.AF.SF17h

open SF17p

theorem cutCoreM_closed : cutCoreM_Stmt := cutCoreM_proof mid_proof root_proof ct_proof
theorem cutCoreC_closed : cutCoreC_Stmt := cutCoreC_proof mid_proof root_proof ct_proof
theorem flagCoreM_closed : flagCoreM_Stmt := flagCoreM_proof mid_proof root_proof ct_proof
theorem flagCoreC_closed : flagCoreC_Stmt := flagCoreC_proof mid_proof root_proof ct_proof

end Shor.AF.SF17h

namespace Shor.AF

open PhaseProductLowerer

/-- **The measured cut hybrid's kick peak at 2048** (policy board), no hypotheses. -/
theorem cut_measured_kick_peak (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag :=
  SF17h.cut_measured_peak SF17h.cutCoreM_closed P a flag

/-- **The coherent cut hybrid's kick peak at 2048** (policy board), no hypotheses. -/
theorem cut_coherent_kick_peak (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    KickCert.CutHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag :=
  SF17h.cut_coherent_peak SF17h.cutCoreC_closed SF17p.qft_proof P a flag

/-- **The measured flag hybrid's kick peak at 2048** (policy board), no hypotheses. -/
theorem flag_measured_kick_peak (P : ShorLoweringPolicy) :
    KickCert.FlagHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) :=
  SF17h.flag_measured_peak SF17h.flagCoreM_closed P

/-- **The coherent flag hybrid's kick peak at 2048** (policy board), no hypotheses. -/
theorem flag_coherent_kick_peak (P : ShorLoweringPolicy) :
    KickCert.FlagHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P) :=
  SF17h.flag_coherent_peak SF17h.flagCoreC_closed SF17p.qft_proof P

end Shor.AF
