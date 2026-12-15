import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutWalk

namespace Shor.AF

open PhaseProductLowerer KickCert SF17h

/-- Measured cut hybrid: the controlled load attains the peak. -/
theorem tree_cut_measured_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    CutHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) a flag :=
  cut_measured_peakTq t (cutCoreM_proofTq t) P a flag

/-- Coherent cut hybrid: the tree exponent IQFT attains the peak. -/
theorem tree_cut_coherent_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    CutHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t) a flag :=
  cut_coherent_peakTq t (cutCoreC_proofTq t) P a flag

theorem tree_flag_measured_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    FlagHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) :=
  flag_measured_peakTq t (flagCoreM_proofTq t) P

theorem tree_flag_coherent_kick_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    FlagHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t) :=
  flag_coherent_peakTq t (flagCoreC_proofTq t) P

end Shor.AF
