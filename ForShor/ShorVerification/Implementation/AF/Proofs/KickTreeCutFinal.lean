import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutCore
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutRun

namespace Shor.AF

open PhaseProductLowerer KickCert SF17h

/-- Measured tree hybrid with the declared cuts and either Step 3. -/
theorem tree_cut_measured_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    CutHybridMeasuredKickCorrectStmtL P t (ofTreeShaved P t) a flag :=
  tree_cut_measured_kick_of_core t (cutCore2_proofTq t) P a flag

/-- Coherent tree hybrid with the declared cuts and either Step 3. -/
theorem tree_cut_coherent_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    CutHybridCoherentKickCorrectStmtL P t (ofTreeShaved P t) a flag :=
  tree_cut_coherent_kick_of_core t (cutCore2_proofTq t) P a flag

/-- Measured tree flag hybrid, with the reference success bound less the kick error. -/
theorem tree_flag_measured_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    FlagHybridMeasuredKickCorrectStmtL P t (ofTreeShaved P t) :=
  tree_flag_measured_kick_of_core t (flagCore2_proofTq t) P

/-- Coherent tree flag hybrid, with the reference success bound less the kick error. -/
theorem tree_flag_coherent_kick (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    FlagHybridCoherentKickCorrectStmtL P t (ofTreeShaved P t) :=
  tree_flag_coherent_kick_of_core t (flagCore2_proofTq t) P

end Shor.AF
