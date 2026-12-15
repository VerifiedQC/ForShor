import ForShor.Extensions.HRSHybrid.ShavePrinted
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCertificate
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCertificate
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCoherentPeak

/-!
# The coherent AF hybrid at the printed circuit: the `Printed` statements (corollaries)

Each is the `∀ hq` theorem at `afHybrid_hq` / `afTreeHybrid_hq`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

theorem afHybrid_coherent_correct_printed (P : ShorLoweringPolicy) : AFHybridCoherentCorrectPrintedStmt P :=
  fun hP m T hT inst hodd => afHybrid_coherent_correct P hP m T hT inst hodd _

theorem afHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) : AFHybridCoherentPeak2048PrintedStmt P :=
  fun hP inst hN hodd => afHybrid_coherent_peak2048 P hP inst hN hodd _

theorem afTreeHybrid_coherent_correct_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeHybridCoherentCorrectPrintedStmt P t :=
  fun hP m T hT inst hodd => afTreeHybrid_coherent_correct P t hP m T hT inst hodd _

theorem afTreeHybrid_coherent_peak2048_printed (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeHybridCoherentPeak2048PrintedStmt P t :=
  fun hP inst hN hodd => afTreeHybrid_coherent_peak2048 P t hP inst hN hodd _

end ShaveCert
end HRSHybrid
end IR
end Shor
