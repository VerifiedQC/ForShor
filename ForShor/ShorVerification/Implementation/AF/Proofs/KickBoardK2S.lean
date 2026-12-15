import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSetup

/-!
# The J5 kick board peaks: the printed Step 3 and difference block (P-AF17pS, by hand; lane K2)

* `LaneK.step3_proof : SF17p.step3_Stmt`;
* `LaneK.diff_proof : SF17p.diff_Stmt`.

The package's claims, verbatim. Neither gate has a macro site, a QFT or a bare product, so `lowerGateK` is the
printed `lowerGate` (`k2_step3_K`, `k2_diff_K`, by computation). The printed walks are upstream's: `step3_factL` and
`diff_factsL` (`QubitCount/Proofs/ModMulL`) through `lower_walkL` with the policy lowerer's walk facts.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

theorem k2_step3_K (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (N : ℕ) (D S : ExtReg) (flag : ℕ)
    (h : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step3 N (D.grow 1) S flag)) :
    lowerGateK P t (ofPolicyShaved P) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h =
      (ofPolicyShaved P).lowerGate (_root_.Shor.step3 N (D.grow 1) S flag) h := rfl

theorem k2_diff_K (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (D W S : ExtReg) (hcap : D.CanGrow 1)
    (h : (ofPolicyShaved P).GateWorkspaceOK (cmpLtNWDifference D W S hcap)) :
    lowerGateK P t (ofPolicyShaved P) k rho cls (cmpLtNWDifference D W S hcap) h =
      (ofPolicyShaved P).lowerGate (cmpLtNWDifference D W S hcap) h := rfl

end Shor.AF.SF17p

namespace Shor
namespace AF
namespace LaneK

open KickForm KickLower KickCert KickBoards QubitCount PhaseProductLowerer SF17p

/-- `thm:step3`. -/
theorem step3_proof :
    SF17p.step3_Stmt := by
  intro P hP t k rho cls N D W S flag c L hs4 hmul h
  rw [k2_step3_K]
  have F := PhaseProductLowerer.ofPolicyShavedFacts P
  have hf := QubitCount.step3_factL (Lw := ofPolicyShaved P) (need := F.peak.need)
    (pc := fun wx _ wz _ => F.peak.need wx wz) N hs4 hmul
  obtain ⟨hg, ha, hp⟩ := hf
  obtain ⟨la, lp⟩ := QubitCount.lower_walkL (ofPolicyShaved P) F.peak.need F.peak.walk F.peak.cwalk hP
    (_root_.Shor.step3 N (D.grow 1) S flag) h true L hg
  exact ⟨la.trans ha, lp.trans hp⟩

/-- `thm:diff`. -/
theorem diff_proof :
    SF17p.diff_Stmt := by
  intro P hP t k rho cls D W S hcap L hD hS hres d h
  rw [k2_diff_K]
  have F := PhaseProductLowerer.ofPolicyShavedFacts P
  obtain ⟨hF, hB⟩ := QubitCount.diff_factsL (Lw := ofPolicyShaved P) (need := F.peak.need)
    (pc := fun wx _ wz _ => F.peak.need wx wz) (S := S) D hcap (regSize W.active) hD hS hres
  have key : ∀ d', QubitCount.SFactL (ofPolicyShaved P) F.peak.need (fun wx _ wz _ => F.peak.need wx wz)
      (cmpLtNWDifference D W S hcap) d' L L (L.card + (1 + negationScratch P.negation S.width)) := by
    intro d'; cases d'
    · exact hB
    · exact hF
  obtain ⟨hg, ha, hp⟩ := key d
  obtain ⟨la, lp⟩ := QubitCount.lower_walkL (ofPolicyShaved P) F.peak.need F.peak.walk F.peak.cwalk hP
    (cmpLtNWDifference D W S hcap) h d L hg
  exact ⟨la.trans ha, lp.trans hp⟩

end LaneK
end AF
end Shor
