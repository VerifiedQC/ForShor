import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Q
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5M
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybQ

/-!
# The K5 kick-form correctness certificates, closed (lane K)

Workbench statements verbatim, no hypotheses:
* `AF.j5_coherent_kick P : KickCert.J5CoherentKickCorrectStmt P`;
* `AF.j5_semiclassical_kick P : KickCert.J5SemiclassicalKickCorrectStmt P`;
* `AF.hybrid_coherent_kick P : KickCert.HybridCoherentKickCorrectStmt P`;
* `AF.hybrid_measured_kick P : KickCert.HybridMeasuredKickCorrectStmt P`.
From `SF16.sf_qk_main` (P-AF16q), `SF16.sf_m16_MKTrA_j5_of_qft` (P-AF16m), `KickJ5Final`, and P-AF16hq's nodes.
-/

namespace Shor
namespace AF

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **The coherent J5 kick certificate.** -/
theorem j5_coherent_kick (P : ShorLoweringPolicy) : KickCert.J5CoherentKickCorrectStmt P :=
  j5_coherent_kick_of_qft @SF16.sf_qk_main P

/-- **The semiclassical J5 kick certificate.** -/
theorem j5_semiclassical_kick (P : ShorLoweringPolicy) : KickCert.J5SemiclassicalKickCorrectStmt P :=
  j5_semiclassical_kick_of (SF16.sf_m16_MKTrA_j5_of_qft @SF16.sf_qk_main) P

/-- **hybrid coherent kick**: the workbench statement, no hypotheses. -/
theorem hybrid_coherent_kick (P : ShorLoweringPolicy) :
    KickCert.HybridCoherentKickCorrectStmt P := by
  intro hP σ p hσ m T hT inst hodd hK hq
  have hprint := IR.HRSHybrid.ShaveCert.afHybrid_coherent_correct P hP m T hT inst hodd hq
  have hn := SF16.sf_hyb_run_facts P σ p hσ inst m .gadget
  have h10 := SF16.sf_hyb_coh_catinv P hP σ p hσ inst m hK hodd T hq
  have h9 := SF16.sf_hyb_coh_dist_proof @SF16.sf_qk_main P hP σ p hσ inst m hK hodd hq
  have hn1 : ‖LowerGateClass.evalL (qs := Model.qs) (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have hn2 : ‖LowerGateClass.evalL (qs := Model.qs) (afCoherentHybridK P σ p inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hn.2.2.2.2.2.2
  have h2 := sf_N2_coherent_prob (qs := Model.qs) (LowerGateClass.evalL (qs := Model.qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active
    (ord inst.a inst.N inst.coprime)
    (ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq) (afCoherentHybridK P σ p inst m hq)
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))
    (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) hn1 hn2
  have h9' : ‖LowerGateClass.evalL (qs := Model.qs) (afCoherentHybridK P σ p inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      LowerGateClass.evalL (qs := Model.qs) (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq)
      (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afCoherentHybridK P σ p inst m hq .ledger)) := h9
  linarith


/-- **hybrid measured kick**: the workbench statement, no hypotheses. -/
theorem hybrid_measured_kick (P : ShorLoweringPolicy) :
    KickCert.HybridMeasuredKickCorrectStmt P := by
  intro hP σ p hσ m T hT inst hodd hK
  have hprint := IR.HRSHybrid.ShaveCert.afHybrid_measured_correct P hP m T hT inst hodd
  have h11 := SF16.sf_hyb_meas_dist_proof @SF16.sf_qk_main P hP σ p hσ inst m hK hodd
  have h12 := SF16.sf_hyb_meas_l2_one P hP σ p hσ inst m hK hodd
  have h12b := SF16.sf_hyb_meas_catinv P hP σ p hσ inst m hK hodd T
  have h3 := sf_N3_measured_prob (qs := Model.qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst) rfl
    ((afMeasuredHybridK P σ p inst m).eval
      (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    ((IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
      (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))
    h12.1 h12.2 _ h11
  exact le_trans (sub_le_sub_right (hprint.trans_eq h12b.symm) _) h3

end AF
end Shor
