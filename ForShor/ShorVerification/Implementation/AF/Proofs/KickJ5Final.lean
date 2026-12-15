import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N1
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N2
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N3

/-!
# The J5 kick certificates from the proved nodes (lane K)

* `AF.j5_coherent_kick_of_qft (hq : SF16.sf16r2_KTrA_qft_Stmt) P : KickCert.J5CoherentKickCorrectStmt P`: every node of
  the coherent claim is proved except the kicked QFT plan's transport `KTrA_qft`;
* `AF.j5_semiclassical_kick_of (h_mj5 : SF16.sf16r2_MKTrA_j5_Stmt) P : KickCert.J5SemiclassicalKickCorrectStmt P`:
  every node of the semiclassical claim is proved except the whole circuit's measured transport `MKTrA_j5`.
Both apply to every printed J5 instance: the statements are the workbench's (`KickSizeOK` is their own hypothesis; the
corrected node premises of P-AF16n2 are discharged at the gate). This replaces `KickJ5Nodes.J5Nodes`, whose
`site_facts` field is false as stated (P-AF16n2). `SF16.sf16r2_KTrA_macro_of_leaf` (moved from K15b) is here. No `sorry`.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

theorem sf16r2_KTrA_macro_of_leaf (h_leaf : sf16r2_leaf_site_error_Stmt) : sf16r2_KTrA_macro_Stmt := by
  intro qs _ _ _ P hP t k cls hmode T G hws ctrl phi x z hG s hs f hf hfit hw hph hap hS htF
  have e : ∀ k' : KRun, lowerGateK P t (ofPolicyShaved P) k' 1 cls G hws =
      siteS P t (ofPolicyShaved P) k' 1 s ctrl phi x z := by
    intro k'
    cases G with
    | seq U V => simp only [lowerGateK, hG, hs]
    | _ => simp [macroArgs?] at hG
  have hb : sf_budget P t k 1 cls G hws =
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p (sf16r2_tc k ctrl)) 1 ctrl phi x z) : ℚ) : ℝ) := by
    unfold sf_budget
    rw [e (k.withMode .ledger)]
    exact sf_N15_ledger_site P t k 1 s f hf ctrl phi x z _ rfl
  intro w hw' _
  rw [e k, sf_N9_printed_site P hP ctrl phi x z G hG hws, hb]
  exact h_leaf P hP t k hmode htF s f hf ctrl phi x z hfit hw (sf16r2_tc k ctrl) rfl hph hap T hS w hw'

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **The coherent J5 kick certificate**, given `KTrA_qft`. -/
theorem j5_coherent_kick_of_qft (hq : SF16.sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) : KickCert.J5CoherentKickCorrectStmt P := by
  have hM : SF16.sf16r2_KTrA_macro_Stmt := SF16.sf16r2_KTrA_macro_of_leaf @SF16.sf_leaf_site_error
  have h15 : SF16.sf_step15_corrStmt := SF16.sf_step15 @hM @hq
  have h234 : SF16.sf_step234_corrStmt := SF16.sf_step234 @hM @hq
  have hcore : SF16.sf_core_corrStmt := SF16.sf_core @h15 @h234
  have hmod : SF16.sf_modExp_corrStmt := SF16.sf_modExp @hcore
  have hgate : SF16.sf16r2_KTrA_gate_Stmt := SF16.sf_gate @hmod @hq
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK h hws
  have hKT := hgate (qs := qs) P hP σ p hσ inst m hK h hws
  have hcs := SF16.sf16r2_coh_start_proof (qs := qs) P hP inst m h hws
  have hci := SF16.sf_n3_coh_cat_inv (qs := qs) P hP σ p hσ inst m T h hws
  have hps := SF16.sf16r2_coh_printed_success_proof P hP qs m T hT inst h hws
  have hfit : LayoutFits (sf_catForm σ) p (j5CoherentRun P σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl qs (sf16r2_catSet (j5CoherentRun P σ p inst m).lay)
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5CoherentRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hψ1 : ‖runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))‖ = 1 := by
    rw [hrun]
    change ‖sf16r2_Att qs (sf_catForm σ) p (j5CoherentRun P σ p inst m).lay
      (qs.ket (RegEncoding.zero (Basis := qs.Basis)))‖ = 1
    rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
    exact ket_norm_one qs _
  have hε : ‖LowerGateClass.evalL (qs := qs) (j5CoherentK P σ p h hws)
        (sf16r2_AttK qs (j5CoherentRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) -
      LowerGateClass.evalL (qs := qs) (sf_printed P h.gate hws)
        (sf16r2_AttK qs (j5CoherentRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))))‖ ≤
      epsOf p (ledgerUnits (j5CoherentK P σ p h hws .ledger)) *
        ‖qs.ket (RegEncoding.zero (Basis := qs.Basis))‖ :=
    hKT _ (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hcs
  rw [ket_norm_one qs, mul_one, ← hrun] at hε
  have hn1 : ‖LowerGateClass.evalL (qs := qs) (j5CoherentK P σ p h hws)
      (runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hψ1
  have hn2 : ‖LowerGateClass.evalL (qs := qs) (sf_printed P h.gate hws)
      (runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))‖ = 1 := by
    rw [sf_N1_norm]; exact hψ1
  have h2 := sf_N2_coherent_prob (qs := qs) (LowerGateClass.evalL (qs := qs)) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1)) (ReferenceAF.x (ofPolicyShaved P) inst m).active
    (ord inst.a inst.N inst.coprime) (ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
    (sf_printed P h.gate hws) (j5CoherentK P σ p h hws)
    (runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))
    (runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) hn2 hn1
  linarith

theorem j5_semiclassical_kick_of (h_mj5 : SF16.sf16r2_MKTrA_j5_Stmt) (P : ShorLoweringPolicy) : KickCert.J5SemiclassicalKickCorrectStmt P := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK RL
  have h16 := h_mj5 (qs := qs) P hP σ p hσ inst m hK
  have h17 := SF16.sf_n3_semi_l2_one (qs := qs) P hP σ p hσ inst m hK
  have h17b := SF16.sf_n3_semi_printed_success (qs := qs) P hP σ p hσ m T hT inst hK
  have h3 := sf_N3_measured_prob (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (ord inst.a inst.N inst.coprime)
    (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active) rfl
    ((j5SemiclassicalK P σ p inst m).eval
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))
    ((ReferenceAF.j5Semiclassical P inst m).eval
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))
    h17.1 h17.2 _ h16
  exact le_trans (sub_le_sub_right h17b _) h3


end AF
end Shor
