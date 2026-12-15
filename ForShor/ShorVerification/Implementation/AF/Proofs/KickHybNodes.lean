import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybSkel

/-!
# The hybrid kick certificates' open nodes, as statements, and both claims proved from them (lane K)

The 7 open nodes of P-AF16hn run 1 as `X_Stmt` (bundle `SF16.HybNodes`); `sf_hybrid_coherent_kick_of_nodes`,
`sf_hybrid_measured_kick_of_nodes` prove the two workbench hybrid claims from the bundle and `KTrA_qft`. Four fields are false as stated (P-AF16hq; marked
below), so the bundle is superseded: `KickCertFinal.lean` closes both claims from P-AF16hq's corrected nodes (the run's
other hypotheses `leaf_site_error`, `twiddle_leaf_error`, `MKTrA_seq` are unused).
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- N4 `hyb_leaf_using`: a kicked `usingOps` site (fresh transient) on `Att w` is within
`pi * allowance * ‖w‖` of the printed `callChild` gate. -/
abbrev sf_hyb_leaf_using_Stmt : Prop :=
  ∀  (P : ShorLoweringPolicy) (_hP : P.Admissible) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope) (f : Form) (_hf : k.σ s = some f)
    (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hxz : Disjoint x z)
    (_hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (_hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (_htc : tc = sf16r2_tc k ctrl)
    (_hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (Q : Set ℕ) (_hQ : tc ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (w : Model.qs.State)
    (_hw' : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) w),
    ‖sf_evalL (let g := opsLow (k.real f) (usingOps P .bands (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g) (sf16r2_AttK Model.qs k w) -
      sf_evalL (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false)) (sf16r2_AttK Model.qs k w)‖ ≤
      Real.pi * ((allowance f k.p (usingOps P .bands (f.config k.p tc) ctrl phi x z) : ℚ) : ℝ) * ‖w‖

/-- N4 wrapper `HKPL_mid`. -/
-- **FALSE as stated** (P-AF16hq): needs `B ≤ sentinel`; corrected: `SF16.sf17_mid_Stmt` (`KickHybQ.lean`). Kept for compatibility; not used by the closed
-- certificates (`KickCertFinal.lean`).
abbrev sf_HKPL_mid_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (x z : Reg) (θ : Angle)
    (_hG : sf_Good B k s x z) (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (middleK P .bands (ofPolicyShaved P) k s x z θ) (Hybrid.AFProvider.afMiddle (ofPolicyShaved P) x z θ)
      (middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s x z θ)

/-- N4 wrapper `HKPL_root` (controlled or not). -/
-- **FALSE as stated** (P-AF16hq): needs `B ≤ sentinel` and `t = tIdle`; corrected: `SF16.sf17_root_Stmt` (`KickHybQ.lean`). Kept for compatibility; not used by the closed
-- certificates (`KickCertFinal.lean`).
abbrev sf_HKPL_root_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (_hG : sf_Good B k s x z) (_hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (rootK P .bands (ofPolicyShaved P) k s ctrl phi x z)
      (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c phi x z)
      (rootK P .bands (ofPolicyShaved P) (k.withMode .ledger) s ctrl phi x z)

/-- N7 `HKPL_core`: skeleton assembly of `afCoreAtK` against `afCoreAt`. -/
-- **FALSE as stated** (P-AF16hq): needs `Q ≥ layoutTop`; corrected: `SF16.sf17_core2_Stmt` (`KickHybQ.lean`). Kept for compatibility; not used by the closed
-- certificates (`KickCertFinal.lean`).
abbrev sf_HKPL_core_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (hybridRun P σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits, q ∈ Q),
    sf_HKPL (hybridRun P σ p inst m .gadget) Q (afCoreAtK P σ p inst m c ctrl .gadget)
      (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl) (afCoreAtK P σ p inst m c ctrl .ledger)

/-- N8 `HKPL_qftExp`. -/
-- **FALSE as stated** (P-AF16hq): its footprint conjunct fails (`Q ⊇ x.reserve` is the QFT workspace; witness `a = 2, N = 3, m = 2`); replaced by `SF16.sf17_qft_HB` (`KickHybQ.lean`). Kept for compatibility; not used by the closed
-- certificates (`KickCertFinal.lean`).
abbrev sf_HKPL_qftExp_Stmt : Prop :=
  ∀ (_H3 : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x)
    (Q : Set ℕ) (_hQ : (hybridRun P σ p inst m .gadget).lay.tIdle ∈ Q ∧
      (∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits, q ∈ Q) ∧
      (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.reserve.qubits,
        q ∈ Q)),
    sf_HKPL (hybridRun P σ p inst m .gadget) Q
      (lowerQFTK P .bands (ofPolicyShaved P) (hybridRun P σ p inst m .gadget) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq)
      ((ofPolicyShaved P).lowerQFT
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq)
      (lowerQFTK P .bands (ofPolicyShaved P) (hybridRun P σ p inst m .ledger) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq)

/-- N9 `hyb_coh_dist`. -/
abbrev sf_hyb_coh_dist_Stmt : Prop :=
  ∀  (_H3 : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x),
    ‖sf_evalL (afCoherentHybridK P σ p inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) -
      sf_evalL (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq)
        (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))‖ ≤
      epsOf p (ledgerUnits (afCoherentHybridK P σ p inst m hq .ledger))

/-- N11 instantiation: measured kicked-vs-printed distance from `runState`. -/
abbrev sf_hyb_meas_dist_Stmt : Prop :=
  ∀  (_H3 : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1),
    Readout.l2 (Reference.referenceXWidth inst)
      ((afMeasuredHybridK P σ p inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))) -
        (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (afMeasuredHybridK P σ p inst m .ledger))

/-- The open nodes of the J5 kick certificate, one field per node `X : X_Stmt`. -/
structure HybNodes : Prop where
  sf_hyb_leaf_using : sf_hyb_leaf_using_Stmt
  sf_HKPL_mid : sf_HKPL_mid_Stmt
  sf_HKPL_root : sf_HKPL_root_Stmt
  sf_HKPL_core : sf_HKPL_core_Stmt
  sf_HKPL_qftExp : sf_HKPL_qftExp_Stmt
  sf_hyb_coh_dist : sf_hyb_coh_dist_Stmt
  sf_hyb_meas_dist : sf_hyb_meas_dist_Stmt

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- N13 final, coherent. -/
theorem sf_hybrid_coherent_kick_of_nodes (H : SF16.HybNodes) (_H1 : SF16.sf16r2_leaf_site_error_Stmt)
    (_H2 : SF16.sf16r2_twiddle_leaf_error_Stmt) (H3 : SF16.sf16r2_KTrA_qft_Stmt)
    (_H4 : SF16.sf16r2_MKTrA_seq_Stmt) (P : ShorLoweringPolicy) :
    KickCert.HybridCoherentKickCorrectStmt P := by
  intro hP σ p hσ m T hT inst hodd hK hq
  have hprint := IR.HRSHybrid.ShaveCert.afHybrid_coherent_correct P hP m T hT inst hodd hq
  have hn := SF16.sf_hyb_run_facts P σ p hσ inst m .gadget
  have h10 := SF16.sf_hyb_coh_catinv P hP σ p hσ inst m hK hodd T hq
  have h9 := H.sf_hyb_coh_dist H3 P hP σ p hσ inst m hK hodd hq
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

/-- N14 final, measured. -/
theorem sf_hybrid_measured_kick_of_nodes (H : SF16.HybNodes) (_H1 : SF16.sf16r2_leaf_site_error_Stmt)
    (_H2 : SF16.sf16r2_twiddle_leaf_error_Stmt) (H3 : SF16.sf16r2_KTrA_qft_Stmt)
    (_H4 : SF16.sf16r2_MKTrA_seq_Stmt) (P : ShorLoweringPolicy) :
    KickCert.HybridMeasuredKickCorrectStmt P := by
  intro hP σ p hσ m T hT inst hodd hK
  have hprint := IR.HRSHybrid.ShaveCert.afHybrid_measured_correct P hP m T hT inst hodd
  have h11 := H.sf_hyb_meas_dist H3 P hP σ p hσ inst m hK hodd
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
