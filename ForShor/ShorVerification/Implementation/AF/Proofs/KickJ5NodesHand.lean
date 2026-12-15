import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Nodes
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowLocality

/-!
# J5 kick certificate: open nodes proved by hand (lane K)

Fields of `SF16.J5Nodes` discharged here:
* `sf16r2_KTrA_atom`, `sf16r2_KTrA_qft_unkicked`, `sf16r2_KTrA_macro_unkicked`: an unkicked leaf is the printed one
  gate for gate, in every mode, so its error is `0`; its ledger is `0` (no sentinel);
* `sf16r2_coh_start`: the lowering workspace is clean on `ket 0` (P-AF12's `LoweredShorReady`);
* `sf16r2_coh_printed_success`: the printed coherent circuit meets the bound (P-AF12's `j5_coherent_correct`);
* `sf16r2_Att_comm_M`: `Att` commutes with a measured low gate off the catalyst (the Born projectors and `X` of
  a qubit outside the catalyst commute with the catalyst's `X` strings);
* `sf16r2_MKTrA_unitary`, `sf16r2_MKTrA_meas`: the measured transport of a unitary block (branch by branch,
  `Readout.l2_le_of_branch_le`) and of a measurement or feed-forward phase (the same gate on both sides).
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

theorem sf16r2_KTrA_atom_proof : sf16r2_KTrA_atom_Stmt := by
  intro qs _ _ _ P _hP t k cls T G hws hseq hadj hqft hprod hsent
  have e : ∀ k' : KRun, lowerGateK P t (ofPolicyShaved P) k' 1 cls G hws = sf_printed P G hws := by
    intro k'
    unfold sf_printed
    cases G with
    | seq U V => exact absurd rfl (hseq U V)
    | adj U => exact absurd rfl (hadj U)
    | QFT r => exact absurd rfl (hqft r)
    | SignedPhaseProd phi x z => simp only [lowerGateK, hprod]; rfl
    | CSignedPhaseProd c phi x z => simp only [lowerGateK, hprod]; rfl
    | _ => rfl
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e k, sub_self, norm_zero, zero_mul]
  · unfold sf_budget
    rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

theorem sf16r2_KTrA_qft_unkicked_proof : sf16r2_KTrA_qft_unkicked_Stmt := by
  intro qs _ _ _ P t k cls T r hws hs hsent
  have e : ∀ md : KMode, lowerGateK P t (ofPolicyShaved P) (k.withMode md) 1 cls (Gate.QFT r) hws =
      sf_printed P (Gate.QFT r) hws := by
    intro md
    unfold sf_printed
    simp only [lowerGateK]
    cases hc : cls.qft r with
    | none => rfl
    | some s => simp [lowerQFTK, KRun.withMode, hs s hc]; rfl
  have e0 : lowerGateK P t (ofPolicyShaved P) k 1 cls (Gate.QFT r) hws = sf_printed P (Gate.QFT r) hws := by
    have := e k.mode
    simpa [KRun.withMode] using this
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e0, sub_self, norm_zero, zero_mul]
  · unfold sf_budget
    rw [e .ledger, sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

theorem sf16r2_KTrA_macro_unkicked_proof : sf16r2_KTrA_macro_unkicked_Stmt := by
  intro qs _ _ _ P hP t k cls T G hws ctrl phi x z hG hs hsent
  have e : ∀ md : KMode, lowerGateK P t (ofPolicyShaved P) (k.withMode md) 1 cls G hws = sf_printed P G hws := by
    intro md
    rw [sf_N9_printed_site P hP ctrl phi x z G hG hws]
    cases G with
    | seq U V =>
      simp only [lowerGateK, hG]
      cases hc : cls.site ctrl x z with
      | none => rfl
      | some s => simp [siteS, KRun.withMode, hs s hc]
    | _ => simp [macroArgs?] at hG
  have e0 : lowerGateK P t (ofPolicyShaved P) k 1 cls G hws = sf_printed P G hws := by
    have := e k.mode
    simpa [KRun.withMode] using this
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e0, sub_self, norm_zero, zero_mul]
  · unfold sf_budget
    rw [e .ledger, sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

theorem sf16r2_coh_start_proof : sf16r2_coh_start_Stmt := by
  intro qs _ _ _ P hP inst m h hws
  obtain ⟨hr, hcirc⟩ := AFP12.sf_loweredShorReady P qs inst m
  have hclean :=
    PhaseProductLowerer.LoweredShorReady.workspace_clean (qs := qs) (L := ofPolicyShaved P) hP hr
  have key : ∀ (g : Gate) (_e : hr.circuit = g) (hw1 : (ofPolicyShaved P).GateWorkspaceOK g),
      (ofPolicyShaved P).GateWorkspaceCleanState qs g hw1 (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    intro g e
    subst e
    intro hw1
    exact hclean
  exact key _ hcirc hws

theorem sf16r2_coh_printed_success_proof : sf16r2_coh_printed_success_Stmt := by
  intro P hP qs _ _ _ _ m T hT inst h hws
  have e : sf_printed P h.gate hws = ReferenceAF.circuitOf (ReferenceAF.ready_shaved P 1 inst m) := by
    unfold sf_printed ReferenceAF.circuitOf
    exact PhaseProductLowerer.lowerGate_congr _ rfl _ _
  rw [e]
  exact ReferenceAF.j5_coherent_correct P hP qs m T hT inst

theorem sf16r2_MKTrA_unitary_proof : sf16r2_MKTrA_unitary_Stmt := by
  intro qs _ _ _ _ P t k rho cls T g hws hws' b h ψ hcl hwcs n
  refine Readout.l2_le_of_branch_le n _ _ b (fun r _ => ?_)
  exact h (ψ r) (hcl r) (hwcs r)

theorem sf16r2_MKTrA_meas_proof : sf16r2_MKTrA_meas_Stmt := by
  intro qs _ _ _ _ P t k rho cls T q j hw1 hw1' hw2 hw2' _ _
  refine ⟨fun ψ _ _ n => ?_, fun ψ _ _ n => ?_⟩
  · refine Readout.l2_le_of_branch_le n _ _ 0 (fun r _ => ?_)
    simp only [lowerMK, PhaseProductLowerer.lowerM, ReferenceAF.mapUnitary, Pi.sub_apply, sub_self, norm_zero,
      zero_mul, le_refl]
  · refine Readout.l2_le_of_branch_le n _ _ 0 (fun r _ => ?_)
    simp only [lowerMK, PhaseProductLowerer.lowerM, ReferenceAF.mapUnitary, Pi.sub_apply, sub_self, norm_zero,
      zero_mul, le_refl]

theorem sf16r2_measProj_xStr_aux {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (q o : ℕ) (qf : ℕ → ℕ) (l : List ℕ) (hl : ∀ i ∈ l, qf i ≠ q)
    (ψ : qs.State) :
    MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL (qs := qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id) ψ) =
      LowerGateClass.evalL (qs := qs) (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id)
        (MeasureClass.measProj (qubitReg q) o ψ) := by
  induction l generalizing ψ with
  | nil => simp [LowerGateClass.evalL_id]
  | cons i l ih =>
    rw [List.foldr_cons, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      Readout.measProj_commXL (hl i (List.mem_cons_self ..)) o ψ]

theorem sf16r2_measProj_Att {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (f : Form) (p : KParams) (lay : KLayout) (q o : ℕ)
    (hq : q ∉ lay.cat.qubits) (ψ : qs.State) :
    MeasureClass.measProj (qubitReg q) o (sf16r2_Att qs f p lay ψ) =
      sf16r2_Att qs f p lay (MeasureClass.measProj (qubitReg q) o ψ) := by
  have hx : ∀ k ψ', MeasureClass.measProj (qubitReg q) o (sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k) ψ') =
      sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k) (MeasureClass.measProj (qubitReg q) o ψ') := by
    intro k ψ'
    show MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) ψ') =
      LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) (MeasureClass.measProj (qubitReg q) o ψ')
    unfold sf16r2_xStr
    apply sf16r2_measProj_xStr_aux
    intro i hi he
    simp only [List.mem_filter, List.mem_range] at hi
    apply hq
    rw [← he, List.getD_eq_getElem _ _ (by simpa [Reg.width] using hi.1)]
    exact List.getElem_mem _
  cases f with
  | b3 => rfl
  | b2r m =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]
  | b2u =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]

theorem sf16r2_Att_comm_M_proof : sf16r2_Att_comm_M_Stmt := by
  intro qs _ _ _ _ f p lay g hg ψ
  induction g generalizing ψ with
  | unitary g =>
    funext r
    exact sf16r2_Att_comm f p lay g (fun q hq => hg q hq) (ψ r)
  | seq a b iha ihb =>
    simp only [MLowGate.lowSupport, Finset.mem_union, not_or] at hg
    show MLowGate.eval b (MLowGate.eval a _) = _
    rw [iha (fun q hq => (hg q hq).1), ihb (fun q hq => (hg q hq).2)]
    rfl
  | measureReset q =>
    have hq : q ∉ lay.cat.qubits := fun h => hg q h (by simp [MLowGate.lowSupport])
    funext r
    show (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (sf16r2_Att qs f p lay (ψ r.dropLast))) =
      sf16r2_Att qs f p lay (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast))
    by_cases h : r = []
    · simp [h]
    · simp only [h, dite_false, measureResetBranchL]
      cases r.getLast h
      · simp only [Bool.false_eq_true, ite_false]
        exact sf16r2_measProj_Att f p lay q 0 hq _
      · simp only [ite_true]
        rw [sf16r2_measProj_Att f p lay q 1 hq]
        exact sf16r2_Att_comm f p lay (LowGate.X q)
          (fun q' hq' hm => hq (by simp [LowGate.lowFootprint] at hm; exact hm ▸ hq')) _
  | ffPhase q j =>
    have hq : q ∉ lay.cat.qubits := fun h => hg q h (by simp [MLowGate.lowSupport])
    funext r
    exact sf16r2_Att_comm f p lay _
      (fun q' hq' hm => hq (by simp [LowGate.lowFootprint] at hm; exact hm ▸ hq')) (ψ r)

end SF16
end AF
end Shor
