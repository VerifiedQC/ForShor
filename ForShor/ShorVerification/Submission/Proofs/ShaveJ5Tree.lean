import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5

/-!
# P-AF12's certificates through the tree lowerer

Leaf module (not in the umbrella). P-AF12's run declarations
(`Submission/Proofs/ShaveJ5.lean`, `Shor.AFP12`) from `sf_thm_agree` on, with `ofPolicyShaved P` replaced by
`ofTreeShaved P t` and `ready_shaved P` by `ready_treeShaved P t`; the lowerer-independent part (N1-N5) is P-AF12's own,
reused through `open AFP12`. Mechanical port: nothing else changed. The tree's `full_board` names the aliases
`ReferenceAF.j5Tree_coherent_correct` / `j5Tree_semiclassical_correct` (`AFSym.treeCertificateFor`).
-/

namespace Shor

open QSemantics

open PhaseProductLowerer

open _root_.Shor.Reference

namespace AFP12T
open AFP12
theorem sf_thm_agree (P : ShorLoweringPolicy) (t : ShorLoweringTree) : ReferenceAF.J5TreeAgreeStmt P t := by
  intro _ qs _ _ inst m
  have h := (ReferenceAF.ready_treeShaved P t 1 inst m).layout
  exact sf_Ag_orderFindingApprox (qs := qs) h.modMul h.step4Workspace
    (ReferenceAF.orderFindingSpaceLayout _ inst m) _
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q))



/-! ## N7: lowering workspace transport -/

section N7

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- N7: the AF site programs have a clean workspace on every state (empty reserves). -/
theorem sf_wcs_opsGate (L : PhaseProductLowerer) (ops : List AF.Op)
    (hws : L.GateWorkspaceOK (AF.opsGate ops)) (ψ : qs.State) :
    L.GateWorkspaceCleanState qs (AF.opsGate ops) hws ψ := by
  induction ops generalizing ψ with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨?_, ih _ _⟩
    cases o with
    | cnot c t => exact trivial
    | tof a b t => exact trivial
    | tap θ a b =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | ctap θ c a b =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | child l θ X Z =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | cchild l c θ X Z =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)

theorem sf_Tr_refl (L : PhaseProductLowerer) (S : Set ℕ) (G : Gate) (hws : L.GateWorkspaceOK G) :
    sf_Tr qs L S G G hws hws := by
  intro ψ _ h
  exact ⟨h, rfl⟩

theorem sf_Tr_seq {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} {U U' V V' : Gate}
    (hws : (ofTreeShaved P t).GateWorkspaceOK (U ;; V))
    (hws' : (ofTreeShaved P t).GateWorkspaceOK (U' ;; V'))
    (hU : sf_Pres qs S U)
    (h1 : sf_Tr qs (ofTreeShaved P t) S U U' hws.1 hws'.1)
    (h2 : sf_Tr qs (ofTreeShaved P t) S V V' hws.2 hws'.2) :
    sf_Tr qs (ofTreeShaved P t) S (U ;; V) (U' ;; V') hws hws' := by
  intro ψ hcl hclean
  obtain ⟨cU, cV⟩ := hclean
  obtain ⟨cU', eU⟩ := h1 ψ hcl cU
  have hLU : LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate U hws.1) ψ =
      qs.eval U ψ := lowerGate_correctness qs (ofTreeShaved P t) hP U hws.1 ψ cU
  have hLU' : LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate U' hws'.1) ψ =
      qs.eval U ψ := by
    rw [lowerGate_correctness qs (ofTreeShaved P t) hP _ _ ψ cU', eU]
  rw [hLU] at cV
  obtain ⟨cV', eV⟩ := h2 (qs.eval U ψ) (sf_pres_cl hU hcl) cV
  refine ⟨⟨cU', ?_⟩, ?_⟩
  · change (ofTreeShaved P t).GateWorkspaceCleanState qs V' hws'.2
      (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate U' hws'.1) ψ)
    rw [hLU']; exact cV'
  · rw [QSemantics.eval_seq, QSemantics.eval_seq, eU, eV]

theorem sf_Tr_adj_aux {P : ShorLoweringPolicy} {t : ShorLoweringTree} (_hP : P.Admissible) {S : Set ℕ} {U U' : Gate}
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj U))
    (hws' : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj U'))
    (hU : sf_Pres qs S U)
    (h : sf_Tr qs (ofTreeShaved P t) S U U' hws hws') :
    sf_Tr qs (ofTreeShaved P t) S (Gate.adj U) (Gate.adj U') hws hws' := by
  intro ψ hcl hclean
  change (ofTreeShaved P t).GateWorkspaceCleanState qs U hws (qs.eval (Gate.adj U) ψ) at hclean
  obtain ⟨cb, e⟩ := h (qs.eval (Gate.adj U) ψ) (sf_pres_cl (sf_pres_adj hU) hcl) hclean
  have hfwd : qs.eval U' (qs.eval (Gate.adj U) ψ) = ψ := by
    rw [e, QSemantics.eval_apply_adj]
  have hback : qs.eval (Gate.adj U') ψ = qs.eval (Gate.adj U) ψ := by
    conv_lhs => rw [← hfwd]
    rw [QSemantics.eval_adj_apply]
  refine ⟨?_, hback⟩
  change (ofTreeShaved P t).GateWorkspaceCleanState qs U' hws' (qs.eval (Gate.adj U') ψ)
  rw [hback]; exact cb

theorem sf_Tr_adj {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} {U U' : Gate}
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj U))
    (hws' : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj U'))
    (hU : sf_Pres qs S U) (_hU' : sf_Pres qs S U')
    (h : sf_Tr qs (ofTreeShaved P t) S U U' hws hws') :
    sf_Tr qs (ofTreeShaved P t) S (Gate.adj U) (Gate.adj U') hws hws' :=
  sf_Tr_adj_aux (t := t) hP hws hws' hU h

/-- Rewriting the target gate (and its workspace proof) of a transport statement. -/
theorem sf_Tr_congr {L : PhaseProductLowerer} {S : Set ℕ} {G G' G'' : Gate}
    {hws : L.GateWorkspaceOK G} {hws' : L.GateWorkspaceOK G'} {hws'' : L.GateWorkspaceOK G''}
    (e : G'' = G') (h : sf_Tr qs L S G G'' hws hws'') : sf_Tr qs L S G G' hws hws' := by
  subst e; exact h

/-- N7: a macro site and its `fullBoardAF 1` replacement. -/
theorem sf_Tr_macro (P : ShorLoweringPolicy) (t : ShorLoweringTree) (S : Set ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.PhaseProdUsing phi x z ws)) :
    sf_Tr qs (ofTreeShaved P t) S (Gate.PhaseProdUsing phi x z ws)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have e : AF.stripUsingGate 1 phi x z = AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws) :=
    (AF7bP.unextendBy_macro _ _ _ _ _ ws).symm
  have hws'' : (ofTreeShaved P t).GateWorkspaceOK (AF.stripUsingGate 1 phi x z) :=
    e ▸ AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws
  refine sf_Tr_congr e (hws'' := hws'') ?_
  intro ψ hcl hclean
  exact ⟨sf_wcs_opsGate _ _ hws'' ψ, sf_site_agree S phi ws hx hz hcl⟩

theorem sf_Tr_cmacro (P : ShorLoweringPolicy) (t : ShorLoweringTree) (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.CPhaseProdUsing ctrl phi x z ws)) :
    sf_Tr qs (ofTreeShaved P t) S (Gate.CPhaseProdUsing ctrl phi x z ws)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have e : AF.cStripUsingGate 1 ctrl phi x z = AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws) :=
    (AF7bP.unextendBy_cmacro _ _ _ _ _ _ ws).symm
  have hws'' : (ofTreeShaved P t).GateWorkspaceOK (AF.cStripUsingGate 1 ctrl phi x z) :=
    e ▸ AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws
  refine sf_Tr_congr e (hws'' := hws'') ?_
  intro ψ hcl hclean
  exact ⟨sf_wcs_opsGate _ _ hws'' ψ, sf_csite_agree S ctrl phi ws hcx hcz hx hz hcl⟩

/-- Transport is monotone in the clean set. -/
theorem sf_Tr_mono {L : PhaseProductLowerer} {S S' : Set ℕ} (h : S' ⊆ S) {G G' : Gate}
    {hws : L.GateWorkspaceOK G} {hws' : L.GateWorkspaceOK G'}
    (hT : sf_Tr qs L S' G G' hws hws') : sf_Tr qs L S G G' hws hws' :=
  fun ψ hψ hc => hT ψ (sf_cl_mono (fun _b hb q hq => hb q (h hq)) hψ) hc

/-- Sequencing, with the `fullBoardAF 1` rewrite computed on the head (not a `zeroExtend`). -/
theorem sf_Tr_fba_seq {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} {U V : Gate}
    (hne : ∀ r n, U ≠ Gate.zeroExtend r n)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (U ;; V)) (hU : sf_Pres qs S U)
    (h1 : sf_Tr qs (ofTreeShaved P t) S U (AF.fullBoardAF 1 U) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1))
    (h2 : sf_Tr qs (ofTreeShaved P t) S V (AF.fullBoardAF 1 V) hws.2
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2)) :
    sf_Tr qs (ofTreeShaved P t) S (U ;; V) (AF.fullBoardAF 1 (U ;; V)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have e : AF.fullBoardAF 1 U ;; AF.fullBoardAF 1 V = AF.fullBoardAF 1 (U ;; V) :=
    (AF7bP.unextendBy_seq _ _ hne).symm
  have hws'' : (ofTreeShaved P t).GateWorkspaceOK (AF.fullBoardAF 1 U ;; AF.fullBoardAF 1 V) :=
    ⟨AF.fullBoardAF_wsOK _ rfl 1 _ hws.1, AF.fullBoardAF_wsOK _ rfl 1 _ hws.2⟩
  exact sf_Tr_congr e (hws'' := hws'') (sf_Tr_seq (t := t) hP hws hws'' hU h1 h2)

/-- Adjoint, with the `fullBoardAF 1` rewrite computed. -/
theorem sf_Tr_fba_adj {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} {U : Gate}
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj U)) (hU : sf_Pres qs S U)
    (h : sf_Tr qs (ofTreeShaved P t) S U (AF.fullBoardAF 1 U) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws)) :
    sf_Tr qs (ofTreeShaved P t) S (Gate.adj U) (AF.fullBoardAF 1 (Gate.adj U)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_adj_aux (t := t) hP hws _ hU h

/-- A gate fixed by `fullBoardAF 1`. -/
theorem sf_Tr_fba_fix {P : ShorLoweringPolicy} {t : ShorLoweringTree} {S : Set ℕ} {G : Gate}
    (e : AF.fullBoardAF 1 G = G) (hws : (ofTreeShaved P t).GateWorkspaceOK G) :
    sf_Tr qs (ofTreeShaved P t) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_congr e.symm (hws'' := hws) (sf_Tr_refl _ S G hws)

/-- `H_reg W ;; C-macro ;; IQFT`: the shape of Steps 1 and 5. -/
theorem sf_Tr_hcq {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} (W : Reg)
    (hH : sf_Pres qs S (H_reg W)) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofTreeShaved P t).GateWorkspaceOK
      (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) :
    sf_Tr qs (ofTreeShaved P t) S (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))
      (AF.fullBoardAF 1 (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_fba_seq (t := t) hP (sf_Hreg_ne_zE W) hws hH (sf_Tr_fba_fix (t := t) (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) W) _)
    (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h) _
      (sf_pres_cmacro S ctrl phi ws)
      (sf_Tr_cmacro P t S ctrl phi ws hcx hcz hx hz _)
      (sf_Tr_fba_fix (t := t) (by exact rfl) _))
/-- `QFT r ;; macro ;; IQFT r`: the shape of Step 2 and of the multiplier. -/
theorem sf_Tr_qpq {P : ShorLoweringPolicy} {t : ShorLoweringTree} (hP : P.Admissible) {S : Set ℕ} (r : ExtReg)
    (hQ : sf_Pres qs S (Gate.QFT r)) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofTreeShaved P t).GateWorkspaceOK
      (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))) :
    sf_Tr qs (ofTreeShaved P t) S (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))
      (AF.fullBoardAF 1 (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_fba_seq (t := t) hP (by intro r n h; cases h) hws hQ (sf_Tr_fba_fix (t := t) rfl _)
    (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h) _
      (sf_pres_macro S phi ws)
      (sf_Tr_macro P t S phi ws hx hz _)
      (sf_Tr_fba_fix (t := t) rfl _))

section circuits

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
  {N c ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
  (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)

include hP

theorem sf_Tr_step1 (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step1 c N ctrl y work hw)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch) (step1 c N ctrl y work hw)
      (AF.fullBoardAF 1 (step1 c N ctrl y work hw)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have hown := hw.2.2
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hwk := sf_S'_notin_work hown
  have hx : ∀ q ∈ (hw.step1Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step1Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  exact sf_Tr_hcq (t := t) hP work.active (sf_pres_Hreg hwk) ctrl _ hw.step1Workspace hcy hcw hx hz hws

theorem sf_Tr_step2
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step2 N y work hw)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch) (step2 N y work hw)
      (AF.fullBoardAF 1 (step2 N y work hw)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step2Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step2Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step2Workspace.zExt.active.qubits := sf_S'_notin_grow hw.2.2
  exact sf_Tr_qpq (t := t) hP _ (sf_pres_QFT _ hQ) _ hw.step2Workspace hx hz hws

omit hP in
theorem sf_Tr_step3
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step3 N (y.grow 1) scratch flag)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch) (step3 N (y.grow 1) scratch flag)
      (AF.fullBoardAF 1 (step3 N (y.grow 1) scratch flag)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_fba_fix (t := t) (AF7bP.step3_fix _ _ _ _ _ _) hws

include hs4 in
theorem sf_Tr_step4
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step4 N (y.grow 1) work scratch flag hs4)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4)
      (AF.fullBoardAF 1 (step4 N (y.grow 1) work scratch flag hs4)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have hnS : ∀ q ∈ sf_S y work scratch, q ∉ scratch.active.qubits := by
    intro q hq hqa
    rcases hq with h | h | h
    · exact hs4.data_scratch_disjoint (sf_mem_grow_owned h) (List.mem_append_left _ hqa)
    · exact hs4.work_scratch_disjoint (List.mem_append_right _ h) (List.mem_append_left _ hqa)
    · exact scratch.active_reserve_disjoint hqa h
  have hnF : flag ∉ sf_S y work scratch := by
    rintro (h | h | h)
    · exact hs4.flag_not_data (sf_mem_grow_owned h)
    · exact hs4.flag_not_work (List.mem_append_right _ h)
    · exact hs4.flag_not_scratch (List.mem_append_right _ h)
  have hx : ∀ q ∈ (hs4.mulWorkspace.xExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_xExt_newBits hs4] at hq
    exact Or.inr (Or.inl (List.mem_of_mem_take hq))
  have hz : ∀ q ∈ (hs4.mulWorkspace.zExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_zExt_newBits hs4] at hq
    exact Or.inr (Or.inr (List.mem_of_mem_take hq))
  have hQ : sf_Pres qs (sf_S y work scratch) (Gate.QFT hs4.mulWorkspace.zExt) :=
    sf_pres_QFT _ hnS
  have hPmul : sf_Pres qs (sf_S y work scratch)
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt)) :=
    sf_pres_seq hQ (sf_pres_seq (sf_pres_macro _ _ _) (sf_pres_adj hQ))
  have hTmul := sf_Tr_qpq (t := t) (qs := qs) hP _ hQ
    ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) hs4.mulWorkspace hx hz
  have hPdiff : sf_Pres qs (sf_S y work scratch)
      (cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow) := by
    refine sf_pres_of_write (by simp [cmpLtNWDifference, Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [cmpLtNWDifference, Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false,
      false_or, or_false] at hw
    rcases hw with hw | hw
    · exact hnS q hq hw
    · exact hnS q hq hw
  have hPcnot : ∀ s, sf_Pres qs (sf_S y work scratch) (Gate.CNOT s flag) := by
    intro s
    refine sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hw
    exact hnF (hw ▸ hq)
  have hdne : ∀ r n, cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow ≠
      Gate.zeroExtend r n := by
    intro r n h; unfold cmpLtNWDifference at h; cases h
  have hfixd : AF.fullBoardAF 1 (cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow) =
      cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow :=
    AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _
  exact sf_Tr_fba_seq (t := t) hP (by intro r n h; cases h) hws hPmul (hTmul _)
    (sf_Tr_fba_seq (t := t) hP hdne _ hPdiff (sf_Tr_fba_fix (t := t) hfixd _)
      (sf_Tr_fba_seq (t := t) hP (by intro r n h; cases h) _ (hPcnot _) (sf_Tr_fba_fix (t := t) rfl _)
        (sf_Tr_fba_seq (t := t) hP (by intro r n h; cases h) _ (sf_pres_adj hPdiff)
          (sf_Tr_fba_adj (t := t) hP _ hPdiff (sf_Tr_fba_fix (t := t) hfixd _))
          (sf_Tr_fba_adj (t := t) hP _ hPmul (hTmul _)))))

theorem sf_Tr_step5 (k5val : ℕ) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step5 k5val N ctrl y work hw)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch) (step5 k5val N ctrl y work hw)
      (AF.fullBoardAF 1 (step5 k5val N ctrl y work hw)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step5Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step5Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step5Workspace.zExt.active.qubits := sf_S'_notin_work hw.2.2
  have hwk := sf_S'_notin_work hw.2.2
  exact sf_Tr_fba_adj (t := t) hP hws (sf_pres_seq (sf_pres_Hreg hwk) (sf_pres_seq (sf_pres_cmacro _ _ _ _)
      (sf_pres_IQFT _ hQ)))
    (sf_Tr_hcq (t := t) hP work.active (sf_pres_Hreg hwk) ctrl _ hw.step5Workspace hcg hcw hx hz _)

include hw hs4 in
/-- N7: one modular multiplication. -/
theorem sf_Tr_core (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch)
      (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have hd := sf_disjoint_core (c := c) (N := N) (ctrl := ctrl) (flag := flag) hw hs4
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (step1 c N ctrl y work hw) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (step2 N y work hw) := sf_pres_of_write n2 d2
  have P3 : sf_Pres qs (sf_S y work scratch) (step3 N (y.grow 1) scratch flag) :=
    sf_pres_of_write n3 d3
  have P4 : sf_Pres qs (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4) :=
    sf_pres_of_write n4 d4
  exact sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold step1 at h; cases h) hws P1
    (sf_Tr_step1 P t hP hw hcy hcw _)
    (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold step2 at h; cases h) _ P2
      (sf_Tr_step2 P t hP hw _)
      (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold step3 at h; cases h) _ P3
        (sf_Tr_step3 P t _)
        (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold step4 cmpLtNW at h; cases h) _ P4
          (sf_Tr_step4 P t hP hs4 _)
          (sf_Tr_step5 P t hP hw _ hcw hcg _))))

include hw hs4 in
/-- N7: the modular exponentiation. -/
theorem sf_Tr_modExp {a : ℕ} {x : Reg}
    (hcy : ∀ q ∈ x.qubits, q ∉ y.active.qubits) (hcw : ∀ q ∈ x.qubits, q ∉ work.active.qubits)
    (hcg : ∀ q ∈ x.qubits, q ∉ (y.grow 1).active.qubits)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (modExpApproxValid a N x y work scratch flag hw hs4)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch)
      (modExpApproxValid a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (modExpApproxValid a N x y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have key : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∉ y.active.qubits) →
      (∀ q ∈ l, q ∉ work.active.qubits) → (∀ q ∈ l, q ∉ (y.grow 1).active.qubits) →
      ∀ hws : (ofTreeShaved P t).GateWorkspaceOK
        (modExpApproxStepsValid a N y work scratch flag hw hs4 e l),
      sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch)
        (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)
        (AF.fullBoardAF 1 (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)) hws
        (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
    intro l
    induction l with
    | nil => intro e _ _ _ hws; exact sf_Tr_fba_fix (t := t) rfl hws
    | cons q l ih =>
      intro e h1 h2 h3 hws
      exact sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold CmodMulInPlaceCore at h; cases h) hws
        (sf_pres_core hw hs4)
        (sf_Tr_core P t hP hw hs4 (h1 q (List.mem_cons_self ..)) (h2 q (List.mem_cons_self ..))
          (h3 q (List.mem_cons_self ..)) _)
        (ih (e + 1) (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h3 q' (List.mem_cons_of_mem _ hq')) _)
  exact key x.qubits 0 hcy hcw hcg hws

include hw hs4 in
/-- N7: the whole approximate order-finding circuit. -/
theorem sf_Tr_orderFindingApprox {a : ℕ} {x : ExtReg}
    (hl : OrderFindingSpaceLayout x y work scratch flag)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (orderFindingApprox a N x y work scratch flag hw hs4)) :
    sf_Tr qs (ofTreeShaved P t) (sf_S y work scratch)
      (orderFindingApprox a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (orderFindingApprox a N x y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) := by
  have hd := sf_disjoint_orderFindingApprox (a := a) (N := N) hl hw hs4
  have hn := sf_noIdeal_orderFindingApprox (a := a) (N := N) (x := x) (flag := flag) hw hs4
  unfold orderFindingApprox at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (H_reg x.active) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (initY1 y.active) := sf_pres_of_write n2 d2
  have hxo : ∀ q ∈ x.active.qubits, q ∈ x.ownedQubits := fun q hq => List.mem_append_left _ hq
  have hg : ∀ q, q ∈ (y.grow 1).active.qubits → q ∈ y.ownedQubits := by
    intro q hq
    have hqa : q ∈ y.active.qubits ∨ q ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_of_mem_take h')
  have P3 := sf_pres_modExp (qs := qs) (a := a) (x := x.active) hw hs4
  exact sf_Tr_fba_seq (t := t) hP (sf_Hreg_ne_zE _) hws P1
    (sf_Tr_fba_fix (t := t) (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _)
    (sf_Tr_fba_seq (t := t) hP (by intro r n h; unfold initY1 at h; split at h <;> cases h) _ P2
      (sf_Tr_fba_fix (t := t) (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _)
      (sf_Tr_fba_seq (t := t) hP (by
          intro r n h; unfold modExpApproxValid at h
          generalize x.active.qubits = l at h
          cases l <;> simp [modExpApproxStepsValid] at h) _ P3
        (sf_Tr_modExp P t hP hw hs4
          (fun q hq hqy => hl.exponent_data_disjoint (hxo q hq) (List.mem_append_left _ hqy))
          (fun q hq hqw => hl.exponent_work_disjoint (hxo q hq) (List.mem_append_left _ hqw))
          (fun q hq hqg => hl.exponent_data_disjoint (hxo q hq) (hg q hqg)) _)
        (sf_Tr_fba_fix (t := t) rfl _)))

/-- N7: the upstream gate on the AF layout against its `fullBoardAF 1` rewrite. -/
theorem sf_Tr_gate_AF {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    sf_Tr qs (ofTreeShaved P t)
      (sf_S (ReferenceAF.data (ofTreeShaved P t) inst m) (ReferenceAF.work (ofTreeShaved P t) inst m)
        (ReferenceAF.scratch (ofTreeShaved P t) inst m))
      h.gate (h.gateAF 1) hws (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) :=
  sf_Tr_orderFindingApprox P t hP h.modMul h.step4Workspace
    (ReferenceAF.orderFindingSpaceLayout (ofTreeShaved P t) inst m) hws

end circuits

end N7

/-! ## N8: `LoweredShorReady` on the AF layout -/

section N8

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (qs : QSemantics) [RegEncoding qs.Basis]
  (inst : ShorOrderFindingInstance) (m : ℕ)

theorem sf_toNat_zero.{u} {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < regSize r
  · let j : Fin (regSize r) := ⟨i, hi⟩
    have hbit :=
      RegEncoding.bit_eq_testBit_toNat (r := r) (b := RegEncoding.zero (Basis := Basis)) j
    calc
      Nat.testBit (RegEncoding.toNat r (RegEncoding.zero (Basis := Basis))) i
          = RegEncoding.bit (r.get j) (RegEncoding.zero (Basis := Basis)) := by
            simpa [j] using hbit.symm
      _ = false := RegEncoding.bit_zero _
  · have hwidth : regSize r ≤ i := Nat.le_of_not_gt hi
    have hlt : RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) < 2 ^ regSize r := by
      simp
    have hpow : 2 ^ regSize r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hwidth
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow)

theorem sf_freshZero_zero.{u} {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    FreshZero r (RegEncoding.zero (Basis := Basis)) := by
  unfold FreshZero
  exact sf_toNat_zero r

/-- N8: the readiness package of the AF layout, whose circuit is the upstream gate of
`ready_shaved`. -/
theorem sf_loweredShorReady :
    ∃ h : PhaseProductLowerer.LoweredShorReady qs (ofTreeShaved P t) (referencePrecision m) inst.a inst.N
        (ReferenceAF.x (ofTreeShaved P t) inst m) (ReferenceAF.data (ofTreeShaved P t) inst m)
        (ReferenceAF.work (ofTreeShaved P t) inst m) (ReferenceAF.scratch (ofTreeShaved P t) inst m)
        (ReferenceAF.flag (ofTreeShaved P t) inst m) (RegEncoding.zero (Basis := qs.Basis)),
      h.circuit = (ReferenceAF.ready_treeShaved P t 1 inst m).layout.gate := by
  refine ⟨{
    approx := {
      step4_workspace := (ReferenceAF.ready_treeShaved P t 1 inst m).layout.step4Workspace
      exponent_data_disjoint := ReferenceAF.x_data_disjoint _ inst m
      algorithm1_precision := by
        refine ⟨referencePrecision_pos m, referencePrecision_lt_half m, ?_⟩
        have h1 := ReferenceAF.data_width (ofTreeShaved P t) inst m
        have h2 := ReferenceAF.work_width (ofTreeShaved P t) inst m
        simp only [ExtReg.width] at h1 h2
        rw [h1, h2]
        simp [referenceDataWidth, referenceWorkWidth, algorithm1ExtraBits_referencePrecision]
      exponent_zero := sf_toNat_zero _
      data_zero := sf_toNat_zero _
      work_zero := sf_toNat_zero _
      scratch_zero := sf_toNat_zero _
      flag_zero := sf_toNat_zero _ }
    workspace_large_enough :=
      ReferenceAF.shorWorkspaceLargeEnough _ inst m (fun _ _ => rfl)
    workspace_isolated :=
      ⟨ReferenceAF.x_work_disjoint _ inst m, ReferenceAF.x_scratch_disjoint _ inst m,
        ReferenceAF.flag_outside_x _ inst m⟩
    workspace_initially_zero :=
      ⟨sf_freshZero_zero _, sf_freshZero_zero _, sf_freshZero_zero _, sf_freshZero_zero _⟩ }, rfl⟩

end N8

/-! ## N9: success-bound glue, generic in the circuit -/

section N9

/-- N9: any circuit that agrees with the lowered upstream gate on the zero ket meets the declared
bound (the proof of `programOf_success` with the circuit abstracted). -/
theorem sf_success_of_eval_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
    [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance)
    (h : PhaseProductLowerer.LoweredShorReady qs (ofTreeShaved P t) (referencePrecision m) inst.a inst.N
        (ReferenceAF.x (ofTreeShaved P t) inst m) (ReferenceAF.data (ofTreeShaved P t) inst m)
        (ReferenceAF.work (ofTreeShaved P t) inst m) (ReferenceAF.scratch (ofTreeShaved P t) inst m)
        (ReferenceAF.flag (ofTreeShaved P t) inst m) (RegEncoding.zero (Basis := qs.Basis)))
    (hxw : regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active = Nat.log2 (2 * inst.N ^ 2))
    (hyw : regSize (ReferenceAF.data (ofTreeShaved P t) inst m).active = Nat.log2 (2 * inst.N))
    (C : LowGate)
    (hC : LowerGateClass.evalL (qs := qs) C (qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate h.circuit h.workspace)
        (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :
    referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (C := C) (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  classical
  let η : ℝ := referencePrecision m
  have hws := h.workspace
  have hprob_eq :
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (C := C) (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
        (C := (ofTreeShaved P t).lowerGate h.circuit h.workspace)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold probability_of_success MeasureClass.probMeas
    apply Finset.sum_congr rfl
    intro o _
    rw [hC]
  rw [hprob_eq]
  obtain ⟨K, _, hK, hunif⟩ :=
    PhaseProductLowerer.Shor_correct_approx_lowered_uniform (qs := qs) T hT
  have hb0 :=
    hunif inst (ofTreeShaved P t) hP _ _ _ _ _ (RegEncoding.zero (Basis := qs.Basis))
      hxw hyw η h h.workspace
  have hη : 0 ≤ η := (referencePrecision_pos m).le
  have hloss :
      2 * (regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active : ℝ) *
          Real.sqrt (2 * (K * η)) ≤
        2 * (regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active : ℝ) *
          Real.sqrt (2 * (referenceK * η)) := by
    have : K * η ≤ referenceK * η := mul_le_mul_of_nonneg_right hK hη
    gcongr
  have hb := (sub_le_sub_left hloss _).trans hb0
  have hraw :
      referenceRawSuccessProbabilityAt m inst.N ≤
        probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
          (C := (ofTreeShaved P t).lowerGate h.circuit h.workspace)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    have hreg : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) =
        regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active := by
      rw [hxw]; simp
    have hform : referenceRawSuccessProbabilityAt m inst.N =
        κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
          2 * (regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active : ℝ) *
            Real.sqrt (2 * (referenceK * η)) := by
      unfold referenceRawSuccessProbabilityAt referenceApproximationErrorAt
      rw [hreg]
    rw [hform]
    exact hb
  have hprob_nonneg :
      0 ≤ probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
          (C := (ofTreeShaved P t).lowerGate h.circuit h.workspace)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold probability_of_success
    apply Finset.sum_nonneg
    intro o _
    by_cases h' :
        OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
          = ord inst.a inst.N inst.coprime
    · simp [r_found, h', MeasureClass.probMeas]
    · simp [r_found, h']
  rw [referenceSuccessProbabilityAt]
  exact max_le hprob_nonneg (le_trans (min_le_right 1 _) hraw)

end N9

/-! ## N10: thm:coherent -/

theorem sf_thm_coherent (P : ShorLoweringPolicy) (t : ShorLoweringTree) : ReferenceAF.J5TreeCoherentCorrectStmt P t := by
  intro hP qs _ _ _ _ m T hT inst
  obtain ⟨hr, hcirc⟩ := sf_loweredShorReady P t qs inst m
  have hrdy := ReferenceAF.ready_treeShaved P t 1 inst m
  have hclean :=
    PhaseProductLowerer.LoweredShorReady.workspace_clean (qs := qs) (L := ofTreeShaved P t) hP hr
  have hwsG : (ofTreeShaved P t).GateWorkspaceOK hrdy.layout.gate := hcirc ▸ hr.workspace
  have key : ∀ (g : Gate) (e : hr.circuit = g) (hw1 : (ofTreeShaved P t).GateWorkspaceOK g),
      (ofTreeShaved P t).GateWorkspaceCleanState qs g hw1
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    intro g e
    subst e
    intro hw1
    exact hclean
  have hclean' := key _ hcirc hwsG
  have hTr := sf_Tr_gate_AF P t hP hrdy.layout hwsG (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hclean'
  have e1 := PhaseProductLowerer.lowerGate_correctness qs (ofTreeShaved P t) hP
    (hrdy.layout.gateAF 1) hrdy.lowering (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hTr.1
  have e2 := PhaseProductLowerer.lowerGate_correctness qs (ofTreeShaved P t) hP
    hr.circuit hr.workspace (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hclean
  have hxw : regSize (ReferenceAF.x (ofTreeShaved P t) inst m).active = Nat.log2 (2 * inst.N ^ 2) := by
    simpa [ExtReg.width, referenceXWidth] using ReferenceAF.x_width (ofTreeShaved P t) inst m
  have hyw : regSize (ReferenceAF.data (ofTreeShaved P t) inst m).active = Nat.log2 (2 * inst.N) := by
    simpa [ExtReg.width, referenceDataWidth] using ReferenceAF.data_width (ofTreeShaved P t) inst m
  refine sf_success_of_eval_eq P t hP qs m T hT inst hr hxw hyw (ReferenceAF.circuitOf hrdy) ?_
  rw [ReferenceAF.circuitOf, e1, e2, hTr.2, hcirc]

/-! ## N11: measured-program transport for the semiclassical circuit -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

-- G.proofs.lean: N11 + N12 (spliced after sf_thm_coherent; depends on black-box sf_Ag_core, sf_Tr_core, sf_Tr_refl, sf_pres_core, sf_S_facts, sf_initY1_writeSupport, sf_pres_of_write)

/-! ## N11: measured-program transport for the semiclassical circuit -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem sf_MPres_unitary {S : Set ℕ} {U : Gate} (h : sf_Pres qs S U) :
    sf_MPres qs S (MGate.unitary U) := by
  intro ψ hψ r
  exact sf_pres_cl h (hψ r)

theorem sf_MPres_seq {S : Set ℕ} {A B : MGate} (hA : sf_MPres qs S A) (hB : sf_MPres qs S B) :
    sf_MPres qs S (MGate.seq A B) := by
  intro ψ hψ r
  exact hB (A.eval ψ) (hA ψ hψ) r

omit [LowerGateClass qs] [GateSemanticsFacts qs] in
/-- `measProj` on a qubit outside `S` preserves the span of `S`-clean kets. -/
theorem sf_cl_measProj {S : Set ℕ} (c o : ℕ) {φ : qs.State} (hφ : sf_Cl qs S φ) :
    sf_Cl qs S (MeasureClass.measProj (qubitReg c) o φ) := by
  refine sf_cl_map (MeasureClass.measProj (qubitReg c) o) (fun x y => map_add _ x y)
    (fun a x => map_smul _ a x) (fun b hb => ?_) hφ
  rw [Readout.measProj_qubitReg_ket]
  split_ifs <;> first | exact CleanClosure.ket b hb | exact CleanClosure.zero

omit [LowerGateClass qs] in
/-- A reset branch on a qubit outside `S` preserves the span of `S`-clean kets. -/
theorem sf_cl_measureResetBranch {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (b : Bool) {φ : qs.State}
    (hφ : sf_Cl qs S φ) : sf_Cl qs S (measureResetBranch c b φ) := by
  cases b
  · exact sf_cl_measProj c 0 hφ
  · simp only [measureResetBranch, ite_true]
    refine sf_pres_cl (sf_pres_of_write (U := Gate.X c) trivial ?_) (sf_cl_measProj c 1 hφ)
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc

omit [MeasureClass qs] [GateSemanticsFacts qs] in
/-- The `ffPhase` phase gate preserves the span of `S`-clean kets. -/
theorem sf_cl_evalL_phase {S : Set ℕ} (q : ℕ) (θ : Angle) {φ : qs.State} (hφ : sf_Cl qs S φ) :
    sf_Cl qs S (LowerGateClass.evalL (LowGate.Phase q θ) φ) := by
  refine sf_cl_map (LowerGateClass.evalL (LowGate.Phase q θ))
    (fun x y => LowerGateClass.evalL_add _ x y) (fun a x => LowerGateClass.evalL_smul _ a x)
    (fun b hb => ?_) hφ
  rw [Readout.evalL_Phase_ket_diag]
  exact CleanClosure.smul _ (CleanClosure.ket b hb)

theorem sf_MPres_measureReset {S : Set ℕ} {c : ℕ} (hc : c ∉ S) :
    sf_MPres qs S (MGate.measureReset c) := by
  intro ψ hψ r
  show sf_Cl qs S (if h : r = [] then 0 else measureResetBranch c (r.getLast h) (ψ r.dropLast))
  split
  · exact CleanClosure.zero
  · exact sf_cl_measureResetBranch hc _ (hψ _)

theorem sf_MPres_ffPhase {S : Set ℕ} {q j : ℕ} :
    sf_MPres qs S (MGate.ffPhase q j) := by
  intro ψ hψ r
  exact sf_cl_evalL_phase q _ (hψ r)

/-- The semiclassical control is outside the macro extension bits. -/
theorem sf_c_not_mem_S {c : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hl : SemiclassicalLayout c y work scratch flag) : c ∉ sf_S y work scratch := by
  intro h
  simp only [sf_S, Set.mem_ofPred_eq, Reg.drop] at h
  rcases h with h | h | h
  · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_drop h))
  · exact hl.c_not_mem_work (List.mem_append_right _ h)
  · exact hl.c_not_mem_scratch (List.mem_append_right _ h)

omit [LowerGateClass qs] [MeasureClass qs] in
/-- `initY1` on the data register preserves the macro extension bits. -/
theorem sf_pres_initY1 {N : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    sf_Pres qs (sf_S y work scratch) (initY1 y.active) := by
  refine sf_pres_of_write ?_ ?_
  · simp only [initY1]
    split <;> trivial
  · rw [Set.disjoint_left]
    intro q hS hq
    exact (sf_S_facts hw hs4 hS).1 (sf_initY1_writeSupport _ hq)

/-- The rounds preserve `S`-cleanliness when every multiplier does and `c ∉ S`. -/
theorem sf_MPres_readoutRounds {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate)
    (hU : ∀ j, sf_Pres qs S (U j)) (m : ℕ) : sf_MPres qs S (readoutRounds U c m) := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MPres_unitary (sf_pres_of_write (U := Gate.id) trivial (by simp [Gate.sf_writeSupport]))
  | succ k ih =>
    exact sf_MPres_seq ih (sf_MPres_seq (sf_MPres_unitary hH) (sf_MPres_seq
      (sf_MPres_unitary (hU k)) (sf_MPres_seq sf_MPres_ffPhase
        (sf_MPres_seq (sf_MPres_unitary hH) (sf_MPres_measureReset hc)))))

/-- N11: the semiclassical circuit preserves `S`-cleanliness (the control lies outside `S`). -/
theorem sf_MPres_orderFindingSemiclassical {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag) :
    sf_MPres qs (sf_S y work scratch) (orderFindingSemiclassical a N c m y work scratch flag hw hs4) := by
  refine sf_MPres_seq (sf_MPres_unitary (sf_pres_initY1 hw hs4))
    (sf_MPres_readoutRounds (sf_c_not_mem_S hl) _ (fun j => ?_) m)
  exact sf_pres_core hw hs4

theorem sf_MAg_unitary {S : Set ℕ} {U U' : Gate} (h : sf_Ag qs S U U') :
    sf_MAg qs S (MGate.unitary U) (MGate.unitary U') := by
  intro ψ hψ
  funext r
  exact h _ (hψ r)

theorem sf_MAg_seq {S : Set ℕ} {A A' B B' : MGate} (hA : sf_MPres qs S A)
    (h1 : sf_MAg qs S A A') (h2 : sf_MAg qs S B B') :
    sf_MAg qs S (MGate.seq A B) (MGate.seq A' B') := by
  intro ψ hψ
  show B'.eval (A'.eval ψ) = B.eval (A.eval ψ)
  rw [h1 ψ hψ, h2 _ (hA ψ hψ)]

/-- Branchwise agreement is reflexive. -/
theorem sf_MAg_refl (S : Set ℕ) (G : MGate) : sf_MAg qs S G G := fun _ _ => rfl

theorem sf_fullBoardAF_initY1 (r : Reg) : AF.fullBoardAF 1 (initY1 r) = initY1 r := by
  unfold initY1
  split <;> rfl

/-- The rounds, rewritten by `fullBoardAF 1` on every unitary part, agree with the original. -/
theorem sf_MAg_readoutRounds {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate)
    (hU : ∀ j, sf_Pres qs S (U j)) (hAg : ∀ j, sf_Ag qs S (U j) (AF.fullBoardAF 1 (U j))) (m : ℕ) :
    sf_MAg qs S (readoutRounds U c m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m)) := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MAg_unitary (sf_Ag_refl S Gate.id)
  | succ k ih =>
    exact sf_MAg_seq (sf_MPres_readoutRounds hc U hU k) ih
      (sf_MAg_seq (sf_MPres_unitary hH) (sf_MAg_unitary (sf_Ag_refl S (Gate.H c)))
        (sf_MAg_seq (sf_MPres_unitary (hU k)) (sf_MAg_unitary (hAg k))
          (sf_MAg_seq sf_MPres_ffPhase (sf_MAg_refl S _)
            (sf_MAg_seq (sf_MPres_unitary hH) (sf_MAg_unitary (sf_Ag_refl S (Gate.H c)))
              (sf_MAg_refl S _)))))

/-- N11: `mapUnitary (fullBoardAF 1)` agrees with the semiclassical circuit on `S`-clean branches. -/
theorem sf_MAg_orderFindingSemiclassical {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag) :
    sf_MAg qs (sf_S y work scratch) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) := by
  have hcy : c ∉ y.active.qubits := fun h => hl.c_not_mem_data (List.mem_append_left _ h)
  have hcw : c ∉ work.active.qubits := fun h => hl.c_not_mem_work (List.mem_append_left _ h)
  have hcg : c ∉ (y.grow 1).active.qubits := by
    intro hq
    have hqa : c ∈ y.active.qubits ∨ c ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact hcy h'
    · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_take h'))
  refine sf_MAg_seq (sf_MPres_unitary (sf_pres_initY1 hw hs4)) ?_
    (sf_MAg_readoutRounds (sf_c_not_mem_S hl) _ (fun j => sf_pres_core hw hs4)
      (fun j => sf_Ag_core hw hs4 hcy hcw hcg) m)
  show sf_MAg qs _ _ (MGate.unitary (AF.fullBoardAF 1 (initY1 y.active)))
  rw [sf_fullBoardAF_initY1]
  exact sf_MAg_refl _ _

omit [MeasureClass qs] in
theorem sf_Tr_of_eq (L : PhaseProductLowerer) (S : Set ℕ) {G G' : Gate} (e : G' = G)
    (hws : L.GateWorkspaceOK G) (hws' : L.GateWorkspaceOK G') : sf_Tr qs L S G G' hws hws' := by
  subst e
  exact sf_Tr_refl L S _ hws

theorem sf_MTr_unitary {L : PhaseProductLowerer} {S : Set ℕ} {U U' : Gate}
    (hws : L.GateWorkspaceOK U) (hws' : L.GateWorkspaceOK U') (h : sf_Tr qs L S U U' hws hws') :
    sf_MTr qs L S (MGate.unitary U) (MGate.unitary U') hws hws' := by
  intro ψ hψ hc
  refine ⟨fun r => (h _ (hψ r) (hc r)).1, ?_⟩
  funext r
  exact (h _ (hψ r) (hc r)).2

theorem sf_MTr_seq {L : PhaseProductLowerer} (hP : L.policy.Admissible) {S : Set ℕ}
    {A A' B B' : MGate} (hws : MWorkspaceOK L (MGate.seq A B)) (hws' : MWorkspaceOK L (MGate.seq A' B'))
    (hA : sf_MPres qs S A)
    (h1 : sf_MTr qs L S A A' hws.1 hws'.1) (h2 : sf_MTr qs L S B B' hws.2 hws'.2) :
    sf_MTr qs L S (MGate.seq A B) (MGate.seq A' B') hws hws' := by
  intro ψ hψ hc
  obtain ⟨c1, e1⟩ := h1 ψ hψ hc.1
  have lm1 : (lowerM L A' hws'.1).eval ψ = (lowerM L A hws.1).eval ψ := by
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ c1, PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1, e1]
  have hψ2 : ∀ r, sf_Cl qs S ((lowerM L A hws.1).eval ψ r) := by
    intro r
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1]
    exact hA ψ hψ r
  obtain ⟨c2, e2⟩ := h2 _ hψ2 hc.2
  refine ⟨⟨c1, ?_⟩, ?_⟩
  · show MWorkspaceCleanState qs L B' hws'.2 ((lowerM L A' hws'.1).eval ψ)
    rw [lm1]; exact c2
  · show B'.eval (A'.eval ψ) = B.eval (A.eval ψ)
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1] at e2
    rw [e1]; exact e2

theorem sf_MTr_measureReset {L : PhaseProductLowerer} {S : Set ℕ} (c : ℕ)
    (hws hws' : MWorkspaceOK L (MGate.measureReset c)) :
    sf_MTr qs L S (MGate.measureReset c) (MGate.measureReset c) hws hws' :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem sf_MTr_ffPhase {L : PhaseProductLowerer} {S : Set ℕ} (c j : ℕ)
    (hws hws' : MWorkspaceOK L (MGate.ffPhase c j)) :
    sf_MTr qs L S (MGate.ffPhase c j) (MGate.ffPhase c j) hws hws' :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem sf_MTr_readoutRounds {L : PhaseProductLowerer} (hP : L.policy.Admissible) {S : Set ℕ}
    {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate) (hU : ∀ j, sf_Pres qs S (U j))
    (hT : ∀ j (h1 : L.GateWorkspaceOK (U j)) (h2 : L.GateWorkspaceOK (AF.fullBoardAF 1 (U j))),
      sf_Tr qs L S (U j) (AF.fullBoardAF 1 (U j)) h1 h2) (m : ℕ)
    (hws : MWorkspaceOK L (readoutRounds U c m))
    (hws' : MWorkspaceOK L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m))) :
    sf_MTr qs L S (readoutRounds U c m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m)) hws hws' := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MTr_unitary hws hws' (sf_Tr_refl L S Gate.id hws)
  | succ k ih =>
    refine sf_MTr_seq hP hws hws' (sf_MPres_readoutRounds hc U hU k) (ih hws.1 hws'.1) ?_
    refine sf_MTr_seq hP _ _ (sf_MPres_unitary hH) (sf_MTr_unitary _ _ (sf_Tr_refl L S _ _)) ?_
    refine sf_MTr_seq hP _ _ (sf_MPres_unitary (hU k)) (sf_MTr_unitary _ _ (hT k _ _)) ?_
    refine sf_MTr_seq hP _ _ sf_MPres_ffPhase (sf_MTr_ffPhase _ _ _ _) ?_
    exact sf_MTr_seq hP _ _ (sf_MPres_unitary hH) (sf_MTr_unitary _ _ (sf_Tr_refl L S _ _))
      (sf_MTr_measureReset _ _ _)

/-- N11: the semiclassical circuit, general layout. -/
theorem sf_MTr_orderFindingSemiclassical (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag)
    (hws : MWorkspaceOK (ofTreeShaved P t) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))) :
    sf_MTr qs (ofTreeShaved P t) (sf_S y work scratch)
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws hws' := by
  have hcy : c ∉ y.active.qubits := fun h => hl.c_not_mem_data (List.mem_append_left _ h)
  have hcw : c ∉ work.active.qubits := fun h => hl.c_not_mem_work (List.mem_append_left _ h)
  have hcg : c ∉ (y.grow 1).active.qubits := by
    intro hq
    have hqa : c ∈ y.active.qubits ∨ c ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact hcy h'
    · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_take h'))
  refine sf_MTr_seq hP hws hws' (sf_MPres_unitary (sf_pres_initY1 hw hs4)) ?_
    (sf_MTr_readoutRounds hP (sf_c_not_mem_S hl) _ (fun j => sf_pres_core hw hs4)
      (fun j h1 h2 => sf_Tr_core P t hP hw hs4 hcy hcw hcg h1) m _ _)
  exact sf_MTr_unitary _ _ (sf_Tr_of_eq _ _ (sf_fullBoardAF_initY1 _) _ _)

/-- N11: measured-program workspace transport for the J5 semiclassical gate. -/
theorem sf_MTr_j5 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (m : ℕ) :
    sf_MTr qs (ofTreeShaved P t)
      (sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch)
      (ReferenceAF.j5TreeSemiclassicalGate P t inst m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5TreeSemiclassicalGate P t inst m))
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _)
      (ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _
        (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
        (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _)) := by
  exact sf_MTr_orderFindingSemiclassical P t hP
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalLayout (ofTreeShaved P t) inst m) _ _

/-- N11: the J5 semiclassical circuit acts as the upstream semiclassical gate from the zero ket. -/
theorem sf_semiclassical_transport (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    (ReferenceAF.j5TreeSemiclassical P t inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (ReferenceAF.j5TreeSemiclassicalGate P t inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  let L := ofTreeShaved P t
  let hsetup := (PhaseProductLowerer.Reference.referenceApproxSetup (qs := qs) L inst m).toSemiclassicalShorSetup
    (PhaseProductLowerer.Reference.referenceX_pos L inst m)
  have hinit : ∀ r, sf_Cl qs (sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hWCS := PhaseProductLowerer.semiclassical_clean (qs := qs) (L := L) hP inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m _)
    (PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m) _
    (Readout.SemiclassicalWorkspaceCleanInput.of_shor
      (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m))
    hsetup.clean_input.2.2.2.2.2.1
  obtain ⟨hW', hE⟩ := sf_MTr_j5 (qs := qs) P t hP inst m _ hinit hWCS
  show (PhaseProductLowerer.lowerM L _ _).eval _ = _
  rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hW', hE]

end N11

/-! ## N12: thm:semiclassical -/

end N11

/-! ## N12: thm:semiclassical -/

theorem sf_thm_semiclassical (P : ShorLoweringPolicy) (t : ShorLoweringTree) : ReferenceAF.J5TreeSemiclassicalCorrectStmt P t := by
  intro hP qs _ _ _ _ m T hT inst
  have htr := sf_semiclassical_transport (qs := qs) P t hP inst m
  have hraw := PhaseProductLowerer.Reference.referenceSemiclassical_raw_success (qs := qs)
    (ofTreeShaved P t) m T hT inst
  have hnn := PhaseProductLowerer.Reference.probability_of_success_M_nonneg (qs := qs) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
    (ord inst.a inst.N inst.coprime)
    (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
    ((ReferenceAF.j5TreeSemiclassicalGate P t inst m).eval
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))
  rw [htr, referenceSuccessProbabilityAt]
  exact max_le hnn ((min_le_right _ _).trans hraw)

/-! ## N13: lem:nv (proved) -/

theorem sf_lem_nv :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      PolicySubmission.Policies.AfPp2048.policy.policy.negation = .oneQubit :=
  ⟨PolicySubmission.Policies.AfPp2048.admissible,
    PolicySubmission.Policies.AfPp2048.negation_default⟩

end AFP12T
end Shor

namespace Shor
namespace PhaseProductLowerer
namespace ReferenceAF

theorem j5Tree_agree (P : ShorLoweringPolicy) (t : ShorLoweringTree) : J5TreeAgreeStmt P t := AFP12T.sf_thm_agree P t

theorem j5Tree_coherent_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) : J5TreeCoherentCorrectStmt P t :=
  AFP12T.sf_thm_coherent P t

theorem j5Tree_semiclassical_correct (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5TreeSemiclassicalCorrectStmt P t :=
  AFP12T.sf_thm_semiclassical P t

end ReferenceAF
end PhaseProductLowerer
end Shor
