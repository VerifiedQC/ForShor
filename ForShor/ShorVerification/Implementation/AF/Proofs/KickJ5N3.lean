import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5NodesHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag
import ForShor.ShorVerification.Submission.CorrectSemiclassicalEmit

/-!
# J5 kick certificate nodes: the semiclassical norms, the success probabilities, the measured combinators
(package P-AF16n3, promoted; `sf_runs/P-AF16n3/run1/lean/Final_next.lean`, the run's last state, stream cut)

`sf_n3_semi_l2_one : sf16r2_semi_l2_one_Stmt`, `sf_n3_coh_cat_inv : sf16r2_coh_cat_inv_Stmt`,
`sf_n3_semi_printed_success : sf16r2_semi_printed_success_Stmt`, and the measured-transport combinators
`sf_n3_MKTrAs_*`, `sf_n3_MKTrA_seq_of_noMeas` (`MKTrA_seq` for measurement-free blocks). Run declarations verbatim;
no `sorry`.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

theorem sf_n3_MLowGate_eval_sub {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (g : MLowGate) (ψ φ : MState qs) :
    g.eval (ψ - φ) = g.eval ψ - g.eval φ := by
  have h : ψ - φ = ψ + (-1 : ℂ) • φ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, Readout.MLowGate.eval_add, Readout.MLowGate.eval_smul, neg_one_smul, sub_eq_add_neg]

theorem sf_n3_l2_MLowGate_eval {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {L : PhaseProductLowerer} (hP : L.policy.Admissible)
    (g : MLowGate) (ψ : MState qs) (n : ℕ) :
    Readout.l2 (n + g.measureCount) (g.eval ψ) = Readout.l2 n ψ := by
  induction g generalizing ψ n with
  | unitary u =>
    exact Readout.l2_eq_of_branch_eq n _ _ (fun r _ => sf_N1_norm u (ψ r))
  | seq a b iha ihb =>
    have h1 := ihb (a.eval ψ) (n + a.measureCount)
    rw [iha ψ n] at h1
    rw [← h1, MLowGate.measureCount, ← add_assoc]
    rfl
  | measureReset q =>
    have h : (MLowGate.measureReset q).eval ψ = (MGate.measureReset q).eval ψ := by
      funext r
      show (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast)) =
        (if h : r = [] then 0 else measureResetBranch q (r.getLast h) (ψ r.dropLast))
      split
      · rfl
      · exact measureResetBranchL_eq hP _ _ _
    rw [h]
    exact Readout.l2_measureReset q n ψ
  | ffPhase q j =>
    exact Readout.l2_eq_of_branch_eq n _ _ (fun r _ => norm_evalL_phase q _ (ψ r))

theorem sf_n3_measureCount_lowerMK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) g) :
    (lowerMK P t (ofPolicyShaved P) k rho cls g hws).measureCount = g.numMeas := by
  induction g with
  | unitary u => rfl
  | seq a b iha ihb =>
    exact congrArg₂ (· + ·) (iha hws.1) (ihb hws.2)
  | measureReset q => rfl
  | ffPhase q j => rfl

theorem sf_n3_measureCount_mapUnitary_aux (L : PhaseProductLowerer) (f : Gate → Gate) (g : MGate)
    (hws' : MWorkspaceOK L (ReferenceAF.mapUnitary f g)) :
    (L.lowerM (ReferenceAF.mapUnitary f g) hws').measureCount = g.numMeas := by
  induction g with
  | unitary u => rfl
  | seq a b iha ihb =>
    exact congrArg₂ (· + ·) (iha hws'.1) (ihb hws'.2)
  | measureReset q => rfl
  | ffPhase q j => rfl

theorem sf_n3_measureCount_lowerM_mapUnitary (P : ShorLoweringPolicy) (g : MGate)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g)) :
    ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g) hws').measureCount = g.numMeas :=
  sf_n3_measureCount_mapUnitary_aux _ _ g hws'

theorem sf_n3_runState_norm_one {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) :
    ‖runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))‖ = 1 := by
  have hfit : LayoutFits (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl qs (sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay)
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5SemiclassicalRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  rw [hrun]
  change ‖sf16r2_Att qs (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay
    (qs.ket (RegEncoding.zero (Basis := qs.Basis)))‖ = 1
  rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
  exact ket_norm_one qs _

theorem sf_n3_j5SemiclassicalGate_numMeas (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (ReferenceAF.j5SemiclassicalGate P inst m).numMeas =
      regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active := by
  unfold ReferenceAF.j5SemiclassicalGate
  exact Readout.numMeas_orderFindingSemiclassical _ _ _ _ _ _ _ _ _ _

theorem sf_n3_semi_l2_one : sf16r2_semi_l2_one_Stmt := by
  intro qs _ _ _ _ P hP σ p hσ inst m hK
  have hn := sf_n3_runState_norm_one (qs := qs) P σ p hσ inst m hK
  have hm := sf_n3_j5SemiclassicalGate_numMeas P inst m
  have hP' : (ofPolicyShaved P).policy.Admissible := hP
  constructor
  · have h := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (j5SemiclassicalK P σ p inst m)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (j5SemiclassicalK P σ p inst m).measureCount =
        regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active := by
      rw [← hm]
      exact sf_n3_measureCount_lowerMK _ _ _ _ _ _ _
    rw [hc] at h
    exact h
  · have h := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (ReferenceAF.j5Semiclassical P inst m)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (ReferenceAF.j5Semiclassical P inst m).measureCount =
        regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active := by
      rw [← hm]
      exact sf_n3_measureCount_lowerM_mapUnitary _ _ _
    rw [hc] at h
    exact h

theorem sf_n3_measProj_commX {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {r : Reg} {q : ℕ} (h : q ∉ r.qubits) (o : ℕ) (ψ : qs.State) :
    MeasureClass.measProj r o (LowerGateClass.evalL (LowGate.X q) ψ)
      = LowerGateClass.evalL (LowGate.X q) (MeasureClass.measProj r o ψ) := by
  have := Readout.linearMap_ext_ket ((MeasureClass.measProj r o).toLinearMap.comp (Readout.lowL (LowGate.X q)))
    ((Readout.lowL (LowGate.X q)).comp (MeasureClass.measProj r o).toLinearMap) (fun b => by
      simp only [LinearMap.comp_apply, Readout.lowL_apply, ContinuousLinearMap.coe_coe]
      rw [Readout.evalL_X_ket_flipBit, MeasureClass.measProj_ket, MeasureClass.measProj_ket,
        Readout.toNat_flipBit h]
      split_ifs
      · rw [Readout.evalL_X_ket_flipBit]
      · rw [MGate.lowGate_evalL_zero_state]) ψ
  simpa using this

theorem sf_n3_measProj_xStr_aux {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (r : Reg) (o : ℕ) (qf : ℕ → ℕ) (l : List ℕ)
    (hl : ∀ i ∈ l, qf i ∉ r.qubits) (ψ : qs.State) :
    MeasureClass.measProj r o (LowerGateClass.evalL (qs := qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id) ψ) =
      LowerGateClass.evalL (qs := qs) (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id)
        (MeasureClass.measProj r o ψ) := by
  induction l generalizing ψ with
  | nil => simp [LowerGateClass.evalL_id]
  | cons i l ih =>
    rw [List.foldr_cons, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      sf_n3_measProj_commX (hl i (List.mem_cons_self ..)) o ψ]

theorem sf_n3_measProj_Att {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (f : Form) (p : KParams) (lay : KLayout) (r : Reg) (o : ℕ)
    (hq : ∀ q ∈ lay.cat.qubits, q ∉ r.qubits) (ψ : qs.State) :
    MeasureClass.measProj r o (sf16r2_Att qs f p lay ψ) =
      sf16r2_Att qs f p lay (MeasureClass.measProj r o ψ) := by
  have hx : ∀ k ψ', MeasureClass.measProj r o (sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k) ψ') =
      sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k) (MeasureClass.measProj r o ψ') := by
    intro k ψ'
    show MeasureClass.measProj r o (LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) ψ') =
      LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) (MeasureClass.measProj r o ψ')
    unfold sf16r2_xStr
    apply sf_n3_measProj_xStr_aux
    intro i hi he
    simp only [List.mem_filter, List.mem_range] at hi
    apply hq _ _ he
    rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hi.1)]
    exact List.getElem_mem _
  cases f with
  | b3 => rfl
  | b2r m =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]
  | b2u =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]

/-- The printed circuit from the zero ket is catalyst-clean. -/
theorem sf_n3_printed_cat_clean {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    AFP12.sf_Cl qs (sf16r2_catSet (j5CoherentRun P σ p inst m).lay)
      (LowerGateClass.evalL (qs := qs) (sf_printed P h.gate hws) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hcs := sf16r2_coh_start_proof (qs := qs) P hP inst m h hws
  have hTr := AFP12.sf_Tr_gate_AF (qs := qs) P hP h hws (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hcs
  have e1 := PhaseProductLowerer.lowerGate_correctness qs (ofPolicyShaved P) hP
    (AF.fullBoardAF 1 h.gate) (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws)
    (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hTr.1
  have e : LowerGateClass.evalL (qs := qs) (sf_printed P h.gate hws) (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
      = qs.eval h.gate (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold sf_printed
    rw [e1]; exact hTr.2
  rw [e]
  have hno := AFP12.sf_noIdeal_orderFindingApprox (a := inst.a) (N := inst.N) (x := ReferenceAF.x (ofPolicyShaved P) inst m)
    (y := ReferenceAF.data (ofPolicyShaved P) inst m) (work := ReferenceAF.work (ofPolicyShaved P) inst m)
    (scratch := ReferenceAF.scratch (ofPolicyShaved P) inst m) (flag := ReferenceAF.flag (ofPolicyShaved P) inst m)
    h.modMul h.step4Workspace
  have hsub := sf16r2_writeSupport_subset _ hno
  have hdisj : _root_.Disjoint (sf16r2_catSet (j5CoherentRun P σ p inst m).lay) h.gate.sf_writeSupport := by
    rw [Set.disjoint_left]
    intro q hq hw
    have h1 := (sf_N7_layout_AF P σ p inst m h).1 q (hsub hw)
    have h2 := (sf_N7_layout_AF P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  exact AFP12.sf_pres_cl (AFP12.sf_pres_of_write hno hdisj)
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q))

/-- C5. -/
theorem sf_n3_coh_cat_inv : sf16r2_coh_cat_inv_Stmt := by
  intro qs _ _ _ _ P hP σ p hσ inst m T h hws
  have hfit : LayoutFits (sf_catForm σ) p (j5CoherentRun P σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5CoherentRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hfoot : ∀ q ∈ (j5CoherentRun P σ p inst m).lay.cat.qubits, q ∉ h.gate.qubitSupport := by
    intro q hq hq'
    have h1 := (sf_N7_layout_AF P σ p inst m h).1 q hq'
    have h2 := (sf_N7_layout_AF P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  have hxcat : ∀ q ∈ (j5CoherentRun P σ p inst m).lay.cat.qubits,
      q ∉ (ReferenceAF.x (ofPolicyShaved P) inst m).active.qubits := by
    intro q hq hq'
    have h1 := sf_layoutTop_gt (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) q
      (Or.inl (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hq'))
    have h2 := (sf_N7_layout_AF P σ p inst m h).2.1 q (List.mem_append_left _ hq)
    omega
  have hcl := sf_n3_printed_cat_clean (qs := qs) P hP σ p inst m h hws
  unfold probability_of_success
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  unfold MeasureClass.probMeas
  rw [hrun, sf16r2_printed_comm P _ h.gate hws hfoot]
  have hcl2 : AFP12.sf_Cl qs (sf16r2_catSet (j5CoherentRun P σ p inst m).lay)
      (MeasureClass.measProj (ReferenceAF.x (ofPolicyShaved P) inst m).active o
        (LowerGateClass.evalL (qs := qs) (sf_printed P h.gate hws)
          (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
    refine AFP12.sf_cl_map (MeasureClass.measProj (ReferenceAF.x (ofPolicyShaved P) inst m).active o)
      (fun x y => map_add _ x y) (fun a x => map_smul _ a x) (fun b hb => ?_) hcl
    rw [MeasureClass.measProj_ket]
    split_ifs
    · exact CleanClosure.ket b hb
    · exact CleanClosure.zero
  change ‖MeasureClass.measProj (ReferenceAF.x (ofPolicyShaved P) inst m).active o
      (sf16r2_Att qs (sf_catForm σ) p (j5CoherentRun P σ p inst m).lay _)‖ ^ 2 = _
  rw [sf_n3_measProj_Att _ _ _ _ _ hxcat, sf16r2_Att_norm _ _ _ hfit _ hcl2]

theorem sf_n3_MPres_semiclassical {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (S : Set ℕ) (hS : ∀ q ∈ S, q ∉ semiclassicalQubits c y work scratch flag) :
    AFP12.sf_MPres qs S (orderFindingSemiclassical a N c m y work scratch flag hw hs4) := by
  have hc : c ∉ S := fun h => hS c h (Or.inl rfl)
  refine AFP12.sf_MPres_seq (AFP12.sf_MPres_unitary ?_)
    (AFP12.sf_MPres_readoutRounds hc _ (fun j => ?_) m)
  · refine AFP12.sf_pres_of_write ?_ ?_
    · simp only [initY1]
      split <;> trivial
    · rw [Set.disjoint_left]
      intro q hq hq'
      have h1 := AFP12.sf_initY1_writeSupport _ hq'
      exact hS q hq (Or.inr (Or.inl (List.mem_append_left _ h1)))
  · refine AFP12.sf_pres_of_write (Readout.cmodMul_noIdeal hw hs4) ?_
    rw [Set.disjoint_left]
    intro q hq hq'
    exact hS q hq (Readout.cmodMul_qubitSupport _ N hw hs4
      (sf16r2_writeSupport_subset _ (Readout.cmodMul_noIdeal hw hs4) hq'))

theorem sf_n3_semi_cat_clean {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) :
    ∀ r, AFP12.sf_Cl qs (sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay)
      ((ReferenceAF.j5SemiclassicalGate P inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) r) := by
  have hge : ∀ q ∈ sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q := by
    intro q hq
    exact sf_N7_layout_semiclassical P σ p inst m Gate.id (fun q hq => by simp [Gate.qubitSupport] at hq) q
      (List.mem_append_left _ hq)
  have hinit : ∀ r, AFP12.sf_Cl qs (sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hS : ∀ q ∈ sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay,
      q ∉ semiclassicalQubits
        (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).flag := by
    intro q hq h
    have h1 := hge q hq
    have h2 : q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
      refine sf_layoutTop_gt _ q ?_
      rcases h with h | h | h | h | h
      · left
        have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
        subst h
        exact List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self ..)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    omega
  intro r
  exact sf_n3_MPres_semiclassical (qs := qs) _ _ _ hS _ hinit r

theorem sf_n3_semi_printed_success : sf16r2_semi_printed_success_Stmt := by
  intro qs _ _ _ _ P hP σ p hσ m T hT inst hK
  have hfit : LayoutFits (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_Att qs (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_Att qs (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hsupp : ∀ q ∈ (j5SemiclassicalRun P σ p inst m).lay.cat.qubits,
      q ∉ (ReferenceAF.j5Semiclassical P inst m).lowSupport := by
    intro q hq hq'
    have h1 := sf16r2_semiclassical_support P inst m q hq'
    have h2 := sf_N7_layout_semiclassical P σ p inst m Gate.id
      (fun q hq => by simp [Gate.qubitSupport] at hq) q (List.mem_append_left _ hq)
    omega
  have hcomm := sf16r2_Att_comm_M_proof (qs := qs) (sf_catForm σ) p
    (j5SemiclassicalRun P σ p inst m).lay (ReferenceAF.j5Semiclassical P inst m) hsupp
    (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))
  have htr := AFP12.sf_semiclassical_transport (qs := qs) P hP inst m
  have hcl := sf_n3_semi_cat_clean (qs := qs) P hP σ p hσ inst m hK
  have hprob : ∀ rec, recordProb
      ((ReferenceAF.j5Semiclassical P inst m).eval
        (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) rec =
      recordProb ((ReferenceAF.j5Semiclassical P inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) rec := by
    intro rec
    rw [hinit, hcomm]
    unfold recordProb
    rw [sf16r2_Att_norm _ _ _ hfit _ (by rw [htr]; exact hcl rec)]
  rw [Readout.probability_of_success_M_congr _ _ _ _ _ hprob]
  exact AFP12.sf_thm_semiclassical P hP qs m T hT inst

noncomputable def sf_n3_MKTrAs (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) (T : Set ℕ)
    (g : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) g)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g)) (b : ℝ) : Prop :=
  ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r)) →
    MWorkspaceCleanState qs (ofPolicyShaved P) g hws ψ → ∀ n : ℕ,
      Readout.l2 (n + g.numMeas)
          ((lowerMK P t (ofPolicyShaved P) k rho cls g hws).eval (fun r => sf16r2_AttK qs k (ψ r)) -
            ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g) hws').eval
              (fun r => sf16r2_AttK qs k (ψ r))) ≤ b * Readout.l2 n ψ


theorem sf_n3_l2_MLowGate_eval_noMeas {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (g : MLowGate) (hg : g.measureCount = 0) (ψ : MState qs) (n : ℕ) :
    Readout.l2 (n + g.measureCount) (g.eval ψ) = Readout.l2 n ψ := by
  induction g generalizing ψ n with
  | unitary u =>
    exact Readout.l2_eq_of_branch_eq n _ _ (fun r _ => sf_N1_norm u (ψ r))
  | seq a b iha ihb =>
    simp only [MLowGate.measureCount, Nat.add_eq_zero_iff] at hg
    have h1 := ihb hg.2 (a.eval ψ) (n + a.measureCount)
    rw [iha hg.1 ψ n] at h1
    rw [← h1, MLowGate.measureCount, ← add_assoc]
    rfl
  | measureReset q => simp [MLowGate.measureCount] at hg
  | ffPhase q j =>
    exact Readout.l2_eq_of_branch_eq n _ _ (fun r _ => norm_evalL_phase q _ (ψ r))

theorem sf_n3_MKTrAs_seq_core {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (hKb : ∀ (ψ : MState qs) (n : ℕ),
      Readout.l2 (n + b.numMeas) ((lowerMK P t (ofPolicyShaved P) k rho cls b hws.2).eval ψ) = Readout.l2 n ψ)
    (hPa : ∀ (ψ : MState qs) (n : ℕ),
      Readout.l2 (n + a.numMeas)
        (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ) = Readout.l2 n ψ)
    (_ha : sf_n3_MKTrAs qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf_n3_MKTrAs qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofPolicyShaved P) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofPolicyShaved P) b hws.2
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))) :
    sf_n3_MKTrAs qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb) := by
  intro ψ hcl hwcs n
  have hwa : MWorkspaceCleanState qs (ofPolicyShaved P) a hws.1 ψ := hwcs.1
  obtain ⟨hcl2, hwb⟩ := _hT2 ψ hcl hwcs
  set Ka := lowerMK P t (ofPolicyShaved P) k rho cls a hws.1 with hKa
  set Kb := lowerMK P t (ofPolicyShaved P) k rho cls b hws.2 with hKb'
  set Pa := (ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa' with hPa'
  set Pb := (ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b) hwb' with hPb'
  set x : MState qs := fun r => sf16r2_AttK qs k (ψ r) with hx
  have hcomm : Pa.eval x = fun r => sf16r2_AttK qs k (Pa.eval ψ r) :=
    sf16r2_Att_comm_M_proof (sf_catForm k.σ) k.p k.lay Pa _hfoot ψ
  have hgoal : (lowerMK P t (ofPolicyShaved P) k rho cls (MGate.seq a b) hws).eval x -
      ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)) hws').eval x =
      Kb.eval (Ka.eval x - Pa.eval x) + (Kb.eval (Pa.eval x) - Pb.eval (Pa.eval x)) := by
    show Kb.eval (Ka.eval x) - Pb.eval (Pa.eval x) = _
    rw [sf_n3_MLowGate_eval_sub]
    abel
  have hn : n + (MGate.seq a b).numMeas = (n + a.numMeas) + b.numMeas := by
    show n + (a.numMeas + b.numMeas) = _
    rw [add_assoc]
  show Readout.l2 (n + (MGate.seq a b).numMeas) (_ - _) ≤ _
  rw [hgoal, hn]
  refine (Readout.l2_add_le _ _ _).trans ?_
  have e1 : Readout.l2 (n + a.numMeas + b.numMeas) (Kb.eval (Ka.eval x - Pa.eval x)) ≤ ba * Readout.l2 n ψ := by
    rw [hKb _ _]
    exact _ha ψ hcl hwa n
  have e2 : Readout.l2 (n + a.numMeas + b.numMeas) (Kb.eval (Pa.eval x) - Pb.eval (Pa.eval x)) ≤
      bb * Readout.l2 n ψ := by
    rw [hcomm]
    have := _hb (Pa.eval ψ) hcl2 hwb (n + a.numMeas)
    rwa [hPa ψ n] at this
  linarith

theorem sf_n3_MKTrAs_unitary {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (g : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK g)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary g))) (b : ℝ)
    (_h : sf16r2_KTrA qs P t k rho cls T g hws b) :
    sf_n3_MKTrAs qs P t k rho cls T (MGate.unitary g) hws hws' b := by
  intro ψ hcl hwcs n
  refine Readout.l2_le_of_branch_le n _ _ b (fun r _ => ?_)
  exact _h (ψ r) (hcl r) (hwcs r)

theorem sf_n3_MKTrAs_meas {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (q j : ℕ)
    (hw1 : MWorkspaceOK (ofPolicyShaved P) (MGate.measureReset q))
    (hw1' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q)))
    (hw2 : MWorkspaceOK (ofPolicyShaved P) (MGate.ffPhase q j))
    (hw2' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j)))
    (_hq : q ∉ T) (_hqc : q ∉ sf16r2_catSet k.lay) :
    sf_n3_MKTrAs qs P t k rho cls T (MGate.measureReset q) hw1 hw1' 0 ∧
    sf_n3_MKTrAs qs P t k rho cls T (MGate.ffPhase q j) hw2 hw2' 0 := by
  have hz : ∀ (k : ℕ), Readout.l2 k (0 : MState qs) = 0 := by
    intro k
    have h0 := Readout.l2_le_of_branch_le (qs := qs) k 0 0 0 (fun r _ => by simp)
    linarith [Readout.l2_nonneg (qs := qs) k 0]
  refine ⟨fun ψ _ _ n => ?_, fun ψ _ _ n => ?_⟩
  · have h : (lowerMK P t (ofPolicyShaved P) k rho cls (MGate.measureReset q) hw1).eval
          (fun r => sf16r2_AttK qs k (ψ r)) -
        ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q)) hw1').eval
          (fun r => sf16r2_AttK qs k (ψ r)) = 0 := sub_self _
    rw [h, hz]
    simp
  · have h : (lowerMK P t (ofPolicyShaved P) k rho cls (MGate.ffPhase q j) hw2).eval
          (fun r => sf16r2_AttK qs k (ψ r)) -
        ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j)) hw2').eval
          (fun r => sf16r2_AttK qs k (ψ r)) = 0 := sub_self _
    rw [h, hz]
    simp

theorem sf_n3_MKTrAs_seq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (_ha : sf_n3_MKTrAs qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf_n3_MKTrAs qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofPolicyShaved P) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofPolicyShaved P) b hws.2
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))) :
    sf_n3_MKTrAs qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb) := by
  have hP' : (ofPolicyShaved P).policy.Admissible := _hP
  refine sf_n3_MKTrAs_seq_core P t k rho cls T1 T2 a b hws hwa' hwb' ba bb ?_ ?_ _ha _hb _hfoot _hT2 hws'
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (lowerMK P t (ofPolicyShaved P) k rho cls b hws.2) ψ n
    rwa [sf_n3_measureCount_lowerMK] at this
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa') ψ n
    rwa [sf_n3_measureCount_lowerM_mapUnitary] at this

theorem sf_n3_MKTrA_seq_of_noMeas :
    ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (_hna : a.numMeas = 0) (_hnb : b.numMeas = 0)
    (_ha : sf16r2_MKTrA qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf16r2_MKTrA qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofPolicyShaved P) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofPolicyShaved P) b hws.2
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))),
    sf16r2_MKTrA qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb) := by
  intro qs _ _ _ _ P t k rho cls T1 T2 a b hws hwa' hwb' ba bb hna hnb _ha _hb _hfoot _hT2 hws'
  have hma : a.numMeas = 0 := hna
  have key := sf_n3_MKTrAs_seq_core P t k rho cls T1 T2 a b hws hwa' hwb' ba bb ?_ ?_
    (fun ψ hc hw n => by simpa [hna] using _ha ψ hc hw n)
    (fun ψ hc hw n => by simpa [hnb] using _hb ψ hc hw n) _hfoot _hT2 hws'
  · intro ψ hc hw n
    have := key ψ hc hw n
    have h0 : (MGate.seq a b).numMeas = 0 := by
      show a.numMeas + b.numMeas = 0
      rw [hna, hnb]
    rwa [h0, add_zero] at this
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval_noMeas (qs := qs)
      (lowerMK P t (ofPolicyShaved P) k rho cls b hws.2)
      (by rw [sf_n3_measureCount_lowerMK]; exact hnb) ψ n
    rwa [sf_n3_measureCount_lowerMK] at this
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval_noMeas (qs := qs)
      ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa')
      (by rw [sf_n3_measureCount_lowerM_mapUnitary]; exact hna) ψ n
    rwa [sf_n3_measureCount_lowerM_mapUnitary] at this

end SF16
end AF
end Shor
