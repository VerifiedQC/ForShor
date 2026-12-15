import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCore

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer Shor.AFP12

namespace TreeD1

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {σ : KScopes} {p : KParams}
    {RL : Reference.ReferenceShorLayout} {T : Set ℕ}

/- Each leaf has two comparisons: the printed tree agrees with the upstream gate,
   and the kicked tree is close to that same printed tree on attached inputs. -/
private def GateOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (g : Gate) : Prop :=
  ∀ h : (ofTreeShaved P t).GateWorkspaceOK g,
    (∀ q ∈ g.qubitSupport, q < layoutTop RL) → sentinel ∉ (sf_printedTq t P g h).lowFootprint →
    _root_.Disjoint T g.sf_writeSupport →
    sf_Tr Model.qs (ofTreeShaved P t) T g (AF.fullBoardAF 1 g) h (AF.fullBoardAF_wsOK _ rfl 1 _ h) ∧
    sf16r2_KTrATq Model.qs P t (j5Run σ p RL) 1 (j5Classifier RL) T g h
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) g h)

private theorem attached (hP : P.Admissible) (hs : layoutTop RL < sentinel) {g : Gate}
    (hok : GateOK P t σ p RL T g) (h : (ofTreeShaved P t).GateWorkspaceOK g)
    (hb : ∀ q ∈ g.qubitSupport, q < layoutTop RL)
    (hd : _root_.Disjoint (T ∪ sf16r2_catSet (j5Run σ p RL).lay) g.sf_writeSupport)
    (ψ : Model.State) (hc : sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) ψ)
    (hw : (ofTreeShaved P t).GateWorkspaceCleanState Model.qs g h ψ) :
    AttBound (j5Run σ p RL) (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) g h)
      g (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) g h) ψ := by
  obtain ⟨tr, kick⟩ := hok h hb (sf_sentinel_not_footTq t P g h _ hs hb) (Set.disjoint_union_left.mp hd).1
  have off : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ g.qubitSupport := by
    intro q hq hg
    exact (not_lt_of_ge ((sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))).1 q
      (List.mem_append_left _ hq))) (hb q hg)
  have eq := (sf_printed_evalTq t P hP h tr ψ (sf_Cl_mono Set.subset_union_left hc) hw).2
  have err := kick ψ hc hw
  rw [sf16r2_printed_commTq t P _ g h off, eq] at err
  exact err

private theorem fixed {g : Gate} (he : AF.fullBoardAF 1 g = g)
    (hl : ∀ k h, lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) g h = sf_printedTq t P g h) :
    GateOK P t σ p RL T g := by
  intro h _ hs _
  refine ⟨AFP12T.sf_Tr_fba_fix (t := t) he h, ?_⟩
  unfold sf_budgetTq
  rw [hl, sf16r2_ledger_eq_zero _ hs]
  simp only [epsOf, Rat.cast_zero, mul_zero, zero_div]
  exact sf16r2_KTrA_of_eqTq (qs := Model.qs) P t _ _ _ _ _ h (hl _ h)

private theorem product (hP : P.Admissible) {g : Gate} {ctrl : Option ℕ} {phi : Angle} {x z : Reg}
    (args : macroArgs? g = some (ctrl, phi, x, z))
    (facts : sf16r2_SiteFactsTq RL (j5Run σ p RL) T ctrl x z)
    (tr : ∀ h, sf_Tr Model.qs (ofTreeShaved P t) T g (AF.fullBoardAF 1 g) h
      (AF.fullBoardAF_wsOK _ rfl 1 _ h)) : GateOK P t σ p RL T g := by
  intro h _ hs _
  exact ⟨tr h, sf_leaf_macroTq t (sf16r2_KTrA_macro_of_leafTq @sf_leaf_site_errorTq)
    P hP σ p RL T g h ctrl phi x z args facts hs⟩

private theorem fourier (hP : P.Admissible) (hσ : ScopesOK σ p)
    (hT : sf_S0 RL (j5Run σ p RL).lay ⊆ T) (r : ExtReg)
    (hr : ∀ q ∈ r.reserve.qubits, q ∈ T) (hw : regSize r.active < bigMstar) :
    GateOK P t σ p RL T (.QFT r) := by
  intro h hb hs hd
  refine ⟨AFP12T.sf_Tr_fba_fix (t := t) rfl h, sf_leaf_qftTq t sf_qk_mainTq P hP σ p RL T r h
    (fun s f _ hf => sf_N8_layoutFits σ p hσ _ _ s f hf) hw ?_
    ⟨hr, fun _ hq => hT (Or.inl (Or.inl (Or.inr hq))), hT (Or.inl (Or.inr rfl))⟩
    (fun _ hq ht => Set.disjoint_left.mp hd ht hq) hs⟩
  intro q hq
  have lt := hb q hq
  have ge := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  exact ⟨fun hcat => (not_lt_of_ge (ge.1 q (List.mem_append_left _ hcat))) lt,
    fun hcar => (not_lt_of_ge (ge.1 q (List.mem_append_right _ hcar))) lt,
    ne_of_lt (lt_of_lt_of_le lt ge.2)⟩

private def Leaves (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (ctx : ArithmeticContext) : ArithmeticPlan → Prop
  | .atom g _ => GateOK P t σ p RL T g
  | .qft s => GateOK P t σ p RL T (.QFT (siteRegister ctx s))
  | .seq a b => Leaves P t σ p RL T ctx a ∧ Leaves P t σ p RL T ctx b
  | .adj a => Leaves P t σ p RL T ctx a

/- Follow the upstream state, including the inverse state at an adjoint. The
   workspace predicate for a sequence uses the ordinary tree lowering instead;
   lowerGate_correct identifies these states at the current clean prefix. -/
private theorem onPlan (hP : P.Admissible) (hs : layoutTop RL < sentinel)
    (ch : Role → FourierChoice) (ctx : ArithmeticContext) (a : ArithmeticPlan)
    (ok : Leaves P t σ p RL T ctx a) (hn : (a.erase ctx).NoIdeal)
    (hb : ∀ q ∈ (a.erase ctx).qubitSupport, q < layoutTop RL)
    (hd : _root_.Disjoint (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (a.erase ctx).sf_writeSupport)
    (h : (ofTreeShaved P t).GateWorkspaceOK (a.erase ctx)) (ψ : Model.State)
    (hc : sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) ψ)
    (hw : (ofTreeShaved P t).GateWorkspaceCleanState Model.qs (a.erase ctx) h ψ) :
    PlanAll ctx (ofTreeShaved P t) (fun q h φ => Kicked ⟨ofTreeShaved P t, ch⟩ q →
      AttPieceT P t (j5Run σ p RL) (j5Classifier RL) ⟨ofTreeShaved P t, ch⟩ ctx q h φ) a h ψ := by
  induction a generalizing ψ with
  | atom g hg | qft s =>
    intro hk
    apply (attPieceT_kicked_iff P t _ _ ch ctx _ h ψ hk).mpr
    exact attached hP hs ok h hb hd ψ hc hw
  | seq a b ia ib =>
    have hd' : _root_.Disjoint (T ∪ sf16r2_catSet (j5Run σ p RL).lay)
        ((a.erase ctx).sf_writeSupport ∪ (b.erase ctx).sf_writeSupport) := hd
    obtain ⟨da, db⟩ := Set.disjoint_union_right.mp hd'
    refine ⟨ia ok.1 hn.1 (fun q hq => hb q (Or.inl hq)) da h.1 ψ hc hw.1,
      ib ok.2 hn.2 (fun q hq => hb q (Or.inr hq)) db h.2 _
        (sf_pres_cl (sf_pres_of_write hn.1 da) hc) ?_⟩
    change (ofTreeShaved P t).GateWorkspaceCleanState Model.qs (b.erase ctx) h.2
      (Model.qs.eval (a.erase ctx) ψ)
    rw [← lowerGate_correct Model.qs (ofTreeShaved P t) hP (a.erase ctx) h.1 ψ hw.1]
    exact hw.2
  | adj a ia =>
    have hp : sf_Pres Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (a.erase ctx) :=
      sf_pres_of_write hn hd
    exact ia ok hn hb hd h _ (sf_pres_cl (sf_pres_adj hp) hc) hw

private def left : ArithmeticPlan → ArithmeticPlan
  | .seq a _ => a
  | a => a

private def right : ArithmeticPlan → ArithmeticPlan
  | .seq _ b => b
  | b => b

/- The five component plans are private upstream. Project them from the actual
   core so the proof uses its angles, workspace arguments and adjoint order. -/
private theorem coreLeaves (hP : P.Admissible) (ctx : ArithmeticContext)
    (hL : KickCoreLayout σ p RL ctx) (iso : FullControlIsolated ctx) :
    let a := corePlan ctx
    let S := sf_S0 RL (j5Run σ p RL).lay
    let common := Leaves P t σ p RL (S ∪ sf_Shost RL) ctx
    common (left a) ∧ common (left (right a)) ∧ common (left (right (right a))) ∧
      Leaves P t σ p RL S ctx (left (right (right (right a)))) ∧
      common (right (right (right (right a)))) := by
  obtain ⟨x, d, w, sc, flag⟩ := RL
  have ed : ctx.data = d := hL.data
  have ew : ctx.work = w := hL.work
  have es : ctx.scratch = sc := hL.scratch
  have ef : ctx.flag = flag := hL.flag
  subst ed ew es ef
  let RL : Reference.ReferenceShorLayout := ⟨x, ctx.data, ctx.work, ctx.scratch, ctx.flag⟩
  let S := sf_S0 RL (j5Run σ p RL).lay
  let A := S ∪ sf_Shost RL
  have sub : sf_S ctx.data ctx.work ctx.scratch ⊆ S := fun _ h => Or.inl (Or.inl (Or.inl h))
  have inA : sf_S ctx.data ctx.work ctx.scratch ⊆ A := sub.trans Set.subset_union_left
  have data : ∀ q ∈ (ctx.data.reserve.drop 1).qubits, q ∈ A := fun _ h => inA (Or.inl h)
  have work : ∀ q ∈ ctx.work.reserve.qubits, q ∈ A := fun _ h => inA (Or.inr (Or.inl h))
  have hcw : ctx.ctrl ∉ ctx.work.active.qubits := fun h => iso.2.1 (List.mem_append_left _ h)
  have hcg : ctx.ctrl ∉ (ctx.data.grow 1).active.qubits := by
    intro h
    apply iso.1
    rw [← Gate.ExtReg.ownedQubits_grow ctx.data 1]
    exact List.mem_append_left _ h
  have facts := sf_site_facts_corrTq σ p hL.scopes RL hL.space hL.widths hL.scr ctx.N
    ctx.hworkspace ctx.hstep4 A Set.subset_union_left Set.subset_union_right
  have controlled := facts (some ctx.ctrl) (fun _ e => by cases e; exact hL.ctrl)
  have plain := facts none (fun _ e => by cases e)
  have hH : GateOK P t σ p RL A (H_reg ctx.work.active) :=
    fixed (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _)
      (fun k => sf_Hreg_KTq P t k (j5Classifier RL) _)
  have hD : GateOK P t σ p RL S
      (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) :=
    fixed (AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _)
      (fun k => sf_D_KTq P hP t k 1 (j5Classifier RL) _ _ _ _)
  have hQ : GateOK P t σ p RL S (.QFT ctx.hstep4.mulWorkspace.zExt) := by
    refine fourier hP hL.scopes subset_rfl _ ?_ hL.widths.2.2.2.2
    intro q hq
    change q ∈ ctx.hstep4.mulWorkspace.zReserve.qubits at hq
    rw [ctx.hstep4.mul_zReserve_eq] at hq
    exact sub (Or.inr (Or.inr hq))
  have hM (phi : Angle) : GateOK P t σ p RL S
      (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace) := by
    refine product hP (sf_macroArgs_ppu phi ctx.hstep4.mulWorkspace)
      (sf_sitefacts_T0Tq RL _ A S _ _ (plain _ _) (Or.inl (Or.inr rfl))
        (fun _ h => Or.inl (Or.inl (Or.inr h)))) ?_
    intro h
    refine AFP12T.sf_Tr_macro P t S phi _ ?_ ?_ h
    · intro q hq
      rw [sf_mulWorkspace_xExt_newBits ctx.hstep4] at hq
      exact sub (Or.inr (Or.inl (List.mem_of_mem_take hq)))
    · intro q hq
      rw [sf_mulWorkspace_zExt_newBits ctx.hstep4] at hq
      exact sub (Or.inr (Or.inr (List.mem_of_mem_take hq)))
  have hC (a b : ℕ) : GateOK P t σ p RL S (.CNOT a b) := fixed rfl (fun _ _ => rfl)
  have hQ2 : GateOK P t σ p RL A (.QFT ctx.hworkspace.step2Workspace.zExt) :=
    fourier hP hL.scopes Set.subset_union_left _ data hL.widths.2.2.1
  refine ⟨⟨hH, ?_, ?_⟩, ⟨hQ2, ?_, hQ2⟩, ?_,
    ⟨⟨hQ, hM _, hQ⟩, hD, hC _ _, hD, hQ, hM _, hQ⟩, ⟨hH, ?_, ?_⟩⟩
  · refine product hP (sf_macroArgs_cppu ctx.ctrl _ ctx.hworkspace.step1Workspace) (controlled _ _) ?_
    exact AFP12T.sf_Tr_cmacro P t A ctx.ctrl _ _ (fun h => iso.1 (List.mem_append_left _ h)) hcw
      (fun q h => data q (List.mem_of_mem_take h)) (fun q h => work q (List.mem_of_mem_take h))
  · exact fourier hP hL.scopes Set.subset_union_left ctx.hworkspace.step1Workspace.zExt work hL.widths.2.2.2.1
  · refine product hP (sf_macroArgs_ppu _ ctx.hworkspace.step2Workspace) (plain _ _) ?_
    exact AFP12T.sf_Tr_macro P t A _ _ (fun q h => work q (List.mem_of_mem_take h))
      (fun q h => data q (List.mem_of_mem_take h))
  · intro h hb _ _
    refine ⟨AFP12T.sf_Tr_fba_fix (t := t) (AF7bP.step3_fix _ _ _ _ _ _) h, ?_⟩
    have hz := sf_step3_budgetTq (qs := Model.qs) P hP t (j5Run σ p RL) RL A ctx.N
      (ctx.data.grow 1) ctx.scratch ctx.flag h (fun q hq => ne_of_lt ((hb q hq).trans hL.sent))
    rw [hz]
    exact sf_step3_KTq t P σ p RL A _ _ _ _ h
  · refine product hP (sf_macroArgs_cppu ctx.ctrl _ ctx.hworkspace.step5Workspace) (controlled _ _) ?_
    exact AFP12T.sf_Tr_cmacro P t A ctx.ctrl _ _ hcg hcw
      (fun q h => data q (List.mem_of_mem_take h)) (fun q h => work q (List.mem_of_mem_take h))
  · exact fourier hP hL.scopes Set.subset_union_left ctx.hworkspace.step5Workspace.zExt work hL.widths.2.2.2.1

private theorem seqAll {ctx : ArithmeticContext} {L : PhaseProductLowerer}
    {Q : (a : ArithmeticPlan) → L.GateWorkspaceOK (a.erase ctx) → Model.State → Prop}
    {a b : ArithmeticPlan} {h : L.GateWorkspaceOK ((ArithmeticPlan.seq a b).erase ctx)} {ψ : Model.State}
    (ha : PlanAll ctx L Q a h.1 ψ) (hb : PlanAll ctx L Q b h.2 (Model.evalG (a.erase ctx) ψ)) :
    PlanAll ctx L Q (.seq a b) h ψ := ⟨ha, hb⟩

end TreeD1

open TreeD1 in
set_option maxRecDepth 8192 in
/-- D1 on the tree board. Step 4 may write the host; Q20 restores it before Step 5. -/
theorem j5AqftTreeKickPieces : TreePiecesStmt := by
  intro P t hP σ p RL η cfg ch hL iso _fits hw ψ hψ hc
  obtain ⟨x, d, w, sc, flag⟩ := RL
  have ed : cfg.env.data = d := hL.data
  have ew : cfg.env.work = w := hL.work
  have es : cfg.env.scratch = sc := hL.scratch
  have ef : cfg.flag = flag := hL.flag
  subst ed ew es ef
  let RL : Reference.ReferenceShorLayout := ⟨x, cfg.env.data, cfg.env.work, cfg.env.scratch, cfg.flag⟩
  let ctx := configContext cfg
  let lay := (j5Run σ p RL).lay
  have ge : (∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) ∧ layoutTop RL ≤ lay.tIdle :=
    sf_runLayout_ge σ p _ _
  have hcy : cfg.ctrl ∉ cfg.env.data.active.qubits := fun h => iso.1 (List.mem_append_left _ h)
  have hcw : cfg.ctrl ∉ cfg.env.work.active.qubits := fun h => iso.2.1 (List.mem_append_left _ h)
  have hcg : cfg.ctrl ∉ (cfg.env.data.grow 1).active.qubits := by
    intro h
    apply iso.1
    change cfg.ctrl ∈ cfg.env.data.ownedQubits
    rw [← Gate.ExtReg.ownedQubits_grow cfg.env.data 1]
    exact List.mem_append_left _ h
  have ready := coreInput_compilerReady cfg (ofTreeShaved P t) hP iso hw hψ
  obtain ⟨w1, w2, w3, w4, _, c2, c3, c4, c5, e1, e2, e3, e4, _, cl1, cl2, cl3, cl4, _, _⟩ :=
    sf_core_chainTq t (qs := Model.qs) P hP RL cfg.c cfg.env.N cfg.ctrl cfg.env.circuit_workspace
      cfg.step4_workspace cfg.layout iso.2.2.1 hcy hcw hcg hL.space lay ge.1 ge.2 hw ψ hc ready
  -- Convert each printed prefix to the exact trajectory required by PlanAll.
  have sub : sf_S RL.data RL.work RL.scratch ⊆ coreT σ p RL :=
    fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
  replace e1 := e1.symm.trans (sf_printed_evalTq t P hP _
    (AFP12T.sf_Tr_step1 P t hP cfg.env.circuit_workspace hcy hcw _) ψ (sf_Cl_mono sub hc) ready.1).2
  subst w1
  replace e2 := e2.symm.trans (sf_printed_evalTq t P hP _
    (AFP12T.sf_Tr_step2 P t hP cfg.env.circuit_workspace _) _ (sf_Cl_mono sub cl1) c2).2
  subst w2
  replace e3 := e3.symm.trans (sf_printed_evalTq t P hP _
    (AFP12T.sf_Tr_step3 P t _) _ (sf_Cl_mono sub cl2) c3).2
  subst w3
  replace e4 := e4.symm.trans (sf_printed_evalTq t P hP _
    (AFP12T.sf_Tr_step4 P t hP cfg.step4_workspace _) _ (sf_Cl_mono sub cl3) c4).2
  subst w4
  have cl3' : sf_Cl Model.qs (sf_S0 RL lay ∪ sf16r2_catSet lay) _ :=
    sf_Cl_mono (Set.union_subset_union Set.subset_union_left (Set.Subset.refl _)) cl3
  have hn := Readout.cmodMul_noIdeal (cm := cfg.c) (N := cfg.env.N) (c := cfg.ctrl) (flag := cfg.flag)
    cfg.env.circuit_workspace cfg.step4_workspace
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps cfg.c cfg.env.N cfg.ctrl (step5Constant cfg.c cfg.env.N)
    RL.data RL.work RL.scratch RL.flag cfg.env.circuit_workspace cfg.step4_workspace
  have disj := sf_disjA RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hL.space lay ge.1 ge.2
  have disj4 := sf_disjA0 RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hL.space lay ge.1 ge.2
  have below := sf_core_supp_lt RL cfg.c cfg.env.N cfg.ctrl cfg.env.circuit_workspace cfg.step4_workspace hL.ctrl
  obtain ⟨l1, l2, l3, l4, l5⟩ := coreLeaves (t := t) hP ctx hL iso
  let a := corePlan ctx
  change PlanAll ctx (ofTreeShaved P t) _ (.seq (left a) (.seq (left (right a))
    (.seq (left (right (right a))) (.seq (left (right (right (right a))))
      (right (right (right (right a)))))))) hw ψ
  refine seqAll ?_ (seqAll ?_ (seqAll ?_ (seqAll ?_ ?_)))
  · exact onPlan hP hL.sent ch ctx _ l1 n1 (fun q h => below q (Or.inl h)) (disj _ ws1) _ ψ hc ready.1
  · exact onPlan hP hL.sent ch ctx _ l2 n2 (fun q h => below q (Or.inr (Or.inl h))) (disj _ ws2) _ _ cl1 c2
  · exact onPlan hP hL.sent ch ctx _ l3 n3 (fun q h => below q (Or.inr (Or.inr (Or.inl h))))
      (disj _ ws3) _ _ cl2 c3
  · exact onPlan hP hL.sent ch ctx _ l4 n4 (fun q h => below q (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (disj4 _ ws4) _ _ cl3' c4
  · exact onPlan hP hL.sent ch ctx _ l5 n5 (fun q h => below q (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (disj _ ws5) _ _ cl4 c5

/-- The tree driver core bound with the kicked-piece obligation discharged. -/
theorem j5AqftTreeK_core_error (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    TreeCoreErrorStmt P t :=
  j5AqftTreeK_core_error_of_pieces j5AqftTreeKickPieces P t

end Hybrid.J5Aqft.KickCert
