import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKick
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCertFinal
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer Shor.AFP12

variable {σ : KScopes} {p : KParams} {RL : Shor.Reference.ReferenceShorLayout}

private theorem cat_ge {q : ℕ} (hq : q ∈ sf16r2_catSet (j5Run σ p RL).lay) :
    layoutTop RL ≤ q :=
  (sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))).1 q (List.mem_append_left _ hq)

private theorem core_below {ctx : ArithmeticContext} (hL : KickCoreLayout σ p RL ctx) :
    ∀ q ∈ ctx.coreGate.qubitSupport, q < layoutTop RL := by
  intro q hq
  apply sf_layoutTop_gt RL q
  rw [← hL.data, ← hL.work, ← hL.scratch, ← hL.flag]
  rcases cmodMul_qubitSupport (c := ctx.ctrl) ctx.c ctx.N ctx.hworkspace ctx.hstep4 hq with h | h
  · exact Or.inl (h.symm ▸ hL.ctrl)
  · exact Or.inr h

private theorem pres_cat {g : Gate} (hn : g.NoIdeal)
    (hb : ∀ q ∈ g.qubitSupport, q < layoutTop RL) :
    sf_Pres Model.qs (sf16r2_catSet (j5Run σ p RL).lay) g := by
  apply sf_pres_of_write hn
  exact Set.disjoint_left.mpr fun q hc hw =>
    (not_lt_of_ge (cat_ge hc)) (hb q (sf16r2_writeSupport_subset g hn hw))

private theorem ideal_pres (c N : ℕ) (r : Reg) (ctrl : ℕ) (S : Set ℕ)
    (hoff : ∀ q ∈ S, q ∉ r.qubits) : sf_Pres Model.qs S (.idealCtrlModMul c N r ctrl) := by
  intro b
  have he : Model.qs.eval (.idealCtrlModMul c N r ctrl) (Model.qs.ket b) =
      Model.qs.ket (Model.idealCtrlModMulBasis c N r ctrl b) :=
    Model.permLift_ket (Model.idealCtrlModMulPerm c N r ctrl) b
  rw [he]
  refine CleanClosure.ket _ ?_
  intro q hq
  change Model.idealCtrlModMulBasis c N r ctrl b q = b q
  unfold Model.idealCtrlModMulBasis
  split
  · exact Model.mWriteNat_agree_off _ _ _ _ (hoff q hq)
  · rfl

set_option maxRecDepth 8192 in
theorem j5AqftKickSpectator : J5AqftKickSpectatorStmt := by
  intro σ p RL η cfg hL _ ψ _ hc
  let ctx := configContext cfg
  constructor
  · have hn : ctx.coreGate.NoIdeal := Readout.cmodMul_noIdeal ctx.hworkspace ctx.hstep4
    exact sf_pres_cl (pres_cat (σ := σ) (p := p) hn (core_below hL)) hc
  · refine sf_pres_cl (ideal_pres cfg.c cfg.env.N ctx.data.active cfg.ctrl _ ?_) hc
    intro q hq ha
    apply not_lt_of_ge (cat_ge hq)
    apply sf_layoutTop_gt RL q
    rw [← hL.data]
    exact Or.inr (Or.inl (List.mem_append_left _ ha))

/- A middle emitter may use a fixed pool. Outside that pool the entire fold
   can name a wire only if it belongs to the input register. -/
private theorem fold_foot (m : MiddleEmitter) (q : ℕ)
    (hm : ∀ (r : Reg) (ps : List (CrossPair r)), q ∈ (m r ps).lowFootprint → q ∈ r.qubits)
    {r : Reg} (plan : QFTPlan r) :
    q ∈ (plan.lowerWith m .RadixReverse).lowFootprint → q ∈ r.qubits := by
  induction plan with
  | empty => simp [QFTPlan.lowerWith, LowGate.lowFootprint]
  | singleton r h =>
    intro hq
    simp only [QFTPlan.lowerWith, LowGate.lowFootprint, Finset.mem_singleton] at hq
    rw [hq]
    exact List.get_mem _ _
  | split r _ right pairs left ihr ihl =>
    intro hq
    simp only [QFTPlan.lowerWith, LowGate.lowFootprint, Finset.mem_union, List.mem_toFinset] at hq
    rcases hq with hr | hp | hl | h
    · exact List.mem_of_mem_drop (ihr hr)
    · exact hm r pairs hp
    · exact List.mem_of_mem_take (ihl hl)
    · exact h

private theorem direct_foot (q : ℕ) (r : Reg) (ps : List (CrossPair r))
    (hq : q ∈ (phaseProgram ps).lowFootprint) : q ∈ r.qubits := by
  refine foot_sequence {i | i ∈ r.qubits} (ps.map CrossPair.gate) ?_ q hq
  intro g hg i hi
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hg
  rcases foot_CPhase _ _ _ i hi with h | h
  · exact h.symm ▸ pair.control_mem
  · exact h.symm ▸ pair.target_mem

private theorem table_foot {L : PhaseProductLowerer} (F : Facts L) {t : ℕ} {X Z : Reg}
    {q : ℕ} (hoff : q ∉ X.qubits ++ Z.qubits) (r : Reg) (ps : List (CrossPair r))
    (hq : q ∈ (tableEmitter L t X Z r ps).lowFootprint) : q ∈ r.qubits := by
  unfold tableEmitter at hq
  split at hq
  · rename_i guard
    let ws := tableWorkspace guard.2.1 guard.1
    let x := ws.xExt.grow 1
    let z := ws.zExt.grow 1
    have owned : q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits := by
      change q ∈ x.active.qubits.toFinset ∪ (z.active.qubits.toFinset ∪
        ((L.lowerSignedPhaseProd (tableAngle r t) x z).lowFootprint ∪ (∅ ∪ ∅))) at hq
      simp only [Finset.union_empty, Finset.mem_union, List.mem_toFinset] at hq
      rcases hq with hx | hz | hs
      · exact Or.inl (List.mem_append_left _ hx)
      · exact Or.inr (List.mem_append_left _ hz)
      · exact F.footprint.low _ x z (tableWorkspace_static guard.2.1 guard.1) q hs
    simp only [x, z, Gate.ExtReg.ownedQubits_grow] at owned
    change q ∈ (highReg (leftReg r) t).qubits ++ X.qubits ∨
      q ∈ (highReg (rightReg r) t).qubits ++ Z.qubits at owned
    simp only [List.mem_append] at owned hoff
    rcases owned with (h | h) | (h | h)
    · exact List.mem_of_mem_take (List.mem_of_mem_drop h)
    · exact (hoff (Or.inl h)).elim
    · exact List.mem_of_mem_drop (List.mem_of_mem_drop h)
    · exact (hoff (Or.inr h)).elim
  · exact direct_foot q r ps hq

private theorem choice_foot {L : PhaseProductLowerer} (F : Facts L) (r : ExtReg) (hw : L.QFTReserveOK r)
    (c : FourierChoice) (hc : c ≠ .exact) (q : ℕ)
    (hq : q ∈ (c.circuit L r hw).lowFootprint) : q ∈ r.ownedQubits := by
  cases c with
  | exact => exact (hc rfl).elim
  | classic n =>
    exact List.mem_append_left _ (fold_foot directMiddle q (direct_foot q) (truncPlan r.active n) hq)
  | directCT n =>
    exact List.mem_append_left _ (fold_foot directMiddle q (direct_foot q) (leadingPlan r.active n) hq)
  | arithmeticCT n =>
    by_cases h : q ∈ tableReserve L n r
    · exact List.mem_append_right _ (tableReserve_subset _ _ _ h)
    · apply List.mem_append_left
      exact fold_foot (tableEmitter L n (qftXWorkOf (tableWorkspaceNeed L n) r)
        (qftZWorkOf (tableWorkspaceNeed L n) r)) q (table_foot F h) (leadingPlan r.active n) hq

private theorem transport {k : KRun} (hf : LayoutFits (sf_catForm k.σ) k.p k.lay)
    {C : LowGate} {G : Gate} {β : ℝ} {ψ : Model.State}
    (hoff : ∀ q ∈ sf16r2_catSet k.lay, q ∉ C.lowFootprint)
    (hc : sf_Cl Model.qs (sf16r2_catSet k.lay) ψ)
    (hg : sf_Cl Model.qs (sf16r2_catSet k.lay) (Model.evalG G ψ))
    (he : ‖Model.evalLG C ψ - Model.evalG G ψ‖ ≤ β * ‖ψ‖) : AttBound k C G β ψ := by
  have eq : Model.evalLG C (att k ψ) = att k (Model.evalLG C ψ) := sf_AttK_comm k C hoff ψ
  have hd : sf_Cl Model.qs (sf16r2_catSet k.lay) (Model.evalLG C ψ - Model.evalG G ψ) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Model.evalG G ψ)]
    exact CleanClosure.add (sf_lowGate_cl_pres C _ hoff ψ hc) (CleanClosure.smul _ hg)
  unfold AttBound
  rw [eq, ← map_sub]
  exact le_trans (sf16r2_Att_norm (qs := Model.qs) _ _ _ hf _ hd).le he

theorem driver_site_lower (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier)
    (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site)
    (hw : A.compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx))
    (hne : A.choice (siteRole s) ≠ .exact) :
    j5LowerRK P k cls A ctx (.qft s) hw = scratchRelease ctx (A.choice (siteRole s)) s
      ((A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) hw) := by
  rw [j5LowerRK]
  cases h : A.choice (siteRole s) with
  | exact => exact (hne h).elim
  | classic | directCT | arithmeticCT => rfl

private theorem release_ledger (ctx : ArithmeticContext) (c : FourierChoice) (s : Site) (g : LowGate) :
    ledgerUnits (scratchRelease ctx c s g) = ledgerUnits g := by
  unfold scratchRelease
  split <;> simp [ledgerUnits]

private theorem provider_error (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site)
    (hP : A.compiler.policy.Admissible) (hw : A.compiler.QFTReserveOK (siteRegister ctx s))
    (hf : (A.choice (siteRole s)).Fits A.compiler (siteRegister ctx s)) (ψ : Model.State)
    (hr : (ArithmeticPlan.qft s).ProviderReady A ctx ψ) :
    ‖Model.evalLG ((A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) hw) ψ -
      Model.evalG (.QFT (siteRegister ctx s)) ψ‖ ≤ (A.roleBound ctx (siteRole s) : ℝ) * ‖ψ‖ := by
  let d := (A.choice (siteRole s)).declared A.compiler hP (siteRegister ctx s) hw hf
  have hm : ψ ∈ d.provider.ready := by rw [d.ready_eq]; exact hr
  have he := d.provider.error ψ hm
  dsimp only [d] at he
  rw [FourierChoice.declared_circuit, FourierChoice.declared_bound, siteRegister_width] at he
  exact he

private theorem site_piece (A : ArithmeticPolicy) (F : Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (ctx : ArithmeticContext) (hL : KickCoreLayout σ p RL ctx) (s : Site)
    (hf : (A.choice (siteRole s)).Fits A.compiler (siteRegister ctx s))
    (hw : A.compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx))
    (hb : ∀ q ∈ (siteRegister ctx s).ownedQubits, q < layoutTop RL) (ψ : Model.State)
    (hc : sf_Cl Model.qs (sf16r2_catSet (j5Run σ p RL).lay) ψ)
    (hr : (ArithmeticPlan.qft s).ProviderReady A ctx ψ)
    (hne : A.choice (siteRole s) ≠ .exact) :
    AttPiece A.compiler.policy (j5Run σ p RL) (j5Classifier RL) A ctx (.qft s) hw ψ := by
  let k := j5Run σ p RL
  let C := (A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) hw
  have hfoot : ∀ q ∈ C.lowFootprint, q < layoutTop RL :=
    fun q hq => hb q (choice_foot F _ hw _ hne q hq)
  have hz : ledgerUnits C = 0 :=
    sf16r2_ledger_eq_zero C (fun h => (not_lt_of_ge hL.sent.le) (hfoot _ h))
  have hcost : pieceBound A.compiler.policy k (j5Classifier RL) A ctx (.qft s) hw =
      (A.roleBound ctx (siteRole s) : ℝ) := by
    unfold pieceBound
    rw [driver_site_lower _ _ _ _ _ _ _ hne, release_ledger, hz, ArithmeticPlan.budget]
    simp [epsOf]
  unfold AttPiece
  rw [hcost, driver_site_lower _ _ _ _ _ _ _ hne]
  unfold AttBound
  rw [scratchRelease_evalLG]
  have hg : sf_Pres Model.qs (sf16r2_catSet k.lay) (.QFT (siteRegister ctx s)) :=
    pres_cat (g := .QFT (siteRegister ctx s)) trivial hb
  exact transport (k := k) (C := C) (G := .QFT (siteRegister ctx s))
    (sf16r2_catForm_fits σ p hL.scopes _ _)
    (fun q hq h => (not_lt_of_ge (cat_ge hq)) (hfoot q h)) hc (sf_pres_cl hg hc)
    (provider_error A ctx s hP hw hf ψ hr)

section Driver

variable (A : ArithmeticPolicy) (F : Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (ctx : ArithmeticContext) (hL : KickCoreLayout σ p RL ctx)
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister ctx s))
    (Q : (q : ArithmeticPlan) → A.compiler.GateWorkspaceOK (q.erase ctx) → Model.State → Prop)
    (hs : ∀ s hw ψ, A.choice (siteRole s) ≠ .exact →
      AttPiece A.compiler.policy (j5Run σ p RL) (j5Classifier RL) A ctx (.qft s) hw ψ → Q (.qft s) hw ψ)

include F hP hL fits hs

private theorem driver_plan (plan : ArithmeticPlan) (hw : A.compiler.GateWorkspaceOK (plan.erase ctx))
    (hn : (plan.erase ctx).NoIdeal) (hb : ∀ q ∈ (plan.erase ctx).qubitSupport, q < layoutTop RL)
    (ψ : Model.State) (hc : sf_Cl Model.qs (sf16r2_catSet (j5Run σ p RL).lay) ψ)
    (hr : plan.ProviderReady A ctx ψ) :
    PlanAll ctx A.compiler (fun q h φ => ¬ Kicked A q → Q q h φ) plan hw ψ := by
  induction plan generalizing ψ with
  | atom g h => exact fun hn => (hn trivial).elim
  | qft s => exact fun hne => hs s hw ψ hne (site_piece A F hP ctx hL s (fits s) hw hb ψ hc hr hne)
  | seq a b ia ib =>
    have ha : ∀ q ∈ (a.erase ctx).qubitSupport, q < layoutTop RL := fun q h => hb q (Or.inl h)
    have hp := pres_cat (σ := σ) (p := p) (g := a.erase ctx) hn.1 ha
    exact ⟨ia hw.1 hn.1 ha ψ hc hr.1,
      ib hw.2 hn.2 (fun q h => hb q (Or.inr h)) _ (sf_pres_cl hp hc) hr.2⟩
  | adj a ia =>
    have hp := pres_cat (σ := σ) (p := p) (g := a.erase ctx) hn hb
    exact ia hw hn hb _ (sf_pres_cl (sf_pres_adj hp) hc) hr

set_option maxRecDepth 8192 in
/-- The only conversion needed by a different kick lowering is on non-exact QFT leaves. -/
theorem driverSites_of_facts (hw : A.compiler.GateWorkspaceOK ctx.coreGate) (ψ : Model.State)
    (hψ : ψ ∈ coreInputCode ctx) (hcl : sf_Cl Model.qs (coreT σ p RL) ψ) :
    PlanAll ctx A.compiler (fun q h φ => ¬ Kicked A q → Q q h φ) (corePlan ctx) hw ψ := by
  have hn : ctx.coreGate.NoIdeal := Readout.cmodMul_noIdeal ctx.hworkspace ctx.hstep4
  exact driver_plan A F hP ctx hL fits Q hs (corePlan ctx) hw hn (core_below hL) ψ
    (sf_Cl_mono (fun _ h => Or.inr h) hcl) (corePlan_providerReady _ ctx (coreInput_reserve ctx hψ))

end Driver

set_option maxRecDepth 8192 in
theorem j5AqftKickDriverSites : J5AqftKickDriverSitesStmt := by
  intro P hP σ p RL η cfg ch hL _ fits hw ψ hψ hcl
  exact driverSites_of_facts ⟨ofPolicyShaved P, ch⟩ (ofPolicyShavedFacts P) hP (configContext cfg)
    hL fits (AttPiece P (j5Run σ p RL) (j5Classifier RL) _ _) (fun _ _ _ _ h => h) hw ψ hψ hcl

end Hybrid.J5Aqft.KickCert
