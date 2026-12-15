import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5NodesHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# J5 kick certificate nodes: the J5 step transports and the whole gate (package P-AF16n2, promoted)

`sf_runs/P-AF16n2/run1`, 6/6. The run found `sf16r2_site_facts_Stmt` **false as stated** (the layout predicate lacks the
data/work/scratch disjointness; counterexample in its notes) and proved the corrected `sf_site_facts_corrStmt` (adds
`ModMulCircuitWorkspaceOK` and `CmpLtNWWorkspace`). It states step15/step234/core/modExp as `sf_*_corrStmt`. These add
`layoutTop RL < sentinel`, `sf_widthsOK RL`, and (step15) the control in the exponent register. All are discharged
at the gate: `sf_gate` is the workbench `sf16r2_KTrA_gate_Stmt` **verbatim**, from `sf16r2_layoutTop_lt_sentinel` and
`sf_N8_widths` (both from `KickSizeOK`) and the reference layout's own facts. Hypotheses: `KTrA_macro` (from
`leaf_site_error`, `KickJ5Final`) and `KTrA_qft`. Run declarations verbatim; no `sorry`.
-/

namespace Shor.AF.SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- site_facts, corrected: workbench binders plus ADDED `N`, `hw`, `hs4` (after `_hscr`). -/
def sf_site_facts_corrStmt : Prop :=
  ∀ (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (_hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (_hw : sf_widthsOK RL)
    (_hscr : 2 ≤ regSize RL.scratch.active)
    -- ADDED (disjointness of data/work/scratch/flag):
    (N : ℕ) (_hwm : ModMulCircuitWorkspaceOK RL.data RL.work)
    (_hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ⊆ T) (_hH : {q | q ∈ RL.scratch.active.qubits} ⊆ T)
    (ctrl : Option ℕ) (_hc : ∀ c, ctrl = some c → c ∈ RL.x.ownedQubits) (x z : Reg),
    sf16r2_SiteFacts RL (j5Run σ p RL) T ctrl x z

/-- step15 with ADDED `_hW`, `_hsent`, `_hctrl`. -/
def sf_step15_corrStmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl k5 : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work) (_hcy : ctrl ∉ RL.data.active.qubits)
    (_hcw : ctrl ∉ RL.work.active.qubits) (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T)
    (_hF1 : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) RL.data.active RL.work.active)
    (_hF5 : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) (RL.data.grow 1).active RL.work.active)
    -- ADDED (width and sentinel bounds; ctrl an exponent qubit, as in core/modExp/gate):
    (_hW : sf_widthsOK RL) (_hsent : layoutTop RL < sentinel) (_hctrl : ctrl ∈ RL.x.ownedQubits)
    (hws1 : (ofPolicyShaved P).GateWorkspaceOK (step1 c N ctrl RL.data RL.work hw))
    (hws5 : (ofPolicyShaved P).GateWorkspaceOK (step5 k5 N ctrl RL.data RL.work hw)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step1 c N ctrl RL.data RL.work hw) hws1
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) hws1) ∧
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step5 k5 N ctrl RL.data RL.work hw) hws5
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step5 k5 N ctrl RL.data RL.work hw) hws5)

/-- step234 with ADDED `_hW`, `_hsent`. -/
def sf_step234_corrStmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (T T0 : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T) (_hT0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T0)
    (_hF2 : sf16r2_SiteFacts RL (j5Run σ p RL) T none RL.work.active (RL.data.grow 1).active)
    (_hF4 : sf16r2_SiteFacts RL (j5Run σ p RL) T0 none RL.work.active RL.scratch.active)
    -- ADDED (width and sentinel bounds):
    (_hW : sf_widthsOK RL) (_hsent : layoutTop RL < sentinel)
    (hws2 : (ofPolicyShaved P).GateWorkspaceOK (step2 N RL.data RL.work hw))
    (hws3 : (ofPolicyShaved P).GateWorkspaceOK (step3 N (RL.data.grow 1) RL.scratch RL.flag))
    (hws4 : (ofPolicyShaved P).GateWorkspaceOK (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step2 N RL.data RL.work hw) hws2
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) hws2) ∧
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws3 0 ∧
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T0
        (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4)

/-- core with ADDED `_hsent`. -/
def sf_core_corrStmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (_hc : ctrl ∉ RL.scratch.ownedQubits)
    (_hcy : ctrl ∉ RL.data.active.qubits) (_hcw : ctrl ∉ RL.work.active.qubits)
    (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (_hscr : 2 ≤ regSize RL.scratch.active)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hctrl : ctrl ∈ RL.x.ownedQubits)
    -- ADDED (sentinel bound):
    (_hsent : layoutTop RL < sentinel)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws)

/-- modExp with ADDED `_hsent`. -/
def sf_modExp_corrStmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N : ℕ) (x : Reg)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hscr : 2 ≤ regSize RL.scratch.active) (_hx : ∀ q ∈ x.qubits, q ∈ RL.x.ownedQubits)
    -- ADDED (sentinel bound):
    (_hsent : layoutTop RL < sentinel)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws)

theorem sf_tIdle_not_mem (σ : KScopes) (p : KParams) (base : ℕ) (tHost : Option ℕ) :
    (runLayout σ p base tHost).tIdle ∉ (runLayout σ p base tHost).cat.qubits ∧
    (runLayout σ p base tHost).tIdle ∉ (runLayout σ p base tHost).car.qubits := by
  simp only [runLayout, KLayout.above, Reg.interval, List.mem_map, List.mem_range, not_exists, not_and]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> omega

theorem sf_grow_sub (e : ExtReg) (q : ℕ) (h : q ∈ (e.grow 1).active.qubits) : q ∈ e.ownedQubits := by
  simp only [ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, List.mem_append] at h
  simp only [ExtReg.ownedQubits, List.mem_append]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_take h)

theorem sf_active_sub (e : ExtReg) (q : ℕ) (h : q ∈ e.active.qubits) : q ∈ e.ownedQubits := by
  simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl h

theorem sf_scratchHost_mem (RL : Reference.ReferenceShorLayout) (h : 2 ≤ regSize RL.scratch.active) :
    scratchHost RL ∈ RL.scratch.active.qubits := by
  unfold scratchHost
  rcases hq : RL.scratch.active.qubits with _ | ⟨a, l⟩
  · simp [regSize, Reg.width, hq] at h
  · simp

theorem sf_site_aux (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ)
    (f : Form) (ctrl : Option ℕ) (x z : Reg)
    (hxz : List.Disjoint x.qubits z.qubits)
    (hxL : ∀ q ∈ x.qubits, q < layoutTop RL) (hzL : ∀ q ∈ z.qubits, q < layoutTop RL)
    (hc : ∀ c, ctrl = some c → c < layoutTop RL ∧ c ∉ x.qubits ∧ c ∉ z.qubits ∧ c ≠ scratchHost RL)
    (hs : ctrl.isSome = true → scratchHost RL < layoutTop RL ∧ scratchHost RL ∉ x.qubits ∧
      scratchHost RL ∉ z.qubits ∧ scratchHost RL ∈ T)
    (hTi : (j5Run σ p RL).lay.tIdle ∈ T) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T) :
    ProdHyps (f.config p (sf16r2_tc (j5Run σ p RL) ctrl)) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    ApartT (j5Run σ p RL).lay (sf16r2_tc (j5Run σ p RL) ctrl) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    sf16r2_tc (j5Run σ p RL) ctrl ∈ T ∧ (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T) ∧
    (j5Run σ p RL).lay.tFresh = false := by
  have hlay : (j5Run σ p RL).lay = runLayout σ p (layoutTop RL) (some (scratchHost RL)) := rfl
  have hge := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hti := sf_tIdle_not_mem σ p (layoutTop RL) (some (scratchHost RL))
  have hown : ∀ r : Reg, (ExtReg.ofReg r).ownedQubits = r.qubits := by
    intro r; simp [ExtReg.ofReg, ExtReg.ownedQubits, Reg.empty]
  have htc : sf16r2_tc (j5Run σ p RL) ctrl = if ctrl.isSome then scratchHost RL else
      (runLayout σ p (layoutTop RL) (some (scratchHost RL))).tIdle := by
    simp [sf16r2_tc, hlay, runLayout, KLayout.above]
  refine ⟨?_, ?_, ?_, hcar, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ExtReg.OwnedDisjoint, hown, hown]; exact hxz
    · intro c hcc
      obtain ⟨_, h1, h2, h3⟩ := hc c hcc
      refine ⟨by rw [hown]; exact h1, by rw [hown]; exact h2, ?_⟩
      show c ≠ sf16r2_tc (j5Run σ p RL) ctrl
      rw [htc]; simp [hcc, h3]
    · rw [hown]
      show sf16r2_tc (j5Run σ p RL) ctrl ∉ x.qubits
      rw [htc]
      by_cases hsm : ctrl.isSome = true
      · rw [ite_eq_left hsm]; exact (hs hsm).2.1
      · rw [ite_eq_right hsm]
        intro hm
        have := hxL _ hm
        have := (hge.2); omega
    · rw [hown]
      show sf16r2_tc (j5Run σ p RL) ctrl ∉ z.qubits
      rw [htc]
      by_cases hsm : ctrl.isSome = true
      · rw [ite_eq_left hsm]; exact (hs hsm).2.2.1
      · rw [ite_eq_right hsm]
        intro hm
        have := hzL _ hm
        have := (hge.2); omega
  · intro q hq
    rw [hlay]
    rcases hq with hq | hq | hq | hq
    · rw [hown] at hq
      have := hxL q hq
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hge.1 q (List.mem_append_left _ h); omega
      · have := hge.1 q (List.mem_append_right _ h); omega
    · rw [hown] at hq
      have := hzL q hq
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hge.1 q (List.mem_append_left _ h); omega
      · have := hge.1 q (List.mem_append_right _ h); omega
    · have := (hc q hq).1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hge.1 q (List.mem_append_left _ h); omega
      · have := hge.1 q (List.mem_append_right _ h); omega
    · rw [htc] at hq
      by_cases hsm : ctrl.isSome = true
      · rw [ite_eq_left hsm] at hq
        have := (hs hsm).1
        subst hq
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hge.1 _ (List.mem_append_left _ h); omega
        · have := hge.1 _ (List.mem_append_right _ h); omega
      · rw [ite_eq_right hsm] at hq
        subst hq
        exact hti
  · rw [htc]
    by_cases hsm : ctrl.isSome = true
    · rw [ite_eq_left hsm]; exact (hs hsm).2.2.2
    · rw [ite_eq_right hsm]; exact hTi
  · simp [hlay, runLayout, KLayout.above]

theorem sf_grow_sup (e : ExtReg) (q : ℕ) (h : q ∈ e.active.qubits) : q ∈ (e.grow 1).active.qubits := by
  simp only [ExtReg.grow, Reg.append, List.mem_append]; exact Or.inl h

theorem sf_site_facts_corr : sf_site_facts_corrStmt := by
  intro σ p hσ RL hl hW hscr N hwm hs4 T hT hH ctrl hc x z s f hsite hsf
  have hfit : LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay := sf_N8_layoutFits σ p hσ _ _ s f hsf
  have hhost := sf_scratchHost_mem RL hscr
  have hLh : scratchHost RL < layoutTop RL :=
    sf_layoutTop_gt RL _ (Or.inr (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hhost)))))
  have hTi : (j5Run σ p RL).lay.tIdle ∈ T := hT (Or.inl (Or.inr rfl))
  have hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T := fun q hq => hT (Or.inl (Or.inl (Or.inr hq)))
  have hTh : scratchHost RL ∈ T := hH hhost
  have hLd : ∀ q ∈ (RL.data.grow 1).active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (sf_grow_sub _ _ hq)))
  have hLw : ∀ q ∈ RL.work.active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hq))))
  have hLs : ∀ q ∈ RL.scratch.active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hq)))))
  have hDW : List.Disjoint (RL.data.grow 1).active.qubits RL.work.active.qubits :=
    fun q h1 h2 => hs4.data_work_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hDS : List.Disjoint (RL.data.grow 1).active.qubits RL.scratch.active.qubits :=
    fun q h1 h2 => hs4.data_scratch_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hWS : List.Disjoint RL.work.active.qubits RL.scratch.active.qubits :=
    fun q h1 h2 => hs4.work_scratch_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hXD : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ (RL.data.grow 1).active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_data_disjoint hc (h ▸ sf_grow_sub _ _ hq)
  have hXW : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ RL.work.active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_work_disjoint hc (h ▸ sf_active_sub _ _ hq)
  have hXS : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ RL.scratch.active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_scratch_disjoint hc (h ▸ sf_active_sub _ _ hq)
  have hXL : ∀ c ∈ RL.x.ownedQubits, c < layoutTop RL := fun c hc =>
    sf_layoutTop_gt RL c (Or.inl hc)
  have hDd : ∀ q ∈ RL.data.active.qubits, q ∈ (RL.data.grow 1).active.qubits := sf_grow_sup _
  simp only [j5Classifier] at hsite
  rcases ctrl with _ | c
  · -- uncontrolled
    simp only at hsite
    split_ifs at hsite with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      exact ⟨hfit, fun _ => ⟨hW.2.2.2.1, hW.2.2.1⟩,
        sf_site_aux σ p RL T f none _ _ hDW.symm hLw hLd (by simp) (by simp) hTi hcar⟩
    · obtain ⟨rfl, rfl⟩ := h2
      exact ⟨hfit, fun _ => ⟨hW.2.2.2.1, hW.2.2.2.2⟩,
        sf_site_aux σ p RL T f none _ _ hWS hLw hLs (by simp) (by simp) hTi hcar⟩
  · have hcx := hc c rfl
    simp only at hsite
    have hcs : c ≠ scratchHost RL := hXS c hcx _ hhost
    split_ifs at hsite with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      refine ⟨hfit, fun _ => ⟨hW.2.1, hW.2.2.2.1⟩, ?_⟩
      refine sf_site_aux σ p RL T f (some c) _ _ (fun q h1 h2 => hDW (hDd q h1) h2)
        (fun q hq => hLd q (hDd q hq)) hLw ?_ ?_ hTi hcar
      · intro c' hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hXL c hcx, fun h => hXD c hcx c (hDd c h) rfl, fun h => hXW c hcx c h rfl, hcs⟩
      · intro _
        exact ⟨hLh, fun h => hDS (hDd _ h) hhost, fun h => hWS h hhost, hTh⟩
    · obtain ⟨rfl, rfl⟩ := h2
      refine ⟨hfit, fun _ => ⟨hW.2.2.1, hW.2.2.2.1⟩, ?_⟩
      refine sf_site_aux σ p RL T f (some c) _ _ hDW hLd hLw ?_ ?_ hTi hcar
      · intro c' hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hXL c hcx, fun h => hXD c hcx c h rfl, fun h => hXW c hcx c h rfl, hcs⟩
      · intro _
        exact ⟨hLh, fun h => hDS h hhost, fun h => hWS h hhost, hTh⟩


section sf_helpers
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_leaf_macro (hmacro : sf16r2_KTrA_macro_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hG : macroArgs? G = some (ctrl, phi, x, z))
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T ctrl x z)
    (hsent : sentinel ∉ (sf_printed P G hws).lowFootprint) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T G hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) G hws) := by
  have hun : ∀ s, (j5Classifier RL).site ctrl x z = some s → (j5Run σ p RL).σ s = none →
      sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T G hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) G hws) := by
    intro s _ _
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proof P hP .bands (j5Run σ p RL) (j5Classifier RL) T G hws
      ctrl phi x z hG (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  cases hs : (j5Classifier RL).site ctrl x z with
  | none =>
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proof P hP .bands (j5Run σ p RL) (j5Classifier RL) T G hws
      ctrl phi x z hG (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  | some s =>
    cases hσ : (j5Run σ p RL).σ s with
    | none =>
      obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proof P hP .bands (j5Run σ p RL) (j5Classifier RL) T G hws
        ctrl phi x z hG (fun s' hs' => by rw [hs] at hs'; cases hs'; exact hσ) hsent
      rw [hb]; exact h0
    | some f =>
      obtain ⟨hfit, hw, hph, hap, hS1, hS2, htF⟩ := F s f hs hσ
      exact hmacro P hP .bands (j5Run σ p RL) (j5Classifier RL) rfl T G hws ctrl phi x z hG s hs f hσ hfit hw hph hap
        ⟨hS1, hS2⟩ htF

theorem sf_leaf_qft (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (r : ExtReg)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (hfit : ∀ s f, (j5Classifier RL).qft r = some s → σ s = some f →
      LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay)
    (hSize : regSize r.active < bigMstar)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧ q ∉ (j5Run σ p RL).lay.car.qubits ∧
      q ≠ (j5Run σ p RL).lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T) ∧
      (j5Run σ p RL).lay.tIdle ∈ T)
    (hr : ∀ q ∈ r.active.qubits, q ∉ T)
    (hsent : sentinel ∉ (sf_printed P (Gate.QFT r) hws).lowFootprint) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (Gate.QFT r) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) hws) := by
  cases hs : (j5Classifier RL).qft r with
  | none =>
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_qft_unkicked_proof P .bands (j5Run σ p RL) (j5Classifier RL) T r hws
      (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  | some s =>
    cases hσ : (j5Run σ p RL).σ s with
    | none =>
      obtain ⟨h0, hb⟩ := sf16r2_KTrA_qft_unkicked_proof P .bands (j5Run σ p RL) (j5Classifier RL) T r hws
        (fun s' hs' => by rw [hs] at hs'; cases hs'; exact hσ) hsent
      rw [hb]; exact h0
    | some f =>
      exact hqft P hP .bands (j5Run σ p RL) (j5Classifier RL) rfl T r hws s hs f hσ (hfit s f hs hσ) hSize hApart hS hr

end sf_helpers

inductive sf_HC : Gate → Prop
  | id : sf_HC Gate.id
  | cons (q : ℕ) {V : Gate} : sf_HC V → sf_HC (Gate.H q ;; V)

theorem sf_HC_Hreg (r : Reg) : sf_HC (H_reg r) := by
  unfold H_reg
  have key : ∀ (l : List ℕ) (acc : Gate), sf_HC acc →
      sf_HC (l.foldl (fun acc q => Gate.H q ;; acc) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q l ih => intro acc h; exact ih _ (sf_HC.cons q h)
  exact key _ _ sf_HC.id

theorem sf_macroArgs_seq_none (U V : Gate) (h : ∀ r n, U ≠ Gate.zeroExtend r n) : macroArgs? (U ;; V) = none := by
  cases U <;> first | rfl | exact absurd rfl (h _ _)

theorem sf_HC_K (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) :
    ∀ (G : Gate), sf_HC G → ∀ (hws : (ofPolicyShaved P).GateWorkspaceOK G),
      lowerGateK P t (ofPolicyShaved P) k rho cls G hws = sf_printed P G hws ∧
      ledgerUnits (lowerGateK P t (ofPolicyShaved P) k rho cls G hws) = 0 := by
  intro G h
  induction h with
  | id => intro hws; exact ⟨rfl, by simp [lowerGateK, ledgerUnits, PhaseProductLowerer.lowerGate]⟩
  | cons q hV ih =>
    intro hws
    rename_i V
    have hm : macroArgs? (Gate.H q ;; V) = none := rfl
    obtain ⟨ih1, ih2⟩ := ih hws.2
    rw [sf16r2_lowerGateK_seq P t k rho cls _ _ hws hm, sf16r2_printed_seq P _ _ hws hm]
    have hH : lowerGateK P t (ofPolicyShaved P) k rho cls (Gate.H q) hws.1 = sf_printed P (Gate.H q) hws.1 := rfl
    refine ⟨by rw [hH, ih1], ?_⟩
    have hH0 : ledgerUnits (lowerGateK P t (ofPolicyShaved P) k rho cls (Gate.H q) hws.1) = 0 := by
      simp [lowerGateK, ledgerUnits, PhaseProductLowerer.lowerGate]
    simp only [ledgerUnits, hH0, ih2, add_zero]



section sf_helpers2
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_sentinel_not_foot (P : ShorLoweringPolicy) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (L : ℕ) (hL : L < sentinel) (hG : ∀ q ∈ G.qubitSupport, q < L) :
    sentinel ∉ (sf_printed P G hws).lowFootprint := by
  intro h
  have := sf_N7_printed_footprint P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) (Finset.mem_coe.2 h)
  have h2 := hG _ (sf16r2_fba_support G this)
  omega

theorem sf_printed_eval (P : ShorLoweringPolicy) (hP : P.Admissible) {S : Set ℕ} {G : Gate}
    (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (hTr : AFP12.sf_Tr qs (ofPolicyShaved P) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws))
    (w : qs.State) (hCl : AFP12.sf_Cl qs S w) (hc : (ofPolicyShaved P).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) (sf_printed P G hws) w = qs.eval G w := by
  refine ⟨lowerGate_correctness qs (ofPolicyShaved P) hP G hws w hc, ?_⟩
  obtain ⟨c', e⟩ := hTr w hCl hc
  exact (lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w c').trans e

theorem sf_seq3_inv (P : ShorLoweringPolicy) (hP : P.Admissible) {S A A1 : Set ℕ} (hSA : S ⊆ A) (hAA1 : A ⊆ A1)
    (G1 G2 G3 : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; (G2 ;; G3)))
    (hTr1 : AFP12.sf_Tr qs (ofPolicyShaved P) S G1 (AF.fullBoardAF 1 G1) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1))
    (hTr2 : AFP12.sf_Tr qs (ofPolicyShaved P) S G2 (AF.fullBoardAF 1 G2) hws.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2.1))
    (hPr1 : AFP12.sf_Pres qs A G1) (hPr2 : AFP12.sf_Pres qs A G2) :
    (∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G2 hws.2.1
          (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w)) ∧
    (∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs A
          (LowerGateClass.evalL (qs := qs) (sf_printed P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w)) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G3 hws.2.2
          (LowerGateClass.evalL (qs := qs) (sf_printed P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w))) := by
  have mono : ∀ {B C : Set ℕ}, B ⊆ C → ∀ w : qs.State, AFP12.sf_Cl qs C w → AFP12.sf_Cl qs B w :=
    fun hBC w hw => AFP12.sf_cl_mono (fun b hb q hq => hb q (hBC hq)) hw
  have step1 : ∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
      AFP12.sf_Cl qs A w ∧ AFP12.sf_Cl qs A (qs.eval G1 w) ∧
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G1 hws.1) w = qs.eval G1 w ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w = qs.eval G1 w := by
    intro w h1 hW
    have hA := mono hAA1 w h1
    obtain ⟨e1, e2⟩ := sf_printed_eval P hP hws.1 hTr1 w (mono hSA w hA) hW.1
    exact ⟨hA, AFP12.sf_pres_cl hPr1 hA, e1, e2⟩
  refine ⟨fun w h1 hW => ?_, fun w h1 hW => ?_⟩
  · obtain ⟨hA, hA1, e1, e2⟩ := step1 w h1 hW
    have := hW.2.1
    rw [e1] at this
    rw [e2]
    exact ⟨hA1, this⟩
  · obtain ⟨hA, hA1, e1, e2⟩ := step1 w h1 hW
    have h2 := hW.2
    rw [e1] at h2
    obtain ⟨f1, f2⟩ := sf_printed_eval P hP hws.2.1 hTr2 (qs.eval G1 w) (mono hSA _ hA1) h2.1
    have h3 := h2.2
    rw [f1] at h3
    rw [e2, f2]
    exact ⟨AFP12.sf_pres_cl hPr2 hA1, h3⟩

end sf_helpers2


section sf_hcq_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_macroArgs_cppu (ctrl : ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    macroArgs? (Gate.CPhaseProdUsing ctrl phi x z ws) = some (some ctrl, phi, x, z) := by
  simp [Gate.CPhaseProdUsing, macroArgs?, Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt,
    ExtReg.withReserve]

theorem sf_hcq (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (ctrl : ℕ) (phi : Angle)
    {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hzT : ∀ q ∈ z.qubits, q ∉ T2) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ z.qubits)
    (hfoot1 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg z).qubitSupport)
    (hfoot2 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.CPhaseProdUsing ctrl phi x z ws).qubitSupport)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T2 (some ctrl) x z)
    (hfitQ : ∀ s f, (j5Classifier RL).qft ws.zExt = some s → σ s = some f →
      LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay)
    (hSize : regSize ws.zExt.active < bigMstar)
    (hApart : ∀ q ∈ ws.zExt.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧
      q ∉ (j5Run σ p RL).lay.car.qubits ∧ q ≠ (j5Run σ p RL).lay.tIdle)
    (hres : ∀ q ∈ ws.zExt.reserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)))
    (hsent2 : sentinel ∉ (sf_printed P (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1).lowFootprint)
    (hsentQ : sentinel ∉ (sf_printed P (Gate.QFT ws.zExt) hws.2.2).lowFootprint) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T
      (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws) := by
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hmac2 : macroArgs? (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h)
  have hmac1 : macroArgs? (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) = none :=
    sf_macroArgs_seq_none _ _ (AFP12.sf_Hreg_ne_zE z)
  have hb1 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws hmac1).1
  have hb2 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws.2 hmac2).1
  obtain ⟨hHK, hHL⟩ := sf_HC_K P .bands k 1 cls _ (sf_HC_Hreg z) hws.1
  have hbH : sf_budget P .bands k 1 cls (H_reg z) hws.1 = 0 := by
    unfold sf_budget
    have := (sf_HC_K P .bands (k.withMode .ledger) 1 cls _ (sf_HC_Hreg z) hws.1).2
    rw [this]; simp [epsOf]
  have h1 : sf16r2_KTrA qs P .bands k 1 cls T (H_reg z) hws.1 0 :=
    sf16r2_KTrA_of_eq P .bands k 1 cls T _ hws.1 hHK
  have h2 : sf16r2_KTrA qs P .bands k 1 cls T2 (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1
      (sf_budget P .bands k 1 cls (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1) :=
    sf_leaf_macro hmacro P hP σ p RL T2 _ hws.2.1 (some ctrl) phi x z (sf_macroArgs_cppu ctrl phi ws) F hsent2
  have hQz : ∀ q ∈ T2 ∪ sf16r2_catSet k.lay, q ∉ ws.zExt.active.qubits := by
    rintro q (hq | hq)
    · exact fun hz => hzT q hz hq
    · exact hcatz q hq
  have hQ : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.QFT ws.zExt) := AFP12.sf_pres_QFT _ hQz
  have hQfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (Gate.QFT ws.zExt).qubitSupport := fun q hq hq' =>
    (hApart q hq').1 hq
  have h3' : sf16r2_KTrA qs P .bands k 1 cls T2 (Gate.QFT ws.zExt) hws.2.2
      (sf_budget P .bands k 1 cls (Gate.QFT ws.zExt) hws.2.2) :=
    sf_leaf_qft hqft P hP σ p RL T2 _ hws.2.2 hfitQ hSize hApart ⟨hres, hcar, htI⟩ hzT hsentQ
  have h3 : sf16r2_KTrA qs P .bands k 1 cls T2 (IQFT ws.zExt) hws.2.2
      (sf_budget P .bands k 1 cls (IQFT ws.zExt) hws.2.2) := by
    refine sf16r2_KTrA_adj P hP .bands k 1 cls T2 T2 (Gate.QFT ws.zExt) hws.2.2 _ h3' hQfoot ?_
    intro w hCl hW
    have hTr : AFP12.sf_Tr qs (ofPolicyShaved P) (T2 ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT ws.zExt))
        (AF.fullBoardAF 1 (Gate.adj (Gate.QFT ws.zExt))) hws.2.2
        (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2.2) :=
      AFP12.sf_Tr_fba_adj hP hws.2.2 hQ (AFP12.sf_Tr_fba_fix rfl _)
    obtain ⟨_, e2⟩ := sf_printed_eval P hP hws.2.2 hTr w hCl hW
    have e2' : LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj (Gate.QFT ws.zExt)) hws.2.2) w =
        qs.eval (Gate.adj (Gate.QFT ws.zExt)) w := e2
    rw [e2']
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hQ) hCl, hW⟩
  have hSA : T2 ⊆ T2 ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hAA : T2 ∪ sf16r2_catSet k.lay ⊆ T ∪ sf16r2_catSet k.lay := Set.union_subset_union_left _ hT2
  have hPr1 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (H_reg z) :=
    AFP12.sf_pres_Hreg (fun q hq => by
      rcases hq with hq | hq
      · exact fun hz => hzT q hz hq
      · exact hcatz q hq)
  have hPr2 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.CPhaseProdUsing ctrl phi x z ws) :=
    AFP12.sf_pres_cmacro _ _ _ _
  have hTr1 : AFP12.sf_Tr qs (ofPolicyShaved P) T2 (H_reg z) (AF.fullBoardAF 1 (H_reg z)) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1) :=
    AFP12.sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) z) _
  have hTr2 : AFP12.sf_Tr qs (ofPolicyShaved P) T2 (Gate.CPhaseProdUsing ctrl phi x z ws)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws)) hws.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2.1) :=
    AFP12.sf_Tr_cmacro P T2 ctrl phi ws hcx hcz hxS hzS _
  obtain ⟨hI2, hI3⟩ := sf_seq3_inv P hP hSA hAA _ _ _ hws hTr1 hTr2 hPr1 hPr2
  have := sf16r2_KTrA_seq3 P hP .bands k 1 cls T T2 T2 _ _ _ hws hmac1 hmac2 _ _ _ h1 h2 h3 hfoot1 hfoot2 hI2 hI3
  rw [hb1, hb2, hbH]
  convert this using 1
  ring

end sf_hcq_sec


theorem sf_cppu_support (ctrl : ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    ∀ q ∈ (Gate.CPhaseProdUsing ctrl phi x z ws).qubitSupport,
      q = ctrl ∨ q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits ∨ q ∈ z.qubits ∨ q ∈ ws.zReserve.qubits := by
  intro q hq
  simp only [Gate.CPhaseProdUsing, Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq,
    Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt, Gate.ExtReg.ownedQubits_grow,
    Readout.ownedQubits_withReserve, List.mem_append] at hq
  tauto


section sf_inst_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_hcq_inst (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (ctrl : ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hzW : z = RL.work.active) (hzr : ws.zReserve = RL.work.reserve)
    (hxo : ∀ q, q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits → q ∈ RL.data.ownedQubits)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hzT : ∀ q ∈ z.qubits, q ∉ T2) (hcx : ctrl ∉ x.qubits)
    (hcz : ctrl ∉ z.qubits)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hW : regSize RL.work.active < bigMstar) (hsent : layoutTop RL < sentinel)
    (hres : ∀ q ∈ RL.work.reserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T2 (some ctrl) x z)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T
      (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws) ∧
    (∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)).qubitSupport) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hworkO : ∀ q ∈ RL.work.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl hq)))
  have hworkA : ∀ q ∈ RL.work.active.qubits, q < layoutTop RL := fun q hq =>
    hworkO q (List.mem_append_left _ hq)
  have hworkR : ∀ q ∈ RL.work.reserve.qubits, q < layoutTop RL := fun q hq =>
    hworkO q (List.mem_append_right _ hq)
  have hdataO : ∀ q ∈ RL.data.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl hq))
  have hctrlL : ctrl < layoutTop RL := sf_layoutTop_gt RL ctrl (Or.inl hctrl)
  subst hzW
  have hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ RL.work.active.qubits := fun q hq hq' => by
    have := hcatge q hq; have := hworkA q hq'; omega
  have hsupp : ∀ q ∈ (Gate.CPhaseProdUsing ctrl phi x RL.work.active ws).qubitSupport, q < layoutTop RL := by
    intro q hq
    rcases sf_cppu_support ctrl phi ws q hq with h | h | h | h | h
    · exact h ▸ hctrlL
    · exact hdataO q (hxo q (Or.inl h))
    · exact hdataO q (hxo q (Or.inr h))
    · exact hworkA q h
    · exact hworkR q (hzr ▸ h)
  have hsuppQ : ∀ q ∈ (Gate.QFT ws.zExt).qubitSupport, q < layoutTop RL := by
    intro q hq
    have hq' : q ∈ ws.zExt.ownedQubits := hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq'
    rcases hq' with h | h
    · exact hworkA q h
    · exact hworkR q (hzr ▸ h)
  have hf1 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg RL.work.active).qubitSupport := by
    intro q hq hq'
    have := Readout.H_reg_qubitSupport _ hq'
    exact hcatz q hq this
  have hf2 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits,
      q ∉ (Gate.CPhaseProdUsing ctrl phi x RL.work.active ws).qubitSupport := by
    intro q hq hq'
    have := hsupp q hq'
    have := hcatge q hq; omega
  refine ⟨?_, ?_⟩
  swap
  · intro q hq hq'
    simp only [Gate.qubitSupport, IQFT, Set.mem_union] at hq'
    rcases hq' with h | h | h
    · exact hf1 q hq h
    · exact hf2 q hq h
    · have := hsuppQ q h; have := hcatge q hq; omega
  refine sf_hcq hmacro hqft P hP σ p RL ctrl phi ws T T2 hT2 hzT hcx hcz hxS hzS hcatz hf1 hf2 F ?_ hW ?_ ?_ hcar htI hws
    ?_ ?_
  · intro s f hs hσs
    exact sf_N8_layoutFits σ p hσ (layoutTop RL) (some (scratchHost RL)) s f hσs
  · intro q hq
    have hq' : q ∈ ws.zExt.ownedQubits := hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq'
    have hlt : q < layoutTop RL := by
      rcases hq' with h | h
      · exact hworkA q h
      · exact hworkR q (hzr ▸ h)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hcatge q h; omega
    · have := hcarge q h; omega
    · have := htIge; omega
  · intro q hq
    simp only [Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve] at hq
    exact hres q (hzr ▸ hq)
  · exact sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsupp
  · exact sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsuppQ

end sf_inst_sec


theorem sf_F_shrink (RL : Reference.ReferenceShorLayout) (k : KRun) (T : Set ℕ) (ctrl : Option ℕ) (x z : Reg)
    (F : sf16r2_SiteFacts RL k T ctrl x z) (hcar : ∀ q ∈ k.lay.car.qubits, q ∉ z.qubits) :
    sf16r2_SiteFacts RL k {q | q ∈ T ∧ q ∉ z.qubits} ctrl x z := by
  intro s f hs hf
  obtain ⟨a, b, c, d, e, g, h⟩ := F s f hs hf
  refine ⟨a, b, c, d, ⟨e, ?_⟩, fun q hq => ⟨g q hq, hcar q hq⟩, h⟩
  intro hz
  apply c.2.2.2
  show sf16r2_tc k ctrl ∈ (ExtReg.ofReg z).ownedQubits
  exact List.mem_append_left _ hz

theorem sf_T2_facts (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ)
    (hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T) (hown : ExtReg.OwnedDisjoint RL.data RL.work) :
    (∀ q, q ∈ (RL.data.reserve.drop 1).qubits ∨ q ∈ RL.work.reserve.qubits →
      q ∈ {q | q ∈ T ∧ q ∉ RL.work.active.qubits}) ∧
    (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ {q | q ∈ T ∧ q ∉ RL.work.active.qubits}) ∧
    ((j5Run σ p RL).lay.tIdle ∈ {q | q ∈ T ∧ q ∉ RL.work.active.qubits}) ∧
    (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∉ RL.work.active.qubits) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hworkA : ∀ q ∈ RL.work.active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hq))))
  have hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∉ RL.work.active.qubits := fun q hq hq' => by
    have := hge.1 q (List.mem_append_right _ hq); have := hworkA q hq'; omega
  refine ⟨fun q hq => ⟨hT (Or.inl (Or.inl (Or.inl (Or.inl ?_)))), AFP12.sf_S'_notin_work hown q hq⟩, fun q hq => ⟨hT ?_, hcar q hq⟩,
    ⟨hT ?_, fun hq' => ?_⟩, hcar⟩
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · have := hge.2; have := hworkA _ hq'; omega

theorem sf_cat_not_work (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) :
    ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ RL.work.active.qubits := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  intro q hq hq'
  have := hge.1 q (List.mem_append_left _ hq)
  have := sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hq'))))
  omega


theorem sf_ppu_support (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    ∀ q ∈ (Gate.PhaseProdUsing phi x z ws).qubitSupport,
      q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits ∨ q ∈ z.qubits ∨ q ∈ ws.zReserve.qubits := by
  intro q hq
  simp only [Gate.PhaseProdUsing, Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq,
    Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt, Gate.ExtReg.ownedQubits_grow,
    Readout.ownedQubits_withReserve, List.mem_append] at hq
  tauto

theorem sf_T2_facts_gen (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ)
    (hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T) (W : Reg) (hWl : ∀ q ∈ W.qubits, q < layoutTop RL)
    (hS'W : ∀ q, q ∈ (RL.data.reserve.drop 1).qubits ∨ q ∈ RL.work.reserve.qubits → q ∉ W.qubits) :
    (∀ q, q ∈ (RL.data.reserve.drop 1).qubits ∨ q ∈ RL.work.reserve.qubits → q ∈ {q | q ∈ T ∧ q ∉ W.qubits}) ∧
    (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ {q | q ∈ T ∧ q ∉ W.qubits}) ∧
    ((j5Run σ p RL).lay.tIdle ∈ {q | q ∈ T ∧ q ∉ W.qubits}) ∧
    (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∉ W.qubits) ∧
    (∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ W.qubits) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∉ W.qubits := fun q hq hq' => by
    have := hge.1 q (List.mem_append_right _ hq); have := hWl q hq'; omega
  refine ⟨fun q hq => ⟨hT (Or.inl (Or.inl (Or.inl (Or.inl ?_)))), hS'W q hq⟩, fun q hq => ⟨hT ?_, hcar q hq⟩,
    ⟨hT ?_, fun hq' => ?_⟩, hcar, fun q hq hq' => ?_⟩
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · have := hge.2; have := hWl _ hq'; omega
  · have := hge.1 q (List.mem_append_left _ hq); have := hWl q hq'; omega

section sf_qpq_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_macroArgs_ppu (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    macroArgs? (Gate.PhaseProdUsing phi x z ws) = some (none, phi, x, z) := by
  simp [Gate.PhaseProdUsing, macroArgs?, Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt,
    ExtReg.withReserve]

theorem sf_qpq_inst (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hlt : ∀ q, q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits ∨ q ∈ z.qubits ∨ q ∈ ws.zReserve.qubits →
      q < layoutTop RL)
    (hsent : layoutTop RL < sentinel) (hzT : ∀ q ∈ z.qubits, q ∉ T2)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hSize : regSize z < bigMstar)
    (hres : ∀ q ∈ ws.zReserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T2 none x z)
    (hws : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt))) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T
      (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) hws) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ z.qubits := fun q hq hq' => by
    have := hcatge q hq; have := hlt q (Or.inr (Or.inr (Or.inl hq'))); omega
  have hsupp : ∀ q ∈ (Gate.PhaseProdUsing phi x z ws).qubitSupport, q < layoutTop RL := fun q hq =>
    hlt q (sf_ppu_support phi ws q hq)
  have hzo : ∀ q ∈ ws.zExt.ownedQubits, q < layoutTop RL := by
    intro q hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq
    rcases hq with h | h
    · exact hlt q (Or.inr (Or.inr (Or.inl h)))
    · exact hlt q (Or.inr (Or.inr (Or.inr h)))
  have hsuppQ : ∀ q ∈ (Gate.QFT ws.zExt).qubitSupport, q < layoutTop RL := fun q hq => hzo q hq
  have hApart : ∀ q ∈ ws.zExt.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧
      q ∉ (j5Run σ p RL).lay.car.qubits ∧ q ≠ (j5Run σ p RL).lay.tIdle := by
    intro q hq
    have hlt' := hzo q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hcatge q h; omega
    · have := hcarge q h; omega
    · have := htIge; omega
  have hQfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.QFT ws.zExt).qubitSupport := fun q hq hq' =>
    (hApart q hq').1 hq
  have hPfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.PhaseProdUsing phi x z ws).qubitSupport :=
    fun q hq hq' => by have := hsupp q hq'; have := hcatge q hq; omega
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hmac2 : macroArgs? (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h)
  have hmac1 : macroArgs? (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hb1 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws hmac1).1
  have hb2 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws.2 hmac2).1
  have hfitQ : ∀ s f, cls.qft ws.zExt = some s → σ s = some f → LayoutFits (sf_relabel σ f) p k.lay :=
    fun s f _ hσs => sf_N8_layoutFits σ p hσ (layoutTop RL) (some (scratchHost RL)) s f hσs
  have hQz : ∀ q ∈ T2 ∪ sf16r2_catSet k.lay, q ∉ ws.zExt.active.qubits := by
    rintro q (hq | hq)
    · exact fun hz => hzT q hz hq
    · exact hcatz q hq
  have hQ : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.QFT ws.zExt) := AFP12.sf_pres_QFT _ hQz
  have hresQ : ∀ q ∈ ws.zExt.reserve.qubits, q ∈ T2 := fun q hq => hres q hq
  have hSizeQ : regSize ws.zExt.active < bigMstar := hSize
  have hzTQ : ∀ q ∈ ws.zExt.active.qubits, q ∉ T2 := hzT
  have h1' : sf16r2_KTrA qs P .bands k 1 cls T2 (Gate.QFT ws.zExt) hws.1
      (sf_budget P .bands k 1 cls (Gate.QFT ws.zExt) hws.1) :=
    sf_leaf_qft hqft P hP σ p RL T2 _ hws.1 hfitQ hSizeQ hApart ⟨hresQ, hcar, htI⟩ hzTQ
      (sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsuppQ)
  have h1 := sf16r2_KTrA_mono P .bands k 1 cls T2 T hT2 _ hws.1 _ _ le_rfl h1'
  have h2 : sf16r2_KTrA qs P .bands k 1 cls T2 (Gate.PhaseProdUsing phi x z ws) hws.2.1
      (sf_budget P .bands k 1 cls (Gate.PhaseProdUsing phi x z ws) hws.2.1) :=
    sf_leaf_macro hmacro P hP σ p RL T2 _ hws.2.1 none phi x z (sf_macroArgs_ppu phi ws) F
      (sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsupp)
  have h3' : sf16r2_KTrA qs P .bands k 1 cls T2 (Gate.QFT ws.zExt) hws.2.2
      (sf_budget P .bands k 1 cls (Gate.QFT ws.zExt) hws.2.2) :=
    sf_leaf_qft hqft P hP σ p RL T2 _ hws.2.2 hfitQ hSizeQ hApart ⟨hresQ, hcar, htI⟩ hzTQ
      (sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsuppQ)
  have h3 : sf16r2_KTrA qs P .bands k 1 cls T2 (IQFT ws.zExt) hws.2.2
      (sf_budget P .bands k 1 cls (IQFT ws.zExt) hws.2.2) := by
    refine sf16r2_KTrA_adj P hP .bands k 1 cls T2 T2 (Gate.QFT ws.zExt) hws.2.2 _ h3' hQfoot ?_
    intro w hCl hW
    have hTr : AFP12.sf_Tr qs (ofPolicyShaved P) (T2 ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT ws.zExt))
        (AF.fullBoardAF 1 (Gate.adj (Gate.QFT ws.zExt))) hws.2.2
        (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2.2) :=
      AFP12.sf_Tr_fba_adj hP hws.2.2 hQ (AFP12.sf_Tr_fba_fix rfl _)
    obtain ⟨_, e2⟩ := sf_printed_eval P hP hws.2.2 hTr w hCl hW
    have e2' : LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj (Gate.QFT ws.zExt)) hws.2.2) w =
        qs.eval (Gate.adj (Gate.QFT ws.zExt)) w := e2
    rw [e2']
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hQ) hCl, hW⟩
  have hSA : T2 ⊆ T2 ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hAA : T2 ∪ sf16r2_catSet k.lay ⊆ T ∪ sf16r2_catSet k.lay := Set.union_subset_union_left _ hT2
  have hPr2 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.PhaseProdUsing phi x z ws) :=
    AFP12.sf_pres_macro _ _ _
  have hTr1 : AFP12.sf_Tr qs (ofPolicyShaved P) T2 (Gate.QFT ws.zExt) (AF.fullBoardAF 1 (Gate.QFT ws.zExt)) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1) :=
    AFP12.sf_Tr_fba_fix rfl _
  have hTr2 : AFP12.sf_Tr qs (ofPolicyShaved P) T2 (Gate.PhaseProdUsing phi x z ws)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws)) hws.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2.1) :=
    AFP12.sf_Tr_macro P T2 phi ws hxS hzS _
  obtain ⟨hI2, hI3⟩ := sf_seq3_inv P hP hSA hAA _ _ _ hws hTr1 hTr2 hQ hPr2
  have := sf16r2_KTrA_seq3 P hP .bands k 1 cls T T2 T2 _ _ _ hws hmac1 hmac2 _ _ _ h1 h2 h3 hQfoot hPfoot hI2 hI3
  rw [hb1, hb2]
  convert this using 1
  ring

end sf_qpq_sec


theorem sf_step3_K {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ)
    (N : ℕ) (d s : ExtReg) (flag : ℕ) (hws : (ofPolicyShaved P).GateWorkspaceOK (step3 N d s flag)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step3 N d s flag) hws 0 := by
  have hmac : macroArgs? (step3 N d s flag) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  refine sf16r2_KTrA_of_eq P .bands _ 1 _ T _ hws ?_
  exact (sf16r2_lowerGateK_seq P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.CmpGeConst N d s flag)
    (Gate.CSubConst N d s flag) hws hmac).trans
    (Eq.trans rfl (sf16r2_printed_seq P (Gate.CmpGeConst N d s flag) (Gate.CSubConst N d s flag) hws hmac).symm)



theorem sf_D_K (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (data work scratch : ExtReg) (hd : data.CanGrow 1)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (cmpLtNWDifference data work scratch hd)) :
    lowerGateK P t (ofPolicyShaved P) k rho cls (cmpLtNWDifference data work scratch hd) hws =
      sf_printed P (cmpLtNWDifference data work scratch hd) hws := by
  revert hws
  unfold cmpLtNWDifference
  intro hws
  rw [sf16r2_lowerGateK_seq P t k rho cls _ _ hws rfl, sf16r2_printed_seq P _ _ hws rfl,
    sf16r2_lowerGateK_seq P t k rho cls _ _ hws.2 rfl, sf16r2_printed_seq P _ _ hws.2 rfl,
    sf16r2_lowerGateK_seq P t k rho cls _ _ hws.2.2 rfl, sf16r2_printed_seq P _ _ hws.2.2 rfl]
  rfl

section sf_step4_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

omit [LowerGateClass qs] in
theorem sf_pres_mono' {S A : Set ℕ} (h : S ⊆ A) {U : Gate} (hP : AFP12.sf_Pres qs A U) :
    AFP12.sf_Pres qs S U := fun b => AFP12.sf_cl_mono (fun _b' hb' q hq => hb' q (h hq)) (hP b)

theorem sf_seq2_inv (P : ShorLoweringPolicy) (hP : P.Admissible) {S A : Set ℕ} (hSA : S ⊆ A)
    (G1 G2 : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; G2))
    (hTr1 : AFP12.sf_Tr qs (ofPolicyShaved P) S G1 (AF.fullBoardAF 1 G1) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1)) (hPr1 : AFP12.sf_Pres qs A G1) :
    ∀ w : qs.State, AFP12.sf_Cl qs A w → (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; G2) hws w →
      AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w) ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs G2 hws.2
        (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w) := by
  intro w hA hW
  obtain ⟨e1, e2⟩ := sf_printed_eval P hP hws.1 hTr1 w
    (AFP12.sf_cl_mono (fun b hb q hq => hb q (hSA hq)) hA) hW.1
  have h2 := hW.2
  rw [e1] at h2
  rw [e2]
  exact ⟨AFP12.sf_pres_cl hPr1 hA, h2⟩

theorem sf_adj_inv (P : ShorLoweringPolicy) (hP : P.Admissible) {S A : Set ℕ} (hSA : S ⊆ A) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (hPr : AFP12.sf_Pres qs A G)
    (hTr : AFP12.sf_Tr qs (ofPolicyShaved P) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws)) :
    ∀ w : qs.State, AFP12.sf_Cl qs A w → (ofPolicyShaved P).GateWorkspaceCleanState qs (Gate.adj G) hws w →
      AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj G) hws) w) ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs G hws
        (LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj G) hws) w) := by
  intro w hA hW
  have hTrA := AFP12.sf_Tr_fba_adj hP hws (sf_pres_mono' hSA hPr) hTr
  obtain ⟨_, e2⟩ := sf_printed_eval P hP (G := Gate.adj G) hws hTrA w
    (AFP12.sf_cl_mono (fun b hb q hq => hb q (hSA hq)) hA) hW
  rw [e2]
  exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hPr) hA, hW⟩

end sf_step4_sec


section sf_step4b
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_step4_K (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (T0 : Set ℕ)
    (hT0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T0)
    (F4 : sf16r2_SiteFacts RL (j5Run σ p RL) T0 none RL.work.active RL.scratch.active)
    (hW : sf_widthsOK RL) (hsent : layoutTop RL < sentinel)
    (hws4 : (ofPolicyShaved P).GateWorkspaceOK (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T0
      (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hscrO : ∀ q ∈ RL.scratch.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl hq))))
  have hworkO : ∀ q ∈ RL.work.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl hq)))
  have hflagL : RL.flag < layoutTop RL := sf_layoutTop_gt RL _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hnS : ∀ q ∈ AFP12.sf_S RL.data RL.work RL.scratch, q ∉ RL.scratch.active.qubits := by
    intro q hq hqa
    rcases hq with h | h | h
    · exact hs4.data_scratch_disjoint (AFP12.sf_mem_grow_owned h) (List.mem_append_left _ hqa)
    · exact hs4.work_scratch_disjoint (List.mem_append_right _ h) (List.mem_append_left _ hqa)
    · exact RL.scratch.active_reserve_disjoint hqa h
  have hnF : RL.flag ∉ AFP12.sf_S RL.data RL.work RL.scratch := by
    rintro (h | h | h)
    · exact hs4.flag_not_data (AFP12.sf_mem_grow_owned h)
    · exact hs4.flag_not_work (List.mem_append_right _ h)
    · exact hs4.flag_not_scratch (List.mem_append_right _ h)
  set Tm : Set ℕ := AFP12.sf_S RL.data RL.work RL.scratch ∪ {q | q ∈ (j5Run σ p RL).lay.car.qubits} ∪
    {(j5Run σ p RL).lay.tIdle} with hTm
  have hTmT0 : Tm ⊆ T0 := fun q hq => hT0 (Or.inl hq)
  have hnA : ∀ q ∈ Tm ∪ sf16r2_catSet (j5Run σ p RL).lay, q ∉ RL.scratch.active.qubits := by
    rintro q (((hq | hq) | hq) | hq) hqa
    · exact hnS q hq hqa
    · have := hcarge q hq; have := hscrO q (List.mem_append_left _ hqa); omega
    · have : q = (j5Run σ p RL).lay.tIdle := hq
      have := htIge; have := hscrO q (List.mem_append_left _ hqa); omega
    · have := hcatge q hq; have := hscrO q (List.mem_append_left _ hqa); omega
  have hnFA : ∀ q ∈ Tm ∪ sf16r2_catSet (j5Run σ p RL).lay, q ≠ RL.flag := by
    rintro q (((hq | hq) | hq) | hq) hqf
    · exact hnF (hqf ▸ hq)
    · have := hcarge q hq; omega
    · have : q = (j5Run σ p RL).lay.tIdle := hq
      have := htIge; omega
    · have := hcatge q hq; omega
  have hsupp4 : ∀ q ∈ (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4).qubitSupport, q < layoutTop RL := by
    intro q hq
    have h1 : q ∈ (CmodMulInPlaceCore 0 N RL.flag RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := by
      simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]
      exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    have h2 := Readout.cmodMul_qubitSupport 0 N hw hs4 h1
    refine sf_layoutTop_gt RL q ?_
    rcases h2 with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have F4m : sf16r2_SiteFacts RL (j5Run σ p RL) Tm none RL.work.active RL.scratch.active := by
    intro s f hs hf
    obtain ⟨a, b, c, d, -, -, h⟩ := F4 s f hs hf
    exact ⟨a, b, c, d, Or.inr rfl, fun q hq => Or.inl (Or.inr hq), h⟩
  revert hws4
  unfold step4 cmpLtNW
  intro hws4
  dsimp only
  set mul := fastConstMulInto N RL.work RL.scratch hs4.mulWorkspace with hmul
  set diff := cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow with hdiff
  set sgn := cmpLtNWSignQubit RL.scratch
    (hs4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)) with hsgn
  have hsuppAll : ∀ q, q ∈ mul.qubitSupport ∨ q ∈ diff.qubitSupport ∨ q ∈ (Gate.CNOT sgn RL.flag).qubitSupport →
      q < layoutTop RL := by
    intro q h
    apply hsupp4 q
    show q ∈ (mul ;; (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)))).qubitSupport
    simp only [Gate.qubitSupport, Set.mem_union]
    tauto
  have hfootOf : ∀ G : Gate, (∀ q ∈ G.qubitSupport, q < layoutTop RL) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ G.qubitSupport := fun G hG q hq hq' => by
    have := hG q hq'; have := hcatge q hq; omega
  have hlM := hsuppAll
  -- mul
  have hlt : ∀ q, q ∈ RL.work.active.qubits ∨ q ∈ hs4.mulWorkspace.xReserve.qubits ∨
      q ∈ RL.scratch.active.qubits ∨ q ∈ hs4.mulWorkspace.zReserve.qubits → q < layoutTop RL := by
    rintro q (h | h | h | h)
    · exact hworkO q (List.mem_append_left _ h)
    · rw [hs4.mul_xReserve_eq] at h; exact hworkO q (List.mem_append_right _ h)
    · exact hscrO q (List.mem_append_left _ h)
    · rw [hs4.mul_zReserve_eq] at h; exact hscrO q (List.mem_append_right _ h)
  have hxS : ∀ q ∈ (hs4.mulWorkspace.xExt.newBits 1).qubits, q ∈ Tm := by
    intro q hq
    rw [AFP12.sf_mulWorkspace_xExt_newBits hs4] at hq
    exact Or.inl (Or.inl (Or.inr (Or.inl (List.mem_of_mem_take hq))))
  have hzS : ∀ q ∈ (hs4.mulWorkspace.zExt.newBits 1).qubits, q ∈ Tm := by
    intro q hq
    rw [AFP12.sf_mulWorkspace_zExt_newBits hs4] at hq
    exact Or.inl (Or.inl (Or.inr (Or.inr (List.mem_of_mem_take hq))))
  have hMm := sf_qpq_inst hmacro hqft P hP σ p hσ RL ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ))
    hs4.mulWorkspace Tm Tm (fun q hq => hq) hlt hsent
    (fun q hq h => hnA q (Or.inl h) hq) hxS hzS hW.2.2.2.2
    (fun q hq => by rw [hs4.mul_zReserve_eq] at hq; exact Or.inl (Or.inl (Or.inr (Or.inr hq))))
    (fun q hq => Or.inl (Or.inr hq)) (Or.inr rfl) F4m hws4.1
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hM : sf16r2_KTrA qs P .bands k 1 cls Tm mul hws4.1 (sf_budget P .bands k 1 cls mul hws4.1) := hMm
  have hsD : sentinel ∉ (sf_printed P diff hws4.2.1).lowFootprint :=
    sf_sentinel_not_foot P _ _ (layoutTop RL) hsent (fun q hq => hsuppAll q (Or.inr (Or.inl hq)))
  have hD : sf16r2_KTrA qs P .bands k 1 cls Tm diff hws4.2.1 0 :=
    sf16r2_KTrA_of_eq P .bands k 1 cls Tm _ hws4.2.1 (sf_D_K P hP _ _ _ _ _ _ _ _ hws4.2.1)
  have hbD : sf_budget P .bands k 1 cls diff hws4.2.1 = 0 := by
    unfold sf_budget
    rw [sf_D_K P hP _ _ _ _ _ _ _ _ hws4.2.1, sf16r2_ledger_eq_zero _ hsD]
    simp [epsOf]
  have hsC : sentinel ∉ (sf_printed P (Gate.CNOT sgn RL.flag) hws4.2.2.1).lowFootprint :=
    sf_sentinel_not_foot P _ _ (layoutTop RL) hsent (fun q hq => hsuppAll q (Or.inr (Or.inr hq)))
  obtain ⟨hC, hbC⟩ := sf16r2_KTrA_atom_proof P hP .bands k cls Tm (Gate.CNOT sgn RL.flag) hws4.2.2.1
    (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl) hsC
  have hA1 : Tm ⊆ Tm ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hQsc : ∀ q ∈ Tm ∪ sf16r2_catSet k.lay, q ∉ hs4.mulWorkspace.zExt.active.qubits := hnA
  have hPrM : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) mul :=
    AFP12.sf_pres_seq (AFP12.sf_pres_QFT _ hQsc) (AFP12.sf_pres_seq (AFP12.sf_pres_macro _ _ _)
      (AFP12.sf_pres_adj (AFP12.sf_pres_QFT _ hQsc)))
  have hPrD : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) diff := by
    refine AFP12.sf_pres_of_write (by simp [hdiff, cmpLtNWDifference, Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [hdiff, cmpLtNWDifference, Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false,
      false_or, or_false] at hw
    rcases hw with hw | hw
    · exact hnA q hq hw
    · exact hnA q hq hw
  have hPrC : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) (Gate.CNOT sgn RL.flag) := by
    refine AFP12.sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hw
    exact hnFA q hq hw
  have hTrM : AFP12.sf_Tr qs (ofPolicyShaved P) Tm mul (AF.fullBoardAF 1 mul) hws4.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws4.1) :=
    AFP12.sf_Tr_qpq hP hs4.mulWorkspace.zExt (AFP12.sf_pres_QFT hs4.mulWorkspace.zExt (fun q hq => hnA q (Or.inl hq)))
      ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) hs4.mulWorkspace hxS hzS hws4.1
  have hTrD : AFP12.sf_Tr qs (ofPolicyShaved P) Tm diff (AF.fullBoardAF 1 diff) hws4.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws4.2.1) :=
    AFP12.sf_Tr_fba_fix (AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _) _
  have hTrC : AFP12.sf_Tr qs (ofPolicyShaved P) Tm (Gate.CNOT sgn RL.flag) (AF.fullBoardAF 1 (Gate.CNOT sgn RL.flag))
      hws4.2.2.1 (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws4.2.2.1) :=
    AFP12.sf_Tr_fba_fix rfl _
  have hfD := hfootOf diff (fun q hq => hsuppAll q (Or.inr (Or.inl hq)))
  have hfM := hfootOf mul (fun q hq => hsuppAll q (Or.inl hq))
  have hfC := hfootOf (Gate.CNOT sgn RL.flag) (fun q hq => hsuppAll q (Or.inr (Or.inr hq)))
  have hDa : sf16r2_KTrA qs P .bands k 1 cls Tm (†diff) hws4.2.2.2.1 0 :=
    sf16r2_KTrA_adj P hP .bands k 1 cls Tm Tm diff hws4.2.1 0 hD hfD
      (sf_adj_inv P hP hA1 diff hws4.2.1 hPrD hTrD)
  have hMa : sf16r2_KTrA qs P .bands k 1 cls Tm (†mul) hws4.2.2.2.2 (sf_budget P .bands k 1 cls mul hws4.1) :=
    sf16r2_KTrA_adj P hP .bands k 1 cls Tm Tm mul hws4.1 _ hM hfM
      (sf_adj_inv P hP hA1 mul hws4.1 hPrM hTrM)
  have hTrDa : AFP12.sf_Tr qs (ofPolicyShaved P) Tm (†diff) (AF.fullBoardAF 1 (†diff)) hws4.2.2.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws4.2.2.2.1) :=
    AFP12.sf_Tr_fba_adj hP hws4.2.2.2.1 (sf_pres_mono' hA1 hPrD) hTrD
  have hm3 : macroArgs? (†diff ;; †mul) = none := sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hX3 := sf16r2_KTrA_seq P hP .bands k 1 cls Tm Tm (†diff) (†mul) hws4.2.2.2 hm3 0 _ hDa hMa hfD
    (sf_seq2_inv P hP hA1 (†diff) (†mul) hws4.2.2.2 hTrDa (AFP12.sf_pres_adj hPrD))
  have hm2 : macroArgs? (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hX2 := sf16r2_KTrA_seq P hP .bands k 1 cls Tm Tm (Gate.CNOT sgn RL.flag) (†diff ;; †mul) hws4.2.2 hm2 0 _ hC hX3 hfC
    (sf_seq2_inv P hP hA1 (Gate.CNOT sgn RL.flag) (†diff ;; †mul) hws4.2.2 hTrC hPrC)
  have hm1 : macroArgs? (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul))) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; rw [hdiff] at h; unfold cmpLtNWDifference at h; cases h)
  have hX1 := sf16r2_KTrA_seq P hP .bands k 1 cls Tm Tm diff (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)) hws4.2 hm1 0 _ hD hX2 hfD
    (sf_seq2_inv P hP hA1 diff _ hws4.2 hTrD hPrD)
  have hm0 : macroArgs? (mul ;; (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)))) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; rw [hmul] at h; unfold fastConstMulInto at h; cases h)
  have hX0 := sf16r2_KTrA_seq P hP .bands k 1 cls Tm Tm mul _ hws4 hm0 _ _ hM hX1 hfM
    (sf_seq2_inv P hP hA1 mul _ hws4 hTrM hPrM)
  have hb0 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws4 hm0).1
  have hb1 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws4.2 hm1).1
  have hb2 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws4.2.2 hm2).1
  have hb3 := (sf16r2_budget_seq_adj P .bands k 1 cls _ _ hws4.2.2.2 hm3).1
  refine sf16r2_KTrA_mono P .bands k 1 cls Tm T0 hTmT0 _ hws4 _ _ le_rfl ?_
  rw [hb0, hb1, hb2, hb3]
  convert hX0 using 1
  have e1 : sf_budget P .bands k 1 cls (†diff) hws4.2.2.2.1 = 0 := hbD
  have e2 : sf_budget P .bands k 1 cls (†mul) hws4.2.2.2.2 = sf_budget P .bands k 1 cls mul hws4.1 := rfl
  rw [e1, e2, hbD, hbC]

end sf_step4b

theorem sf_step234 (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) :
    sf_step234_corrStmt := by
  intro qs _ _ _ P hP σ p hσ RL N hw hs4 T T0 hT hT0 F2 F4 hW hsent hws2 hws3 hws4
  have hown := hw.2.2
  have hdl : ∀ q ∈ (RL.data.grow 1).active.qubits, q < layoutTop RL := fun q hq => by
    have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    refine sf_layoutTop_gt RL q (Or.inr (Or.inl ?_))
    rcases this with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  obtain ⟨hS', hcar2, htI2, hcarW, -⟩ := sf_T2_facts_gen σ p RL T hT _ hdl (AFP12.sf_S'_notin_grow hown)
  refine ⟨?_, sf_step3_K P σ p RL T N _ _ _ hws3, ?_⟩
  · exact sf_qpq_inst hmacro hqft P hP σ p hσ RL _ hw.step2Workspace T {q | q ∈ T ∧ q ∉ (RL.data.grow 1).active.qubits} (fun q hq => hq.1)
      (fun q hq => by
        rcases hq with hq | hq | hq | hq
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hq))))
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_right _ (by exact hq)))))
        · exact hdl q hq
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_right _
            (List.mem_of_mem_drop (by exact hq))))))
      hsent (fun q hq h => h.2 hq)
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      hW.2.2.1 (fun q hq => hS' q (Or.inl (by exact hq))) hcar2 htI2
      (sf_F_shrink _ _ _ _ _ _ F2 hcarW) hws2
  · exact sf_step4_K hmacro hqft P hP σ p hσ RL N hw hs4 T0 hT0 F4 hW hsent hws4


theorem sf_step15 (hmacro : sf16r2_KTrA_macro_Stmt) (hqft : sf16r2_KTrA_qft_Stmt) :
    sf_step15_corrStmt := by
  intro qs _ _ _ P hP σ p hσ RL c N ctrl k5 hw hcy hcw hcg T hT F1 F5 hW hsent hctrl hws1 hws5
  have hown := hw.2.2
  obtain ⟨hS', hcar2, htI2, hcarW⟩ := sf_T2_facts σ p RL T hT hown
  set T2 : Set ℕ := {q | q ∈ T ∧ q ∉ RL.work.active.qubits} with hT2def
  have hsub : T2 ⊆ T := fun q hq => hq.1
  have hzT : ∀ q ∈ RL.work.active.qubits, q ∉ T2 := fun q hq h => h.2 hq
  have hres : ∀ q ∈ RL.work.reserve.qubits, q ∈ T2 := fun q hq => hS' q (Or.inr hq)
  have hWw : regSize RL.work.active < bigMstar := hW.2.2.2.1
  have hcatz := sf_cat_not_work σ p RL
  refine ⟨?_, ?_⟩
  · exact (sf_hcq_inst hmacro hqft P hP σ p hσ RL ctrl ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ))
      hw.step1Workspace T T2 hsub rfl rfl
      (fun q hq => by
        rcases hq with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_of_mem_drop hq))
      hctrl hzT hcy hcw
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      hWw hsent hres hcar2 htI2 (sf_F_shrink _ _ _ _ _ _ F1 hcarW) hws1).1
  · have hinner := sf_hcq_inst hmacro hqft P hP σ p hσ RL ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
      hw.step5Workspace T2 T2 (fun q hq => hq) rfl rfl
      (fun q hq => by
        rcases hq with hq | hq
        · have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
            simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
          rcases this with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_of_mem_take h)
        · exact List.mem_append_right _ (List.mem_of_mem_drop hq))
      hctrl hzT hcg hcw
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      hWw hsent hres hcar2 htI2 (sf_F_shrink _ _ _ _ _ _ F5 hcarW) hws5
    obtain ⟨hK, hfoot⟩ := hinner
    have hxS' : ∀ q ∈ (hw.step5Workspace.xExt.newBits 1).qubits, q ∈ T2 :=
      fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq))
    have hzS' : ∀ q ∈ (hw.step5Workspace.zExt.newBits 1).qubits, q ∈ T2 :=
      fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq))
    have hPr : ∀ A : Set ℕ, (∀ q ∈ A, q ∉ RL.work.active.qubits) →
        AFP12.sf_Pres qs A (H_reg RL.work.active ;; (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
          (RL.data.grow 1).active RL.work.active hw.step5Workspace ;; IQFT hw.step5Workspace.zExt)) := by
      intro A hA
      exact AFP12.sf_pres_seq (AFP12.sf_pres_Hreg hA) (AFP12.sf_pres_seq (AFP12.sf_pres_cmacro _ _ _ _)
        (AFP12.sf_pres_IQFT _ hA))
    have hA2 : ∀ q ∈ T2, q ∉ RL.work.active.qubits := fun q hq => hq.2
    have hA3 : ∀ q ∈ T2 ∪ sf16r2_catSet (j5Run σ p RL).lay, q ∉ RL.work.active.qubits := by
      rintro q (hq | hq)
      · exact hq.2
      · exact hcatz q hq
    refine sf16r2_KTrA_adj P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) T T2
      (H_reg RL.work.active ;; (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
          (RL.data.grow 1).active RL.work.active hw.step5Workspace ;; IQFT hw.step5Workspace.zExt))
      hws5 _ hK hfoot ?_
    intro w hCl hWc
    have hCl2 : AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet (j5Run σ p RL).lay) w :=
      AFP12.sf_cl_mono (fun b hb q hq => hb q (by
        rcases hq with hq | hq
        · exact Or.inl hq.1
        · exact Or.inr hq)) hCl
    have hCl3 : AFP12.sf_Cl qs T2 w :=
      AFP12.sf_cl_mono (fun b hb q hq => hb q (Or.inl hq)) hCl2
    have hTr := AFP12.sf_Tr_hcq (qs := qs) hP RL.work.active (AFP12.sf_pres_Hreg hA2) ctrl
      ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) hw.step5Workspace hcg hcw hxS' hzS' hws5
    have hTrA := AFP12.sf_Tr_fba_adj hP hws5 (hPr T2 hA2) hTr
    obtain ⟨_, e2⟩ := sf_printed_eval P hP (G := Gate.adj (H_reg RL.work.active ;;
      (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active RL.work.active
        hw.step5Workspace ;; IQFT hw.step5Workspace.zExt))) hws5 hTrA w hCl3 hWc
    rw [e2]
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj (hPr _ hA3)) hCl2, hWc⟩



theorem sf_macro_none (G1 G2 : Gate) (h : ∀ r n, G1 ≠ Gate.zeroExtend r n) : macroArgs? (G1 ;; G2) = none := by
  cases G1 <;> simp [macroArgs?]
  exact absurd rfl (h _ _)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AFP12 in
theorem sf_w_steps (c N ctrl k5 : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (∀ q ∈ (step1 c N ctrl y work hw).sf_writeSupport, q ∈ (y.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag) ∧
    (∀ q ∈ (step2 N y work hw).sf_writeSupport, q ∈ (y.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag) ∧
    (∀ q ∈ (step3 N (y.grow 1) scratch flag).sf_writeSupport, q ∈ (y.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag) ∧
    (∀ q ∈ (step4 N (y.grow 1) work scratch flag hs4).sf_writeSupport, q ∈ (y.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag ∨ q ∈ scratch.active.qubits) ∧
    (∀ q ∈ (step5 k5 N ctrl y work hw).sf_writeSupport, q ∈ (y.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag) := by
  have hSign : ∀ h, cmpLtNWSignQubit scratch h ∈ scratch.active.qubits := fun h =>
    List.get_mem _ _
  have nH : ∀ q, q ∈ (H_reg work.active).sf_writeSupport → q ∈ work.active.qubits := fun q h => sf_H_reg_writeSupport _ h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro q hq
  all_goals simp only [step1, step2, step3, step4, step5, cmpLtNW, fastConstMulInto,
    cmpLtNWDifference, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing, Gate.sf_writeSupport,
    Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, sf_regSet,
    Set.mem_ofPred_eq] at hq
  all_goals simp only [ModMulCircuitWorkspaceOK.step1Workspace, ModMulCircuitWorkspaceOK.step2Workspace,
    ModMulCircuitWorkspaceOK.step5Workspace,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    ExtReg.withReserve_active, Gate.ExtReg.active_grow_qubits, List.mem_append] at hq
  all_goals simp only [Gate.ExtReg.active_grow_qubits, List.mem_append]
  all_goals (have := nH q; tauto)

open AFP12 in
theorem sf_grow_owned (y : ExtReg) {q : ℕ} (hq : q ∈ (y.grow 1).active.qubits) : q ∈ y.ownedQubits := by
  have hqa : q ∈ y.active.qubits ∨ q ∈ (y.reserve.take 1).qubits := by
    simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
  rcases hqa with h' | h'
  · exact List.mem_append_left _ h'
  · exact List.mem_append_right _ (List.mem_of_mem_take h')

open AFP12 in
theorem sf_w_out (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (q : ℕ) (hq : q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag ∨
      q ∈ RL.scratch.active.qubits) :
    q ∉ sf_S0 RL lay ∧ q ∉ sf16r2_catSet lay ∧
      ((q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) → q ∉ sf_Shost RL) := by
  have hlt : q < layoutTop RL := by
    refine sf_layoutTop_gt RL q ?_
    rcases hq with h | h | h | h
    · exact Or.inr (Or.inl (sf_grow_owned _ h))
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h))))
  have dys : ∀ q, q ∈ RL.data.ownedQubits → q ∈ RL.scratch.ownedQubits → False := fun q h1 h2 => by
    have := hs4.data_scratch_disjoint
    rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] at this
    exact List.disjoint_left.mp this h1 h2
  have dws : ∀ q, q ∈ RL.work.ownedQubits → q ∈ RL.scratch.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp hs4.work_scratch_disjoint h1 h2
  have fs := hs4.flag_not_scratch
  refine ⟨?_, ?_, ?_⟩
  · rintro (((h | h) | h) | h)
    · obtain ⟨n1, n2, n3, n4, n5⟩ := sf_S_facts hw hs4 h
      rcases hq with h' | h' | h' | h'
      · have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
          simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using h'
        tauto
      · exact n3 h'
      · exact n5 h'
      · exact n4 h'
    · have := hcc q (List.mem_append_right _ h); omega
    · have := htI; simp only [Set.mem_singleton_iff] at h; omega
    · -- x.reserve
      have hx : q ∈ RL.x.ownedQubits := List.mem_append_right _ h
      rcases hq with h' | h' | h' | h'
      · exact List.disjoint_left.mp hl.exponent_data_disjoint hx (sf_grow_owned _ h')
      · exact List.disjoint_left.mp hl.exponent_work_disjoint hx (List.mem_append_left _ h')
      · exact hl.flag_outside_exponent (h' ▸ hx)
      · exact List.disjoint_left.mp hl.exponent_scratch_disjoint hx (List.mem_append_left _ h')
  · intro h
    have := hcc q (List.mem_append_left _ h); omega
  · rintro (h | h | h) h'
    · exact dys q (sf_grow_owned _ h) (List.mem_append_left _ h')
    · exact dws q (List.mem_append_left _ h) (List.mem_append_left _ h')
    · exact fs (h ▸ List.mem_append_left _ h')

open AFP12 in
theorem sf_disjA (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (W : Set ℕ) (hW : ∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) :
    _root_.Disjoint ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) W := by
  rw [Set.disjoint_left]
  intro q hqA hqW
  have h := sf_w_out RL N hw hs4 hl lay hcc htI q (by rcases hW q hqW with h | h | h <;> tauto)
  rcases hqA with (h' | h') | h'
  · exact h.1 h'
  · exact h.2.2 (hW q hqW) h'
  · exact h.2.1 h'

open AFP12 in
theorem sf_disjA0 (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (W : Set ℕ) (hW : ∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag ∨
      q ∈ RL.scratch.active.qubits) :
    _root_.Disjoint (sf_S0 RL lay ∪ sf16r2_catSet lay) W := by
  rw [Set.disjoint_left]
  intro q hqA hqW
  have h := sf_w_out RL N hw hs4 hl lay hcc htI q (hW q hqW)
  rcases hqA with h' | h'
  · exact h.1 h'
  · exact h.2.1 h'

section hop
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open AFP12 in
theorem sf_hop {P : ShorLoweringPolicy} (hP : P.Admissible) {S0 A : Set ℕ} (hA : S0 ⊆ A) {G : Gate}
    {hws : (ofPolicyShaved P).GateWorkspaceOK G}
    (hTr : sf_Tr qs (ofPolicyShaved P) S0 G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws))
    (hPres : sf_Pres qs A G) {w : qs.State} (hCl : sf_Cl qs A w)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printed P G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws) w = qs.eval G w ∧
    sf_Cl qs A (qs.eval G w) := by
  obtain ⟨c', e⟩ := hTr w (sf_cl_mono (fun _b hb q hq => hb q (hA hq)) hCl) hc
  refine ⟨?_, lowerGate_correctness qs (ofPolicyShaved P) hP G hws w hc, sf_pres_cl hPres hCl⟩
  unfold sf_printed
  rw [lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w c', e]

end hop

section chain
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_core_chain (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState qs (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws w) :
    ∃ w1 w2 w3 w4 w5 : qs.State,
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step2 N RL.data RL.work hw) hws.2.1 w1 ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.2.2.1 w2 ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.2.2.1 w3 ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2.2.2 w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step1 c N ctrl RL.data RL.work hw) hws.1) w = w1 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step2 N RL.data RL.work hw) hws.2.1) w1 = w2 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.2.2.1) w2 = w3 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.2.2.1) w3 = w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2.2.2) w4 = w5 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w1 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w2 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w3 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w4 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w5 ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws.2.2 w2 := by
  have hws' : (ofPolicyShaved P).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hcl' : (ofPolicyShaved P).GateWorkspaceCleanState qs
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' w := hcl
  obtain ⟨c1, c2, hR⟩ := hcl'
  have hR' := hR
  obtain ⟨c3, c4, c5⟩ := hR
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps c N ctrl (step5Constant c N) RL.data RL.work RL.scratch RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) W :=
    fun W hW => sf_disjA RL N hw hs4 hlay lay hcc htI W hW
  have p1 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step1 c N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n1 (dA _ ws1)
  have p2 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step2 N RL.data RL.work hw) :=
    sf_pres_of_write n2 (dA _ ws2)
  have p5 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n5 (dA _ ws5)
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  -- step 1, 2
  obtain ⟨e1, l1, cl1⟩ := sf_hop hP hSA (sf_Tr_step1 (qs := qs) P hP hw hcy hcw _) p1 hCl c1
  rw [l1] at c2
  obtain ⟨e2, l2, cl2⟩ := sf_hop hP hSA (sf_Tr_step2 (qs := qs) P hP hw _) p2 cl1 c2
  rw [l1, l2] at c3 hR'
  have p3 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step3 N (RL.data.grow 1) RL.scratch RL.flag) := sf_pres_of_write n3 (dA _ ws3)
  obtain ⟨e3, l3, cl3⟩ := sf_hop hP hSA (sf_Tr_step3 (qs := qs) P _) p3 cl2 c3
  rw [l1, l2, l3] at c4
  have hSA0 : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl hq)))
  have p4 : sf_Pres qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) := sf_pres_of_write n4 (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4)
  have cl3' : sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))) :=
    sf_cl_mono (fun _b hb q hq => hb q (by rcases hq with h | h
                                           · exact Or.inl (Or.inl h)
                                           · exact Or.inr h)) cl3
  obtain ⟨e4, l4, cl4'⟩ := sf_hop hP hSA0 (sf_Tr_step4 (qs := qs) P hP hs4 _) p4 cl3' c4
  rw [l1, l2, l3, l4] at c5
  -- host restoration
  have hres := sf16r2_host_restore (qs := qs) P hP c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4 hl hc
    ({q | q ∈ lay.car.qubits} ∪ {lay.tIdle} ∪ {q | q ∈ RL.x.reserve.qubits} ∪ sf16r2_catSet lay)
    (fun q hq => by
      have hq' : q ∈ sf_S0 RL lay ∪ sf16r2_catSet lay := by
        rcases hq with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact ⟨fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ (fun q hq => by
              have := ws3 q hq; tauto)) hq' h,
        fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4) hq' h⟩)
    hws.2.2.1 hws.2.2.2.1 (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))
    (sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) cl2) c3 (by rw [e3]; exact c4)
  rw [e3, e4] at hres
  have cl4 : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)))) :=
    sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hres
  obtain ⟨e5, l5, cl5⟩ := sf_hop hP hSA (sf_Tr_step5 (qs := qs) P hP hw _ hcw hcg _) p5 cl4 c5
  exact ⟨_, _, _, _, _, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR'⟩

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_rest_chain (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofPolicyShaved P).GateWorkspaceOK ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState qs ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws w) :
    ∃ w3 w4 w5 : qs.State,
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.1 w3 ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2 w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.1) w = w3 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.1) w3 = w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printed P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2) w4 = w5 ∧
      sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) w3 ∧ sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w4 ∧ sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w5 := by
  obtain ⟨c3, c4, c5⟩ := hcl
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps c N ctrl (step5Constant c N) RL.data RL.work RL.scratch RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) W :=
    fun W hW => sf_disjA RL N hw hs4 hlay lay hcc htI W hW
  have p5 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n5 (dA _ ws5)
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have p3 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step3 N (RL.data.grow 1) RL.scratch RL.flag) := sf_pres_of_write n3 (dA _ ws3)
  obtain ⟨e3, l3, cl3⟩ := sf_hop hP hSA (sf_Tr_step3 (qs := qs) P _) p3 hCl c3
  rw [l3] at c4
  have hSA0 : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl hq)))
  have p4 : sf_Pres qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) := sf_pres_of_write n4 (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4)
  have cl3' : sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) w) :=
    sf_cl_mono (fun _b hb q hq => hb q (by rcases hq with h | h
                                           · exact Or.inl (Or.inl h)
                                           · exact Or.inr h)) cl3
  obtain ⟨e4, l4, cl4'⟩ := sf_hop hP hSA0 (sf_Tr_step4 (qs := qs) P hP hs4 _) p4 cl3' c4
  rw [l3, l4] at c5
  have hres := sf16r2_host_restore (qs := qs) P hP c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4 hl hc
    ({q | q ∈ lay.car.qubits} ∪ {lay.tIdle} ∪ {q | q ∈ RL.x.reserve.qubits} ∪ sf16r2_catSet lay)
    (fun q hq => by
      have hq' : q ∈ sf_S0 RL lay ∪ sf16r2_catSet lay := by
        rcases hq with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact ⟨fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ (fun q hq => by
              have := ws3 q hq; tauto)) hq' h,
        fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4) hq' h⟩)
    hws.1 hws.2.1 w
    (sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hCl) c3 (by rw [e3]; exact c4)
  rw [e3, e4] at hres
  have cl4 : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) w)) :=
    sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hres
  obtain ⟨e5, l5, cl5⟩ := sf_hop hP hSA (sf_Tr_step5 (qs := qs) P hP hw _ hcw hcg _) p5 cl4 c5
  exact ⟨_, _, _, c4, c5, e3, e4, e5, cl3', cl4, cl5⟩

end chain

open Gate Operations Readout in
theorem sf_core_supp_lt (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (hctrl : ctrl ∈ RL.x.ownedQubits) :
    ∀ q ∈ (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport,
      q < layoutTop RL := by
  intro q hq
  refine sf_layoutTop_gt RL q ?_
  rcases cmodMul_qubitSupport (c := ctrl) c N hw hs4 hq with h | h | h | h | h
  · exact Or.inl (h ▸ hctrl)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem sf_printed_foot_sub (P : ShorLoweringPolicy) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) :
    ∀ q ∈ (sf_printed P G hws).lowFootprint, q ∈ G.qubitSupport := fun q hq =>
  sf16r2_fba_support G (sf_N7_printed_footprint P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) (Finset.mem_coe.2 hq))

theorem sf_step3_budget {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (RL : Reference.ReferenceShorLayout)
    (T : Set ℕ) (N : ℕ) (data scratch : ExtReg) (flag : ℕ)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step3 N data scratch flag))
    (hsent : ∀ q ∈ (step3 N data scratch flag).qubitSupport, q ≠ sentinel) :
    sf_budget P t k 1 (j5Classifier RL) (step3 N data scratch flag) hws = 0 := by
  have a1 := sf16r2_KTrA_atom_proof (qs := qs) P hP t k (j5Classifier RL) T (Gate.CmpGeConst N data scratch flag)
    hws.1 (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
    (fun h => hsent sentinel (Or.inl (sf_printed_foot_sub P _ hws.1 sentinel h)) rfl)
  have a2 := sf16r2_KTrA_atom_proof (qs := qs) P hP t k (j5Classifier RL) T (Gate.CSubConst N data scratch flag)
    hws.2 (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
    (fun h => hsent sentinel (Or.inr (sf_printed_foot_sub P _ hws.2 sentinel h)) rfl)
  have hm : macroArgs? (Gate.CmpGeConst N data scratch flag ;; Gate.CSubConst N data scratch flag) = none :=
    sf_macro_none _ _ (by intro r n h; cases h)
  have := (sf16r2_budget_seq_adj P t k 1 (j5Classifier RL) _ _ hws hm).1
  show sf_budget P t k 1 (j5Classifier RL) (Gate.CmpGeConst N data scratch flag ;; Gate.CSubConst N data scratch flag) hws = 0
  rw [this, a1.2, a2.2, add_zero]

theorem sf_sitefacts_T0 (RL : Reference.ReferenceShorLayout) (k : KRun) (T T0 : Set ℕ) (x z : Reg)
    (h : sf16r2_SiteFacts RL k T none x z) (ht : k.lay.tIdle ∈ T0) (hcar : ∀ q ∈ k.lay.car.qubits, q ∈ T0) :
    sf16r2_SiteFacts RL k T0 none x z := fun s f hs hf => by
  obtain ⟨a, b, c, d, e1, e2, e3⟩ := h s f hs hf
  exact ⟨a, b, c, d, by simpa [sf16r2_tc] using ht, hcar, e3⟩

theorem sf_core (h15 : sf_step15_corrStmt) (h234 : sf_step234_corrStmt) :
    sf_core_corrStmt := by
  intro qs _ _ _ P hP σ p hσ RL c N ctrl hw hs4 hl hc hcy hcw hcg hscr hW hlay hctrl hsent hws
  have hws' : (ofPolicyShaved P).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hT0' : (sf_S0 RL (j5Run σ p RL).lay) ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) := Set.subset_union_left
  have hHs : {q | q ∈ RL.scratch.active.qubits} ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) := Set.subset_union_right
  have hF1 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) RL.data.active RL.work.active
  have hF5 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) (RL.data.grow 1).active RL.work.active
  have hF2 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
    (fun c' h => by cases h) RL.work.active (RL.data.grow 1).active
  have hF4 := sf_sitefacts_T0 RL (j5Run σ p RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) _ _
    (sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
      (fun c' h => by cases h) RL.work.active RL.scratch.active)
    (Or.inl (Or.inr rfl)) (fun q hq => Or.inl (Or.inl (Or.inr hq)))
  obtain ⟨a1, a5⟩ := h15 (qs := qs) P hP σ p hσ RL c N ctrl (step5Constant c N) hw hcy hcw hcg (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) subset_rfl hF1 hF5
    hW hsent hctrl hws'.1 hws'.2.2.2.2
  obtain ⟨a2, a3, a4⟩ := h234 (qs := qs) P hP σ p hσ RL N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) subset_rfl subset_rfl hF2 hF4 hW hsent
    hws'.2.1 hws'.2.2.1 hws'.2.2.2.1
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hlt := sf_core_supp_lt RL c N ctrl hw hs4 hctrl
  have hcatfoot : ∀ g : Gate, (∀ q ∈ g.qubitSupport, q ∈ (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ g.qubitSupport := fun g hg q hq h => by
    have h1 := hlt q (hg q h)
    have h2 := hcc q (List.mem_append_left _ hq)
    omega
  have hsub : ∀ q, (q ∈ (step1 c N ctrl RL.data RL.work hw).qubitSupport ∨ q ∈ (step2 N RL.data RL.work hw).qubitSupport ∨ q ∈ (step3 N (RL.data.grow 1) RL.scratch RL.flag).qubitSupport ∨
      q ∈ (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4).qubitSupport ∨ q ∈ (step5 (step5Constant c N) N ctrl RL.data RL.work hw).qubitSupport) → q ∈ (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := fun q h => by
    simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]
    tauto
  have hb3 := sf_step3_budget (qs := qs) P hP .bands (j5Run σ p RL) RL (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) N (RL.data.grow 1) RL.scratch RL.flag hws'.2.2.1
    (fun q hq h => by have := hlt q (hsub q (Or.inr (Or.inr (Or.inl hq)))); have := hsent; subst h; omega)
  have hm : ∀ G1 G2 : Gate, (∀ r n, G1 ≠ Gate.zeroExtend r n) → macroArgs? (G1 ;; G2) = none :=
    sf_macro_none
  have hne1 : ∀ r n, (step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step1 at h; cases h
  have hne2 : ∀ r n, (step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step2 at h; cases h
  have hne3 : ∀ r n, (step3 N (RL.data.grow 1) RL.scratch RL.flag) ≠ Gate.zeroExtend r n := by intro r n h; unfold step3 at h; cases h
  have hne4 : ∀ r n, (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ≠ Gate.zeroExtend r n := by intro r n h; unfold step4 cmpLtNW at h; cases h
  have hrest := sf16r2_KTrA_seq3 (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (step3 N (RL.data.grow 1) RL.scratch RL.flag) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2
    (hm _ _ hne3) (hm _ _ hne4) 0 _ _ a3 a4 a5
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inl hq)))))
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inr (Or.inl hq))))))
    (fun w hCl hW' => by
      obtain ⟨w3, w4, w5, c4, c5, e3, e4, e5, cl3, cl4, cl5⟩ :=
        sf_rest_chain P hP RL c N ctrl hw hs4 hl hc hcw hcg hlay (j5Run σ p RL).lay hcc htI hws'.2.2 w hCl hW'
      rw [e3]; exact ⟨cl3, c4⟩)
    (fun w hCl hW' => by
      obtain ⟨w3, w4, w5, c4, c5, e3, e4, e5, cl3, cl4, cl5⟩ :=
        sf_rest_chain P hP RL c N ctrl hw hs4 hl hc hcw hcg hlay (j5Run σ p RL).lay hcc htI hws'.2.2 w hCl hW'
      rw [e3, e4]; exact ⟨cl4, c5⟩)
  have hall := sf16r2_KTrA_seq3 (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (step1 c N ctrl RL.data RL.work hw) (step2 N RL.data RL.work hw) ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws'
    (hm _ _ hne1) (hm _ _ hne2) _ _ _ a1 a2 hrest
    (hcatfoot _ (fun q hq => hsub q (Or.inl hq)))
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inl hq))))
    (fun w hCl hW' => by
      obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
        sf_core_chain P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI hws w hCl hW'
      rw [e1]; exact ⟨cl1, c2⟩)
    (fun w hCl hW' => by
      obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
        sf_core_chain P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI hws w hCl hW'
      rw [e1, e2]; exact ⟨cl2, hR⟩)
  have hbud : sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) hws'.1 + sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) hws'.2.1 +
        (0 + sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws'.2.2.2.1 + sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw)))) hws'
      (hm _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws'.2
      (hm _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step3 N (RL.data.grow 1) RL.scratch RL.flag) ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw)) hws'.2.2
      (hm _ _ hne3)).1
    have e4 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2
      (hm _ _ hne4)).1
    show sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' = _
    rw [e1, e2, e3, e4, hb3]
    ring
  rw [hbud]
  exact hall

section hopcore
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_core_hop (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState qs (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printed P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w =
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w ∧
    sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (LowerGateClass.evalL (qs := qs) (sf_printed P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w) := by
  obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
    sf_core_chain P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay lay hcc htI hws w hCl hcl
  have hws' : (ofPolicyShaved P).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hne1 : ∀ r n, (step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step1 at h; cases h
  have hne2 : ∀ r n, (step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step2 at h; cases h
  have hne3 : ∀ r n, (step3 N (RL.data.grow 1) RL.scratch RL.flag) ≠ Gate.zeroExtend r n := by intro r n h; unfold step3 at h; cases h
  have hne4 : ∀ r n, (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ≠ Gate.zeroExtend r n := by intro r n h; unfold step4 cmpLtNW at h; cases h
  have pc : sf_printed P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      sf_printed P (step1 c N ctrl RL.data RL.work hw) hws'.1 ;; (sf_printed P (step2 N RL.data RL.work hw) hws'.2.1 ;; (sf_printed P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws'.2.2.1 ;;
        (sf_printed P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws'.2.2.2.1 ;; sf_printed P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2.2))) := by
    show sf_printed P ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' = _
    rw [sf16r2_printed_seq P _ _ hws' (sf_macro_none _ _ hne1),
      sf16r2_printed_seq P _ _ hws'.2 (sf_macro_none _ _ hne2),
      sf16r2_printed_seq P _ _ hws'.2.2 (sf_macro_none _ _ hne3),
      sf16r2_printed_seq P _ _ hws'.2.2.2 (sf_macro_none _ _ hne4)]
  have hp : LowerGateClass.evalL (qs := qs) (sf_printed P (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws) w = w5 := by
    rw [pc]
    simp only [LowerGateClass.evalL_seq]
    rw [e1, e2, e3, e4, e5]
  refine ⟨?_, hp ▸ cl5⟩
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  obtain ⟨c', e⟩ := sf_Tr_core (qs := qs) P hP hw hs4 hcy hcw hcg hws w
    (sf_cl_mono (fun _b hb q hq => hb q (hSA hq)) hCl) hcl
  rw [lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w hcl]
  unfold sf_printed
  rw [lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w c', e]

end hopcore

theorem sf_modExp (hcore : sf_core_corrStmt) : sf_modExp_corrStmt := by
  intro qs _ _ _ P hP σ p hσ RL a N x hw hs4 hW hlay hscr hx hsent hws
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have key : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ RL.x.ownedQubits) →
      ∀ hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l),
      sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws) := by
    intro l
    induction l with
    | nil =>
      intro e _ hws
      have a0 := sf16r2_KTrA_atom_proof (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) Gate.id hws
        (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
        (fun h => by simpa [Gate.qubitSupport] using sf_printed_foot_sub P Gate.id hws sentinel h)
      show sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) Gate.id hws (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) Gate.id hws)
      rw [a0.2]; exact a0.1
    | cons q l ih =>
      intro e hq hws
      have hqx : q ∈ RL.x.ownedQubits := hq q (List.mem_cons_self ..)
      have hcy : q ∉ RL.data.active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_data_disjoint hqx (List.mem_append_left _ h)
      have hcw : q ∉ RL.work.active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_work_disjoint hqx (List.mem_append_left _ h)
      have hcg : q ∉ (RL.data.grow 1).active.qubits := fun h =>
        List.disjoint_left.mp hlay.exponent_data_disjoint hqx (sf_grow_owned _ h)
      have hcs : q ∉ RL.scratch.ownedQubits := fun h =>
        List.disjoint_left.mp hlay.exponent_scratch_disjoint hqx h
      have hl : ModMulCoreLayout RL.data RL.work RL.flag q := by
        refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hqx h,
          fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hqx h, fun h => hlay.flag_outside_exponent (h ▸ hqx)⟩
        have := hs4.flag_not_data
        rwa [Gate.ExtReg.ownedQubits_grow] at this
      have hcl := hcore (qs := qs) P hP σ p hσ RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hscr hW hlay hqx hsent
        hws.1
      have hne : ∀ r n, CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ≠
          Gate.zeroExtend r n := by intro r n h; unfold CmodMulInPlaceCore step1 at h; cases h
      have hm := sf_macro_none _ (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hne
      have hlt := sf_core_supp_lt RL ((a ^ 2 ^ e) % N) N q hw hs4 hqx
      have hih := ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2
      have hseq := sf16r2_KTrA_seq (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws hm _ _ hcl hih
        (fun q' hq' h => by have := hlt q' h; have := hcc q' (List.mem_append_left _ hq'); omega)
        (fun w hCl hW' => by
          obtain ⟨he, hc5⟩ := sf_core_hop P hP RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI
            hws.1 w hCl hW'.1
          refine ⟨hc5, ?_⟩
          rw [he]; exact hW'.2)
      have hb := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4)
        (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws hm).1
      show sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
          modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
          modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) hws)
      rw [hb]
      exact hseq
  exact key x.qubits 0 hx hws

section gatehelp
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open AFP12 in
theorem sf_hop_eq {P : ShorLoweringPolicy} (hP : P.Admissible) {S0 : Set ℕ} {G : Gate}
    {hws : (ofPolicyShaved P).GateWorkspaceOK G}
    (hTr : sf_Tr qs (ofPolicyShaved P) S0 G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws))
    {w : qs.State} (hCl : sf_Cl qs S0 w)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printed P G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws) w = qs.eval G w := by
  obtain ⟨c', e⟩ := hTr w hCl hc
  refine ⟨?_, lowerGate_correctness qs (ofPolicyShaved P) hP G hws w hc⟩
  unfold sf_printed
  rw [lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w c', e]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_modExp_cl (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle) :
    ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∈ RL.x.ownedQubits) →
      ∀ (hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l))
        (w : qs.State), sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w →
        (ofPolicyShaved P).GateWorkspaceCleanState qs
          (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) hws w →
        sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay)
          (qs.eval (modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 e l) w) := by
  intro l
  induction l with
  | nil =>
    intro e _ hws w hCl _
    show sf_Cl qs _ (qs.eval Gate.id w)
    rw [QSemantics.eval_id]; exact hCl
  | cons q l ih =>
    intro e hq hws w hCl hcl
    have hqx : q ∈ RL.x.ownedQubits := hq q (List.mem_cons_self ..)
    have hcy : q ∉ RL.data.active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_data_disjoint hqx (List.mem_append_left _ h)
    have hcw : q ∉ RL.work.active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_work_disjoint hqx (List.mem_append_left _ h)
    have hcg : q ∉ (RL.data.grow 1).active.qubits := fun h =>
      List.disjoint_left.mp hlay.exponent_data_disjoint hqx (sf_grow_owned _ h)
    have hcs : q ∉ RL.scratch.ownedQubits := fun h =>
      List.disjoint_left.mp hlay.exponent_scratch_disjoint hqx h
    have hl : ModMulCoreLayout RL.data RL.work RL.flag q := by
      refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hqx h,
        fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hqx h, fun h => hlay.flag_outside_exponent (h ▸ hqx)⟩
      have := hs4.flag_not_data
      rwa [Gate.ExtReg.ownedQubits_grow] at this
    obtain ⟨he, hc5⟩ := sf_core_hop P hP RL ((a ^ 2 ^ e) % N) N q hw hs4 hl hcs hcy hcw hcg hlay lay hcc htI
      hws.1 w hCl hcl.1
    have hg : (ofPolicyShaved P).lowerGate (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4) hws.1 = (ofPolicyShaved P).lowerGate (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4) hws.1 := rfl
    have hcorr := lowerGate_correctness qs (ofPolicyShaved P) hP _ hws.1 w hcl.1
    have hc2 := hcl.2
    rw [hcorr] at hc2
    show sf_Cl qs _ (qs.eval (CmodMulInPlaceCore ((a ^ 2 ^ e) % N) N q RL.data RL.work RL.scratch RL.flag hw hs4 ;;
      modExpApproxStepsValid a N RL.data RL.work RL.scratch RL.flag hw hs4 (e + 1) l) w)
    rw [QSemantics.eval_seq]
    refine ih (e + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hws.2 _ ?_ hc2
    rw [← hcorr, ← he]; exact hc5

end gatehelp

section gatemain
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_Hreg_K (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier) (W : Reg)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (H_reg W)) :
    lowerGateK P t (ofPolicyShaved P) k 1 cls (H_reg W) hws = sf_printed P (H_reg W) hws := by
  have key : ∀ (l : List ℕ) (acc : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK
      (l.foldl (fun acc q => Gate.H q ;; acc) acc)),
      (∀ hws', lowerGateK P t (ofPolicyShaved P) k 1 cls acc hws' = sf_printed P acc hws') →
      lowerGateK P t (ofPolicyShaved P) k 1 cls (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws =
        sf_printed P (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws := by
    intro l
    induction l with
    | nil => intro acc hws h; exact h hws
    | cons q l ih =>
      intro acc hws h
      refine ih (Gate.H q ;; acc) hws (fun hws' => ?_)
      have hm := sf_macro_none (Gate.H q) acc (by intro r n h; cases h)
      rw [sf16r2_lowerGateK_seq P t k 1 cls _ _ hws' hm, sf16r2_printed_seq P _ _ hws' hm, h hws'.2]
      rfl
  exact key (regQubits W) Gate.id hws (fun hws' => rfl)

theorem sf_Hreg_zero (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier) (T : Set ℕ)
    (W : Reg) (hws : (ofPolicyShaved P).GateWorkspaceOK (H_reg W)) (hs : ∀ q ∈ W.qubits, q ≠ sentinel) :
    sf16r2_KTrA qs P t k 1 cls T (H_reg W) hws 0 ∧ sf_budget P t k 1 cls (H_reg W) hws = 0 := by
  refine ⟨sf16r2_KTrA_of_eq P t k 1 cls T _ hws (sf_Hreg_K P t k cls W hws), ?_⟩
  unfold sf_budget
  rw [sf_Hreg_K P t (k.withMode .ledger) cls W hws, sf16r2_ledger_eq_zero]
  · simp [epsOf]
  · intro h
    exact hs sentinel (Readout.H_reg_qubitSupport W (sf_printed_foot_sub P _ hws sentinel h)) rfl

theorem sf_initY1_zero (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (hcl : ∀ a b c, cls.prod a b c = none) (T : Set ℕ)
    (W : Reg) (hws : (ofPolicyShaved P).GateWorkspaceOK (initY1 W)) (hs : ∀ q ∈ W.qubits, q ≠ sentinel) :
    sf16r2_KTrA qs P t k 1 cls T (initY1 W) hws 0 ∧ sf_budget P t k 1 cls (initY1 W) hws = 0 := by
  have hq : ∀ G : Gate, initY1 W = G → (∀ r : Reg, ∀ n : ℕ, True) → True := fun _ _ _ => trivial
  generalize hG : initY1 W = G at hws ⊢
  have hGs : G = Gate.id ∨ ∃ q, G = Gate.X q ∧ q ∈ W.qubits := by
    rw [← hG]; unfold initY1
    cases hqq : W.qubits with
    | nil => exact Or.inl rfl
    | cons q l => exact Or.inr ⟨q, rfl, List.mem_cons_self ..⟩
  rcases hGs with rfl | ⟨q, rfl, hqW⟩
  · exact sf16r2_KTrA_atom_proof (qs := qs) P hP t k cls T _ hws (by intro U V h; cases h) (by intro U h; cases h)
      (by intro r h; cases h) hcl (fun h => by simpa [Gate.qubitSupport] using sf_printed_foot_sub P _ hws sentinel h)
  · exact sf16r2_KTrA_atom_proof (qs := qs) P hP t k cls T _ hws (by intro U V h; cases h) (by intro U h; cases h)
      (by intro r h; cases h) hcl (fun h => by
        have := sf_printed_foot_sub P _ hws sentinel h
        simp only [Gate.qubitSupport, Set.mem_singleton_iff] at this
        exact hs q hqW this.symm)

open AFP12 in
theorem sf_disjX (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle) :
    ∀ q ∈ RL.x.active.qubits, q ∉ ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) := by
  intro q hq hA
  have hxo : q ∈ RL.x.ownedQubits := List.mem_append_left _ hq
  have hlt : q < layoutTop RL := sf_layoutTop_gt RL q (Or.inl hxo)
  rcases hA with (((((hS | hc) | ht) | hxr) | hsh) | hcat)
  · simp only [sf_S, Set.mem_ofPred_eq, Reg.drop] at hS
    rcases hS with h | h | h
    · exact List.disjoint_left.mp hlay.exponent_data_disjoint hxo (List.mem_append_right _ (List.mem_of_mem_drop h))
    · exact List.disjoint_left.mp hlay.exponent_work_disjoint hxo (List.mem_append_right _ h)
    · exact List.disjoint_left.mp hlay.exponent_scratch_disjoint hxo (List.mem_append_right _ h)
  · have := hcc q (List.mem_append_right _ hc); omega
  · have := htI; simp only [Set.mem_singleton_iff] at ht; omega
  · have yar := RL.x.active_reserve_disjoint
    rw [Disjoint, List.disjoint_left] at yar
    exact yar hq hxr
  · exact List.disjoint_left.mp hlay.exponent_scratch_disjoint hxo (List.mem_append_left _ hsh)
  · have := hcc q (List.mem_append_left _ hcat); omega

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_iqft_x (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hsent : layoutTop RL < sentinel) (hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (IQFT RL.x)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (IQFT RL.x) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hws) := by
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hQws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT RL.x) := hws
  have hsf : sentinel ∉ (sf_printed P (Gate.QFT RL.x) hQws).lowFootprint := fun h => by
    have := hsq _ (sf_printed_foot_sub P _ hQws sentinel h); omega
  have hQ : sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (Gate.QFT RL.x) hQws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT RL.x) hQws) := by
    cases hq : (j5Classifier RL).qft RL.x with
    | none =>
      have u := sf16r2_KTrA_qft_unkicked_proof (qs := qs) P .bands (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws
        (fun s h => by rw [hq] at h; cases h) hsf
      rw [u.2]; exact u.1
    | some s =>
      cases hf : σ s with
      | none =>
        have u := sf16r2_KTrA_qft_unkicked_proof (qs := qs) P .bands (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws
          (fun s' h => by rw [hq] at h; cases h; exact hf) hsf
        rw [u.2]; exact u.1
      | some f =>
        refine hqft (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL) rfl (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x hQws s hq f hf
          (sf_N8_layoutFits σ p hσ _ _ s f hf) hW.1 ?_ ?_ (fun q hq h => hdX q hq (Or.inl h))
        · intro q hq
          have hl := sf_layoutTop_gt RL q (Or.inl hq)
          exact ⟨fun h => by have := hcc q (List.mem_append_left _ h); omega,
            fun h => by have := hcc q (List.mem_append_right _ h); omega, fun h => by omega⟩
        · exact ⟨fun q hq => Or.inl (Or.inr hq), fun q hq => Or.inl (Or.inl (Or.inl (Or.inr hq))),
            Or.inl (Or.inl (Or.inr rfl))⟩
  have pq : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (Gate.QFT RL.x) :=
    sf_pres_of_write trivial (Set.disjoint_left.2 fun q hqA hq => hdX q hq hqA)
  have tr : sf_Tr qs (ofPolicyShaved P) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (Gate.adj (Gate.QFT RL.x)) (AF.fullBoardAF 1 (Gate.adj (Gate.QFT RL.x)))
      hws (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := sf_Tr_fba_fix rfl hws
  exact sf16r2_KTrA_adj (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (Gate.QFT RL.x) hQws _ hQ
    (fun q hq h => by have := hsq q h; have := hcc q (List.mem_append_left _ hq); omega)
    (fun w hCl hc => by
      obtain ⟨e, l, cl⟩ := sf_hop hP subset_rfl tr (sf_pres_adj pq) hCl hc
      exact ⟨by rw [e]; exact cl, by rw [e]; exact hc⟩)

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_gate_gen (hmodExp : sf_modExp_corrStmt) (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hscr : 2 ≤ regSize RL.scratch.active) (hsent : layoutTop RL < sentinel)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws) := by
  have hws' : (ofPolicyShaved P).GateWorkspaceOK ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)))) := hws
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hsupp := sf_oFA_support a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4
  have hlt : ∀ q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (hsupp hq)
  have hsub : ∀ q, (q ∈ (H_reg RL.x.active).qubitSupport ∨ q ∈ (initY1 RL.data.active).qubitSupport ∨ q ∈ (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport ∨
      q ∈ (IQFT RL.x).qubitSupport) → q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := fun q h => by
    simp only [orderFindingApprox, Gate.qubitSupport, Set.mem_union]
    tauto
  have hfoot : ∀ g : Gate, (∀ q ∈ g.qubitSupport, q ∈ (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ g.qubitSupport := fun g hg q hq h => by
    have h1 := hlt q (hg q h)
    have h2 := hcc q (List.mem_append_left _ hq)
    omega
  have hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL := fun q hq =>
    hlt q (hsub q (Or.inr (Or.inr (Or.inr hq))))
  have hne1 : ∀ r n, (H_reg RL.x.active) ≠ Gate.zeroExtend r n := sf_Hreg_ne_zE _
  have hne2 : ∀ r n, (initY1 RL.data.active) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold initY1 at h; split at h <;> cases h
  have hne3 : ∀ r n, (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold modExpApproxValid at h
    generalize RL.x.active.qubits = l at h
    cases l <;> simp [modExpApproxStepsValid] at h
  have hn1 : ∀ q ∈ RL.x.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inl (List.mem_append_left _ hq)); omega
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hh := sf_Hreg_zero (qs := qs) P .bands (j5Run σ p RL) (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.x.active hws'.1 hn1
  have hi := sf_initY1_zero (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL) (fun _ _ _ => rfl) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.data.active hws'.2.1 hn2
  have hM := hmodExp (qs := qs) P hP σ p hσ RL a N RL.x.active hw hs4 hW hlay hscr
    (fun q hq => List.mem_append_left _ hq) hsent hws'.2.2.1
  have hQ := sf_iqft_x (qs := qs) hqft P hP σ p hσ RL hlay hW hsent hsq hws'.2.2.2
  -- preservation facts
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have P1 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (H_reg RL.x.active) := sf_pres_of_write (Readout.H_reg_noIdeal _)
    (Set.disjoint_left.2 fun q hqA hq => hdX q (sf_H_reg_writeSupport _ hq) hqA)
  have P2 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (initY1 RL.data.active) := sf_pres_of_write (by simp only [initY1]; split <;> trivial)
    (sf_disjA RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI _ (fun q hq => Or.inl (List.mem_append_left _ (sf_initY1_writeSupport _ hq))))
  have T1 : sf_Tr qs (ofPolicyShaved P) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (H_reg RL.x.active) (AF.fullBoardAF 1 (H_reg RL.x.active)) hws'.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws'.1) :=
    sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have T2 : sf_Tr qs (ofPolicyShaved P) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active)) hws'.2.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws'.2.1) :=
    sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hxo : ∀ q ∈ RL.x.active.qubits, q ∈ RL.x.ownedQubits := fun q hq => List.mem_append_left _ hq
  have T3 := sf_Tr_modExp (qs := qs) P hP hw hs4 (a := a) (x := RL.x.active)
    (fun q hq hqy => List.disjoint_left.mp hlay.exponent_data_disjoint (hxo q hq) (List.mem_append_left _ hqy))
    (fun q hq hqw => List.disjoint_left.mp hlay.exponent_work_disjoint (hxo q hq) (List.mem_append_left _ hqw))
    (fun q hq hqg => List.disjoint_left.mp hlay.exponent_data_disjoint (hxo q hq) (sf_grow_owned _ hqg))
    hws'.2.2.1
  have hMQ := sf16r2_KTrA_seq (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) (IQFT RL.x) hws'.2.2
    (sf_macro_none _ _ hne3) _ _ hM hQ
    (hfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inl hq)))))
    (fun w hCl hW' => by
      obtain ⟨e, l⟩ := sf_hop_eq hP T3 (sf_cl_mono (fun _b hb q hq => hb q (hSA hq)) hCl) hW'.1
      have hc2 := hW'.2
      rw [l] at hc2
      rw [e]
      exact ⟨sf_modExp_cl P hP RL a N hw hs4 hlay (j5Run σ p RL).lay hcc htI RL.x.active.qubits 0 hxo hws'.2.2.1 w hCl hW'.1, hc2⟩)
  have hall := sf16r2_KTrA_seq3 (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (H_reg RL.x.active) (initY1 RL.data.active) ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)) hws'
    (sf_macro_none _ _ hne1) (sf_macro_none _ _ hne2) _ _ _ hh.1 hi.1 hMQ
    (hfoot _ (fun q hq => hsub q (Or.inl hq)))
    (hfoot _ (fun q hq => hsub q (Or.inr (Or.inl hq))))
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hop hP subset_rfl T1 P1 hCl hW'.1
      have hc2 := hW'.2.1
      rw [l1] at hc2
      rw [e1]; exact ⟨cl1, hc2⟩)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hop hP subset_rfl T1 P1 hCl hW'.1
      have hc2 := hW'.2.1
      rw [l1] at hc2
      obtain ⟨e2, l2, cl2⟩ := sf_hop hP subset_rfl T2 P2 cl1 hc2
      have hc3 := hW'.2.2
      rw [l1, l2] at hc3
      rw [e1, e2]; exact ⟨cl2, hc3⟩)
  have hbud : sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (orderFindingApprox a N RL.x RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      0 + 0 + (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) hws'.2.2.1 + sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hws'.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (H_reg RL.x.active) ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x))) hws' (sf_macro_none _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (initY1 RL.data.active) ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)) hws'.2 (sf_macro_none _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) (modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) (IQFT RL.x) hws'.2.2 (sf_macro_none _ _ hne3)).1
    show sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) ((H_reg RL.x.active) ;; ((initY1 RL.data.active) ;; ((modExpApproxValid a N RL.x.active RL.data RL.work RL.scratch RL.flag hw hs4) ;; (IQFT RL.x)))) hws' = _
    rw [e1, e2, e3, hh.2, hi.2]
    ring
  rw [hbud]
  exact hall

theorem sf_gate (hmodExp : sf_modExp_corrStmt) (hqft : sf16r2_KTrA_qft_Stmt) :
    sf16r2_KTrA_gate_Stmt := by
  intro qs _ _ _ P hP σ p hσ inst m hK h hws
  have hsent := (sf16r2_layoutTop_lt_sentinel P hP inst m hK).2
  have hW := (sf_N8_widths P inst m hK).2
  have hscr : 2 ≤ regSize (ReferenceAF.scratch (ofPolicyShaved P) inst m).active := by
    rw [h.scratch_width]; unfold cmpLtNWWidth; omega
  exact sf_gate_gen hmodExp hqft P hP σ p hσ (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) inst.a inst.N
    h.modMul h.step4Workspace (ReferenceAF.orderFindingSpaceLayout (ofPolicyShaved P) inst m) hW hscr hsent hws

end gatemain


end Shor.AF.SF16
