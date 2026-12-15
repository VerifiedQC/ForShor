import ForShor.ShorVerification.Implementation.AF.Proofs.KickCertFinal
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickPeak
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Steps34
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Board

/-!
# P-Q5, claim C1: the kick-form quotient board's success bound (lane Q, by hand)

`Shor.AF.Quotient.quotientSemiclassicalKickCorrect P : QuotientSemiclassicalKickCorrectStmt P`, the workbench
statement, closed, for every policy. It reuses lane K's K5 transport (`KickJ5M`, `KickJ5N1-3`, `KickJ5Q`) and
P-Q4's plain quotient board (`Board`):

* **W1 as a gate.** `w1GRef` is W1 written as a plain `Gate` (X, CNOT, Toffoli, windows). Its lowering, kick
  lowering and printed circuit are all `w1Ref` (`plow`), its ledger is 0, so its kick transport is exact.
* **The quotient multiplier** `qCoreG` is Steps 1, 2, W1, 5. Lane K's `sf_step15` / `sf_step234` give the
  steps' transport. W1 keeps the clean set `sf_S0 ∪ sf_Shost ∪ {q ≥ F}` (`w1_cl`, from P-Q4's ket action), so
  `qcore_KTrA` follows lane K's `sf_core` with the multiplier's own ledger budget.
* **The quotient gate** `qMG` (J5's semiclassical gate with W1 for Steps 3-4). Its measured transport
  (`q_gate_MKTrAs`) copies lane K's `sf_m16_h_gate`, with "support off the catalyst" in place of "support below
  `layoutTop`". Its clean run (`qMG_clean`) copies `semiclassical_clean`, with W1 = Steps 3-4 (P-Q4).
* **The boards** are its lowerings: `quotientK_eq` (kick form, every mode, so the ledger is `qMG`'s) and
  `quotientP_eq` (printed).
* **Assembly** as lane K's `j5_semiclassical_kick_of`. The printed board from the catalyst start meets the
  reference bound by `Att` commutation and P-Q4's `quotientSemiclassicalCorrect`.
-/

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## W1 as a `Gate` -/

/-- One W1 gate as a `Gate`. -/
def qopG : QOp → Gate
  | .x q => Gate.X q
  | .cnot c t => Gate.CNOT c t
  | .tof a b t => Gate.Toffoli a b t

/-- A W1 op list as a `Gate`, first op first. -/
def toGate : List QOp → Gate
  | [] => Gate.id
  | o :: os => Gate.seq (qopG o) (toGate os)

/-- `inWindow` as a `Gate`. -/
def winG (r : Reg) (g : Gate) : Gate :=
  if r.width = 0 then g
  else Gate.seq (Gate.zeroExtend (windowReg r) r.width) (Gate.seq g (Gate.zeroDealloc (windowReg r) r.width))

/-- **W1 as a `Gate`**: `w1Low`'s gates. -/
def w1G (N : ℕ) (dataCarry work : List ℕ) (flag F : ℕ) : Gate :=
  let ib := indexWidth work.length
  Gate.seq (toGate (step3 N dataCarry work flag))
    (winG (Reg.interval F 1) (winG (Reg.interval (F + 1) 1)
      (winG (Reg.interval (F + 2) ib)
        (toGate (step4 N dataCarry work flag F (F + 1) ((List.range ib).map (· + (F + 2))))))))

/-- W1's `Gate` on the reference layout of `L`. -/
def w1GRef (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) : Gate :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  w1G inst.N (RL.data.grow 1).active.qubits RL.work.active.qubits RL.flag F

/-- Gates built from `X`, `CNOT`, `Toffoli`, `zeroExtend`, `zeroDealloc` and `id` by `seq`. -/
inductive Plain : Gate → Prop
  | id : Plain Gate.id
  | X (q : ℕ) : Plain (Gate.X q)
  | CNOT (c t : ℕ) : Plain (Gate.CNOT c t)
  | Toffoli (a b t : ℕ) : Plain (Gate.Toffoli a b t)
  | zeroExtend (r : ExtReg) (n : ℕ) : Plain (Gate.zeroExtend r n)
  | zeroDealloc (r : ExtReg) (n : ℕ) : Plain (Gate.zeroDealloc r n)
  | seq {U V : Gate} : Plain U → Plain V → Plain (Gate.seq U V)

/-- The lowering of a plain gate. -/
def plow : Gate → LowGate
  | .X q => .X q
  | .CNOT c t => .CNOT c t
  | .Toffoli a b t => .Toffoli a b t
  | .zeroExtend r n => .zeroExtend r n
  | .zeroDealloc r n => .zeroDealloc r n
  | .seq U V => .seq (plow U) (plow V)
  | _ => .id

theorem plain_toGate : ∀ ops : List QOp, Plain (toGate ops)
  | [] => Plain.id
  | o :: os => by
    refine Plain.seq ?_ (plain_toGate os)
    cases o <;> constructor

theorem plain_winG (r : Reg) {g : Gate} (hg : Plain g) : Plain (winG r g) := by
  unfold winG
  split
  · exact hg
  · exact Plain.seq (Plain.zeroExtend _ _) (Plain.seq hg (Plain.zeroDealloc _ _))

theorem plain_w1G (N : ℕ) (dc wk : List ℕ) (flag F : ℕ) : Plain (w1G N dc wk flag F) :=
  Plain.seq (plain_toGate _) (plain_winG _ (plain_winG _ (plain_winG _ (plain_toGate _))))

theorem plow_toGate : ∀ ops : List QOp, plow (toGate ops) = toLow ops
  | [] => rfl
  | o :: os => by
    show LowGate.seq (plow (qopG o)) (plow (toGate os)) = LowGate.seq o.low (toLow os)
    rw [plow_toGate os]
    cases o <;> rfl

theorem plow_winG (r : Reg) (g : Gate) : plow (winG r g) = inWindow r (plow g) := by
  unfold winG inWindow
  split <;> rfl

theorem plow_w1G (N : ℕ) (dc wk : List ℕ) (flag F : ℕ) : plow (w1G N dc wk flag F) = w1Low N dc wk flag F := by
  simp only [w1G, w1Low, plow, plow_toGate, plow_winG]

theorem plain_ok (L : PhaseProductLowerer) : ∀ {G : Gate}, Plain G → L.GateWorkspaceOK G
  | _, .id => trivial
  | _, .X _ => trivial
  | _, .CNOT _ _ => trivial
  | _, .Toffoli _ _ _ => trivial
  | _, .zeroExtend _ _ => trivial
  | _, .zeroDealloc _ _ => trivial
  | _, .seq h1 h2 => ⟨plain_ok L h1, plain_ok L h2⟩

theorem lowerGate_plain (L : PhaseProductLowerer) : ∀ {G : Gate}, Plain G → ∀ h : L.GateWorkspaceOK G,
    L.lowerGate G h = plow G
  | _, .id, _ => rfl
  | _, .X _, _ => rfl
  | _, .CNOT _ _, _ => rfl
  | _, .Toffoli _ _ _, _ => rfl
  | _, .zeroExtend _ _, _ => rfl
  | _, .zeroDealloc _ _, _ => rfl
  | _, .seq h1 h2, h => by
    show LowGate.seq (L.lowerGate _ h.1) (L.lowerGate _ h.2) = _
    rw [lowerGate_plain L h1 h.1, lowerGate_plain L h2 h.2]; rfl

theorem macro_plain {U V : Gate} (hV : Plain V) : macroArgs? (Gate.seq U V) = none := by
  cases U with
  | zeroExtend xe n1 =>
    cases hV with
    | seq h1 h2 =>
      rename_i V1 V2
      cases V1 with
      | zeroExtend ze n2 =>
        cases h2 with
        | seq h3 h4 =>
          cases h4 with
          | seq h5 h6 => cases h3 <;> cases h5 <;> cases h6 <;> simp [macroArgs?]
          | _ => cases h3 <;> simp [macroArgs?]
        | _ => simp [macroArgs?]
      | _ => simp [macroArgs?]
    | _ => simp [macroArgs?]
  | _ => exact SF16.sf_macro_none _ _ (by intro r n h; cases h)

theorem lowerGateK_plain (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (rho : ℚ) (cls : Classifier) : ∀ {G : Gate}, Plain G → ∀ h : Lw.GateWorkspaceOK G,
    lowerGateK P t Lw k rho cls G h = plow G
  | _, .id, _ => rfl
  | _, .X _, _ => rfl
  | _, .CNOT _ _, _ => rfl
  | _, .Toffoli _ _ _, _ => rfl
  | _, .zeroExtend _ _, _ => rfl
  | _, .zeroDealloc _ _, _ => rfl
  | _, .seq h1 h2, h => by
    simp only [lowerGateK, macro_plain h2]
    rw [lowerGateK_plain P t Lw k rho cls h1 h.1, lowerGateK_plain P t Lw k rho cls h2 h.2]; rfl

theorem unextend_plain (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) :
    ∀ {G : Gate}, Plain G → AF.unextendBy f cf G = G
  | _, .id => by simp [AF.unextendBy]
  | _, .X _ => by simp [AF.unextendBy]
  | _, .CNOT _ _ => by simp [AF.unextendBy]
  | _, .Toffoli _ _ _ => by simp [AF.unextendBy]
  | _, .zeroExtend _ _ => by simp [AF.unextendBy]
  | _, .zeroDealloc _ _ => by simp [AF.unextendBy]
  | _, .seq (U := U) (V := V) h1 h2 => by
    have hn : AF.macroSite? f cf (Gate.seq U V) = none := by
      rw [SF16.sf_macroSite_eq, macro_plain h2]; rfl
    simp only [AF.unextendBy, hn, unextend_plain f cf h1, unextend_plain f cf h2]

theorem fba_plain {G : Gate} (hG : Plain G) : AF.fullBoardAF 1 G = G := unextend_plain _ _ hG

theorem printed_plain (P : ShorLoweringPolicy) {G : Gate} (hG : Plain G)
    (h : (ofPolicyShaved P).GateWorkspaceOK G) : SF16.sf_printed P G h = plow G := by
  unfold SF16.sf_printed
  rw [PhaseProductLowerer.lowerGate_congr (ofPolicyShaved P) (fba_plain hG) _ h]
  exact lowerGate_plain _ hG h

theorem ledger_toLow : ∀ ops : List QOp, ledgerUnits (toLow ops) = 0
  | [] => rfl
  | o :: os => by
    show ledgerUnits o.low + ledgerUnits (toLow os) = 0
    rw [ledger_toLow os]
    cases o <;> simp [QOp.low, ledgerUnits]

theorem ledger_inWindow (r : Reg) (g : LowGate) : ledgerUnits (inWindow r g) = ledgerUnits g := by
  unfold inWindow
  split
  · rfl
  · simp [ledgerUnits]

theorem ledger_w1Low (N : ℕ) (dc wk : List ℕ) (flag F : ℕ) : ledgerUnits (w1Low N dc wk flag F) = 0 := by
  simp only [w1Low, ledgerUnits, ledger_toLow, ledger_inWindow, add_zero]

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## W1 keeps every clean set above `F` and off `dataCarry`, `flag` -/

section W1
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem w1_cl (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5Lowerer L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F)
    (S : Set ℕ) (hSF : ∀ q, F ≤ q → q ∈ S)
    (hSd : ∀ q ∈ S, q ∉ ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits ∧
      q ≠ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag)
    (ψ : qs.State) (hψ : AFP12.sf_Cl qs S ψ) :
    AFP12.sf_Cl qs S (LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ) := by
  induction hψ with
  | zero =>
    rw [show LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) (0 : qs.State) = 0 by simp]
    exact CleanClosure.zero
  | ket b hb =>
    obtain ⟨b', e, hbits⟩ := PQ4.sf_N3_w1_ket (qs := qs) h3 h4 L hL inst m F hodd hF b (hb F (hSF F le_rfl))
      (hb (F + 1) (hSF _ (by omega)))
      (fun q hq => hb q (hSF q (by
        simp only [PQ4.sf_idx, List.mem_map] at hq
        obtain ⟨i, _, rfl⟩ := hq
        omega)))
    rw [e]
    refine CleanClosure.ket b' (fun q hq => ?_)
    have hq' := congrFun hbits q
    obtain ⟨hqd, hqf⟩ := hSd q hq
    simp only [PQ4.sf_bitsOf, PQ4.sf_spec] at hq'
    rw [hq', PQ4.sf_step4Spec_out _ _ _ _ _ _ hqf, PQ4.sf_step3Spec_out _ _ _ _ _ hqd hqf]
    exact hb q hq
  | add _ _ i1 i2 => rw [LowerGateClass.evalL_add]; exact i1.add i2
  | smul a _ i => rw [LowerGateClass.evalL_smul]; exact i.smul a

end W1

theorem plow_w1GRef (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    plow (w1GRef L inst m F) = w1Ref L inst m F := plow_w1G _ _ _ _ _

theorem plain_w1GRef (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    Plain (w1GRef L inst m F) := plain_w1G _ _ _ _ _

theorem w1GRef_ne_zE (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    ∀ r n, w1GRef L inst m F ≠ Gate.zeroExtend r n := by
  intro r n h; cases h

/-! ## The quotient multiplier: J5's Steps 1, 2, 5 around a plain middle gate -/

/-- Steps 1, 2, then `G`, then Step 5. -/
def qCoreG (G : Gate) (c N ctrl : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work) : Gate :=
  Gate.seq (_root_.Shor.step1 c N ctrl y work hw)
    (Gate.seq (_root_.Shor.step2 N y work hw)
      (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)))

section Core
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open SF16 in
/-- **The quotient multiplier's transport** (lane K's `sf_core` with Steps 3-4 replaced by a plain gate `G`
that keeps the clean set): kick error at most the multiplier's own ledger budget, on the clean set
`T ∪ cat` for any `T` above lane K's `sf_S0 ∪ sf_Shost` (here: plus W1's qubits `≥ F`). -/
theorem qcore_KTrA (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (hscr : 2 ≤ regSize RL.scratch.active)
    (hW : sf_widthsOK RL) (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel)
    (T : Set ℕ) (hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T)
    (hTw : ∀ q, (q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      q ∉ T ∪ sf16r2_catSet (j5Run σ p RL).lay)
    (G : Gate) (hG : Plain G) (hGne : ∀ r n, G ≠ Gate.zeroExtend r n)
    (hGcat : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ G.qubitSupport)
    (hGled : ledgerUnits (plow G) = 0)
    (hGcl : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (LowerGateClass.evalL (qs := qs) (plow G) w))
    (hwsJ : (ofPolicyShaved P).GateWorkspaceOK
      (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (hws : (ofPolicyShaved P).GateWorkspaceOK (qCoreG G c N ctrl RL.data RL.work hw)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (qCoreG G c N ctrl RL.data RL.work hw) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (qCoreG G c N ctrl RL.data RL.work hw) hws) ∧
    ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (qCoreG G c N ctrl RL.data RL.work hw) hws w →
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P (qCoreG G c N ctrl RL.data RL.work hw) hws) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay)
        (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws) w) := by
  have hM : sf16r2_KTrA_macro_Stmt := sf16r2_KTrA_macro_of_leaf @sf_leaf_site_error
  have h15 : sf_step15_corrStmt := sf_step15 @hM @sf_qk_main
  have h234 : sf_step234_corrStmt := sf_step234 @hM @sf_qk_main
  have hws' : (ofPolicyShaved P).GateWorkspaceOK (Gate.seq (_root_.Shor.step1 c N ctrl RL.data RL.work hw)
      (Gate.seq (_root_.Shor.step2 N RL.data RL.work hw)
        (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)))) := hws
  have hT0' : sf_S0 RL (j5Run σ p RL).lay ⊆ T := fun q hq => hT (Or.inl hq)
  have hHs : {q | q ∈ RL.scratch.active.qubits} ⊆ T := fun q hq => hT (Or.inr hq)
  have hF1 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) RL.data.active RL.work.active
  have hF5 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) (RL.data.grow 1).active RL.work.active
  have hF2 := sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs none
    (fun c' h => by cases h) RL.work.active (RL.data.grow 1).active
  have hF4 := sf_sitefacts_T0 RL (j5Run σ p RL) T (sf_S0 RL (j5Run σ p RL).lay) _ _
    (sf_site_facts_corr σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs none
      (fun c' h => by cases h) RL.work.active RL.scratch.active)
    (Or.inl (Or.inr rfl)) (fun q hq => Or.inl (Or.inl (Or.inr hq)))
  have hgw4 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step3 N (RL.data.grow 1) RL.scratch RL.flag) :=
    hwsJ.2.2.1
  have hgw5 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) :=
    hwsJ.2.2.2.1
  obtain ⟨a1, a5⟩ := h15 (qs := qs) P hP σ p hσ RL c N ctrl (_root_.Shor.step5Constant c N) hw hcy hcw hcg T hT
    hF1 hF5 hW hsent hctrl hws'.1 hws'.2.2.2
  obtain ⟨a2, -, -⟩ := h234 (qs := qs) P hP σ p hσ RL N hw hs4 T (sf_S0 RL (j5Run σ p RL).lay) hT subset_rfl
    hF2 hF4 hW hsent hws'.2.1 hgw4 hgw5
  have hGw : (ofPolicyShaved P).GateWorkspaceOK G := hws'.2.2.1
  have aG : sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T G hGw 0 :=
    sf16r2_KTrA_of_eq P .bands _ 1 _ T G hGw (by
      rw [lowerGateK_plain _ _ _ _ _ _ hG, printed_plain P hG])
  have hbG : sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) G hGw = 0 := by
    unfold sf_budget
    rw [lowerGateK_plain _ _ _ _ _ _ hG, hGled]
    simp [epsOf]
  -- layout facts
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, -, -, n5⟩ := hn
  obtain ⟨ws1, ws2, -, -, ws5⟩ := sf_w_steps c N ctrl (_root_.Shor.step5Constant c N) RL.data RL.work RL.scratch
    RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint (T ∪ sf16r2_catSet (j5Run σ p RL).lay) W := fun W hW' => by
    rw [Set.disjoint_left]; intro q hq hqW; exact hTw q (hW' q hqW) hq
  have p1 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (_root_.Shor.step1 c N ctrl RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n1 (dA _ ws1)
  have p2 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (_root_.Shor.step2 N RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n2 (dA _ ws2)
  have p5 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n5 (dA _ ws5)
  have hSA : AFP12.sf_S RL.data RL.work RL.scratch ⊆ T ∪ sf16r2_catSet (j5Run σ p RL).lay :=
    fun q hq => Or.inl (hT (Or.inl (Or.inl (Or.inl (Or.inl hq)))))
  have t1 := AFP12.sf_Tr_step1 (qs := qs) (scratch := RL.scratch) P hP hw hcy hcw hws'.1
  have t2 := AFP12.sf_Tr_step2 (qs := qs) (scratch := RL.scratch) P hP hw hws'.2.1
  have t5 := AFP12.sf_Tr_step5 (qs := qs) (scratch := RL.scratch) P hP hw (_root_.Shor.step5Constant c N) hcw hcg
    hws'.2.2.2
  have hm : ∀ G1 G2 : Gate, (∀ r n, G1 ≠ Gate.zeroExtend r n) → macroArgs? (G1 ;; G2) = none := sf_macro_none
  have hne1 : ∀ r n, (_root_.Shor.step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold _root_.Shor.step1 at h; cases h
  have hne2 : ∀ r n, (_root_.Shor.step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold _root_.Shor.step2 at h; cases h
  have hsupp : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (_root_.Shor.step1 c N ctrl RL.data RL.work hw).qubitSupport ∧
      q ∉ (_root_.Shor.step2 N RL.data RL.work hw).qubitSupport := by
    intro q hq
    have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
      (sf_runLayout_ge σ p _ _).1
    have hlt := sf_core_supp_lt RL c N ctrl hw hs4 hctrl
    have h2 := hcc q (List.mem_append_left _ hq)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hlt q (by simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]; tauto); omega
    · have := hlt q (by simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]; tauto); omega
  -- the inner pair `G ;; step5`
  have hinner := sf16r2_KTrA_seq (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) T T G
    (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2 (hm _ _ hGne) 0 _ aG a5
    hGcat (fun w hCl hW' => by
      rw [printed_plain P hG]
      have e : LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws'.2.2.1) w =
          LowerGateClass.evalL (qs := qs) (plow G) w := by rw [lowerGate_plain _ hG]
      exact ⟨hGcl w hCl, by have := hW'.2; rwa [e] at this⟩)
  have hall := sf16r2_KTrA_seq3 (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL) T T T
    (_root_.Shor.step1 c N ctrl RL.data RL.work hw) (_root_.Shor.step2 N RL.data RL.work hw)
    (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)) hws'
    (hm _ _ hne1) (hm _ _ hne2) _ _ _ a1 a2 hinner
    (fun q hq => (hsupp q hq).1) (fun q hq => (hsupp q hq).2)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hop hP hSA t1 p1 hCl hW'.1
      have c2 := hW'.2.1
      rw [l1] at c2
      rw [e1]
      exact ⟨cl1, c2⟩)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hop hP hSA t1 p1 hCl hW'.1
      have c2 := hW'.2.1
      rw [l1] at c2
      obtain ⟨e2, l2, cl2⟩ := sf_hop hP hSA t2 p2 cl1 c2
      have c3 := hW'.2.2
      rw [l1, l2] at c3
      rw [e1, e2]
      exact ⟨cl2, c3⟩)
  have hbud : sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (qCoreG G c N ctrl RL.data RL.work hw) hws =
      sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (_root_.Shor.step1 c N ctrl RL.data RL.work hw) hws'.1 +
        sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hw) hws'.2.1 +
        (0 + sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws' (hm _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws'.2 (hm _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adj P .bands (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws'.2.2 (hm _ _ hGne)).1
    show sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.seq (_root_.Shor.step1 c N ctrl RL.data RL.work hw)
      (Gate.seq (_root_.Shor.step2 N RL.data RL.work hw)
        (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)))) hws' = _
    rw [e1, e2, e3, hbG]
    ring
  refine ⟨by rw [hbud]; exact hall, ?_⟩
  -- agreement of the lowering with the printed circuit, and the clean set
  intro w hCl hW'
  have hp1 := sf16r2_printed_seq P _ _ hws' (hm _ _ hne1)
  have hp2 := sf16r2_printed_seq P _ _ hws'.2 (hm _ _ hne2)
  have hp3 := sf16r2_printed_seq P _ _ hws'.2.2 (hm _ _ hGne)
  obtain ⟨e1, l1, cl1⟩ := sf_hop hP hSA t1 p1 hCl hW'.1
  have c2 := hW'.2.1
  rw [l1] at c2
  obtain ⟨e2, l2, cl2⟩ := sf_hop hP hSA t2 p2 cl1 c2
  have c5 := hW'.2.2.2
  rw [l1, l2, lowerGate_plain _ hG] at c5
  obtain ⟨e5, l5, cl5⟩ := sf_hop hP hSA t5 p5 (hGcl _ cl2) c5
  have hl : (ofPolicyShaved P).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws =
      LowGate.seq ((ofPolicyShaved P).lowerGate _ hws'.1) (LowGate.seq ((ofPolicyShaved P).lowerGate _ hws'.2.1)
        (LowGate.seq (plow G) ((ofPolicyShaved P).lowerGate _ hws'.2.2.2))) := by
    show LowGate.seq _ (LowGate.seq _ (LowGate.seq ((ofPolicyShaved P).lowerGate G hws'.2.2.1) _)) = _
    rw [lowerGate_plain _ hG]
  have hpr : sf_printed P (qCoreG G c N ctrl RL.data RL.work hw) hws =
      LowGate.seq (sf_printed P _ hws'.1) (LowGate.seq (sf_printed P _ hws'.2.1)
        (LowGate.seq (plow G) (sf_printed P _ hws'.2.2.2))) := by
    show sf_printed P (Gate.seq _ (Gate.seq _ (Gate.seq G _))) hws' = _
    rw [hp1, hp2, hp3, printed_plain P hG]
  rw [hl, hpr]
  simp only [LowerGateClass.evalL_seq]
  rw [l1, e1, l2, e2, l5, e5]
  exact ⟨rfl, cl5⟩

end Core

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## The measured rounds (lane K's `sf_m16_rounds_MKTrAs`, with "support off the catalyst" for "support below
`layoutTop`": W1's qubits `≥ F` lie above the catalyst) -/

section Rounds
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem q_seq_MKTrAs (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (a b : MGate)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ba bb : ℝ) (hav : ∀ q ∈ k.lay.cat.qubits, q ∉ a.qubitSupport)
    (ha : sf_n3_MKTrAs qs P t k 1 cls T a hws.1 hwa' ba) (hb : sf_n3_MKTrAs qs P t k 1 cls T b hws.2 hwb' bb)
    (hag : sf_m16_h_Agree (qs := qs) P (T ∪ sf16r2_catSet k.lay) a hws.1 hwa') :
    sf_n3_MKTrAs qs P t k 1 cls T (MGate.seq a b) hws hws' (ba + bb) := by
  refine sf_n3_MKTrAs_seq P hP t k 1 cls T T a b hws hwa' hwb' ba bb ha hb ?_ ?_ hws'
  · intro q hq hq'
    have h1 := sf16r2_lowerM_support P _ hwa' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support a h1
    exact hav q hq h2
  · intro ψ hψ hc
    obtain ⟨e, c⟩ := hag ψ hψ hc.1
    rw [e]
    exact ⟨c, hc.2⟩

theorem q_rounds_avoid (c : ℕ) (U : ℕ → Gate) (C : List ℕ) (hc : c ∉ C)
    (hU : ∀ j, ∀ q ∈ C, q ∉ (U j).qubitSupport) (n : ℕ) :
    ∀ q ∈ C, q ∉ (readoutRounds U c n).qubitSupport := by
  induction n with
  | zero => intro q _ hq; simp [readoutRounds, MGate.qubitSupport, Gate.qubitSupport] at hq
  | succ n ih =>
    intro q hqC hq
    simp only [readoutRounds, MGate.qubitSupport, Gate.qubitSupport, Set.mem_union,
      Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact ih q hqC hq
    · exact hc (hq ▸ hqC)
    · exact hU n q hqC hq
    · exact hc (hq ▸ hqC)
    · exact hc (hq ▸ hqC)
    · exact hc (hq ▸ hqC)

theorem q_rounds_MKTrAs (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay)
    (hUav : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (U j).qubitSupport)
    (hH : ∀ hw : (ofPolicyShaved P).GateWorkspaceOK (Gate.H c),
      sf16r2_KTrA qs P t k 1 cls T (Gate.H c) hw 0 ∧ sf_budget P t k 1 cls (Gate.H c) hw = 0)
    (hUa : ∀ j (hw : (ofPolicyShaved P).GateWorkspaceOK (U j)),
      sf16r2_KTrA qs P t k 1 cls T (U j) hw (sf_budget P t k 1 cls (U j) hw))
    (hUb : ∀ j (hw : (ofPolicyShaved P).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P (U j) hw) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofPolicyShaved P) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n))) :
    sf_n3_MKTrAs qs P t k 1 cls T (readoutRounds U c n) hws hws'
      (sf_m16_budgetM P t k 1 cls (readoutRounds U c n) hws) := by
  have hS : c ∉ T ∪ sf16r2_catSet k.lay := fun h => h.elim hcT hcC
  have hcC' : c ∉ k.lay.cat.qubits := hcC
  have hsupp := q_rounds_avoid c U k.lay.cat.qubits hcC' hUav
  have hid : ∀ hw : (ofPolicyShaved P).GateWorkspaceOK Gate.id,
      sf16r2_KTrA qs P t k 1 cls T Gate.id hw 0 ∧ sf_budget P t k 1 cls Gate.id hw = 0 := by
    intro hw
    have e : ∀ k' : KRun, lowerGateK P t (ofPolicyShaved P) k' 1 cls Gate.id hw = sf_printed P Gate.id hw :=
      fun _ => rfl
    refine ⟨sf16r2_KTrA_of_eq P t k 1 cls T _ hw (e k), ?_⟩
    unfold sf_budget
    rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero _ (fun h => by
      simpa [Gate.qubitSupport] using sf_printed_foot_sub P _ hw sentinel h)]
    simp [epsOf]
  have hsH : ∀ q ∈ k.lay.cat.qubits, q ∉ (MGate.unitary (Gate.H c)).qubitSupport := by
    intro q hq h
    simp only [MGate.qubitSupport, Gate.qubitSupport, Set.mem_singleton_iff] at h
    exact hcC' (h ▸ hq)
  induction n with
  | zero =>
    have e : sf_m16_budgetM P t k 1 cls (readoutRounds U c 0) hws = 0 :=
      (sf_m16_budgetM_unitary P t k 1 cls Gate.id hws).trans (hid hws).2
    rw [e]
    exact sf_n3_MKTrAs_unitary P t k 1 cls T Gate.id hws hws' 0 (hid hws).1
  | succ n ih =>
    have hsF : ∀ q ∈ k.lay.cat.qubits, q ∉ (MGate.ffPhase c n).qubitSupport := by
      intro q hq h
      simp only [MGate.qubitSupport, Set.mem_singleton_iff] at h
      exact hcC' (h ▸ hq)
    have e : sf_m16_budgetM P t k 1 cls (readoutRounds U c (n + 1)) hws =
        sf_m16_budgetM P t k 1 cls (readoutRounds U c n) hws.1 +
          (0 + (sf_budget P t k 1 cls (U n) hws.2.2.1 + (0 + (0 + 0)))) := by
      refine (sf_m16_budgetM_seq P t k 1 cls _ _ hws).trans ?_
      refine congrArg₂ (· + ·) rfl ?_
      refine (sf_m16_budgetM_seq P t k 1 cls _ _ hws.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitary P t k 1 cls _ hws.2.1).trans (hH _).2) ?_
      refine (sf_m16_budgetM_seq P t k 1 cls _ _ hws.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_unitary P t k 1 cls _ hws.2.2.1) ?_
      refine (sf_m16_budgetM_seq P t k 1 cls _ _ hws.2.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_meas P t k 1 cls c n trivial hws.2.2.2.1).2 ?_
      refine (sf_m16_budgetM_seq P t k 1 cls _ _ hws.2.2.2.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitary P t k 1 cls _ hws.2.2.2.2.1).trans (hH _).2) ?_
      exact (sf_m16_budgetM_meas P t k 1 cls c n hws.2.2.2.2.2 trivial).1
    rw [e]
    have m5 := q_seq_MKTrAs P hP t k cls T (MGate.unitary (Gate.H c)) (MGate.measureReset c)
      hws.2.2.2.2 hws'.2.2.2.2.1 hws'.2.2.2.2.2 hws'.2.2.2.2 0 0 hsH
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.2.2.2.1 hws'.2.2.2.2.1 0 (hH _).1)
      (sf_n3_MKTrAs_meas P t k 1 cls T c n hws.2.2.2.2.2 hws'.2.2.2.2.2 trivial trivial hcT hcC).1
      (sf_m16_h_agree_H P hP _ c hS _ _)
    have m4 := q_seq_MKTrAs P hP t k cls T (MGate.ffPhase c n)
      (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))
      hws.2.2.2 hws'.2.2.2.1 hws'.2.2.2.2 hws'.2.2.2 0 (0 + 0) hsF
      (sf_n3_MKTrAs_meas P t k 1 cls T c n trivial trivial hws.2.2.2.1 hws'.2.2.2.1 hcT hcC).2 m5
      (sf_m16_h_agree_ff P hP _ c n _ _)
    have m3 := q_seq_MKTrAs P hP t k cls T (MGate.unitary (U n))
      (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c)))
      hws.2.2 hws'.2.2.1 hws'.2.2.2 hws'.2.2 _ (0 + (0 + 0)) (fun q hq h => hUav n q hq h)
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.2.1 hws'.2.2.1 _ (hUa n _)) m4
      (sf_m16_h_agree_U P hP _ _ _ _ (hUb n hws.2.2.1))
    have m2 := q_seq_MKTrAs P hP t k cls T (MGate.unitary (Gate.H c))
      (MGate.seq (MGate.unitary (U n))
        (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))))
      hws.2 hws'.2.1 hws'.2.2 hws'.2 0 _ hsH
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.1 hws'.2.1 0 (hH _).1) m3
      (sf_m16_h_agree_H P hP _ c hS _ _)
    exact q_seq_MKTrAs P hP t k cls T _ _ hws hws'.1 hws'.2 hws' _ _ (hsupp n)
      (ih hws.1 hws'.1) m2 (sf_m16_h_agree_rounds P hP _ c hS U hUb n _ _)

end Rounds

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## The quotient board as an `MGate` -/

/-- The reference layout of a lowerer. -/
abbrev RLr (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Reference.ReferenceShorLayout :=
  PhaseProductLowerer.Reference.allocateReferenceLayout L inst m

/-- Round `j`'s quotient multiplier on the reference layout: J5's Steps 1, 2, 5 around W1. -/
def qU (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) : ℕ → Gate := fun j =>
  qCoreG (w1GRef L inst m F) ((inst.a ^ (2 ^ (regSize (RLr L inst m).x.active - 1 - j))) % inst.N) inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m) (RLr L inst m).data (RLr L inst m).work
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)

/-- **The quotient board as an `MGate`**: J5's semiclassical gate with W1 for Steps 3-4. -/
def qMG (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) : MGate :=
  MGate.seq (MGate.unitary (initY1 (RLr L inst m).data.active))
    (readoutRounds (qU L inst m F) (PhaseProductLowerer.Reference.referenceControl L inst m)
      (regSize (RLr L inst m).x.active))

theorem toGate_support (S : Set ℕ) : ∀ ops : List QOp, (∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ S) →
    ∀ q ∈ (toGate ops).qubitSupport, q ∈ S
  | [], _, q, hq => by simp [toGate, Gate.qubitSupport] at hq
  | o :: os, h, q, hq => by
    simp only [toGate, Gate.qubitSupport, Set.mem_union] at hq
    rcases hq with hq | hq
    · have ho := h o (by simp)
      have hw : ∀ q ∈ (qopG o).qubitSupport, q ∈ o.wires := by
        intro q hq; cases o <;> simp [qopG, Gate.qubitSupport, QOp.wires] at hq ⊢ <;> tauto
      exact ho q (hw q hq)
    · exact toGate_support S os (fun o' ho' => h o' (by simp [ho'])) q hq

theorem winG_support (S : Set ℕ) (r : Reg) (g : Gate) (hr : ∀ q ∈ r.qubits, q ∈ S)
    (hg : ∀ q ∈ g.qubitSupport, q ∈ S) : ∀ q ∈ (winG r g).qubitSupport, q ∈ S := by
  intro q hq
  unfold winG at hq
  split at hq
  · exact hg q hq
  · simp only [Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq, windowReg, ExtReg.ownedQubits,
      ExtReg.withReserve, Reg.empty, List.nil_append] at hq
    rcases hq with hq | hq | hq
    · exact hr q hq
    · exact hg q hq
    · exact hr q hq

theorem w1GRef_support (hS : SupportStmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5Lowerer L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) :
    ∀ q ∈ (w1GRef L inst m F).qubitSupport, q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨
      q ∈ (RLr L inst m).work.active.qubits ∨ q = (RLr L inst m).flag ∨ F ≤ q := by
  have h1 := (PQ4.sf_N1_layout L hL inst m F hodd hF).2
  simp only at h1
  obtain ⟨hnd, hw2, hdw, hlay⟩ := h1
  set S : Set ℕ := {q | q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨
      q ∈ (RLr L inst m).work.active.qubits ∨ q = (RLr L inst m).flag ∨ F ≤ q} with hSdef
  have hint : ∀ a n, F ≤ a → ∀ q ∈ (Reg.interval a n).qubits, q ∈ S := by
    intro a n ha q hq
    simp only [Reg.interval, List.mem_map, List.mem_range] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact Or.inr (Or.inr (Or.inr (by omega)))
  intro q hq
  have : q ∈ S := by
    simp only [w1GRef, w1G, Gate.qubitSupport, Set.mem_union] at hq
    rcases hq with hq | hq
    · refine toGate_support S _ (fun o ho q' hq' => ?_) q hq
      have := hS.1 _ _ _ _ hnd hw2 hdw o ho q' hq'
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · refine winG_support S _ _ (hint _ _ le_rfl) (winG_support S _ _ (hint _ _ (by omega))
        (winG_support S _ _ (hint _ _ (by omega)) (toGate_support S _ (fun o ho q' hq' => ?_)))) q hq
      have := hS.2 _ _ _ _ _ _ _ hlay o ho q' hq'
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with ((h | h) | h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h ▸ le_rfl)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · simp only [PQ4.sf_idx, List.mem_map, List.mem_range] at h
        obtain ⟨i, _, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inr (by omega)))
  exact this

theorem rounds_wsOK (L : PhaseProductLowerer) (U : ℕ → Gate) (c : ℕ) (hU : ∀ j, L.GateWorkspaceOK (U j)) :
    ∀ n, MWorkspaceOK L (readoutRounds U c n)
  | 0 => trivial
  | n + 1 => ⟨rounds_wsOK L U c hU n, trivial, hU n, trivial, trivial, trivial⟩

theorem qU_wsOK (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F j : ℕ) :
    L.GateWorkspaceOK (qU L inst m F j) := by
  have h := PQ4.sf_C_core L inst m ((inst.a ^ (2 ^ (regSize (RLr L inst m).x.active - 1 - j))) % inst.N)
  exact ⟨h.1, h.2.1, plain_ok L (plain_w1GRef L inst m F), h.2.2.2.2⟩

theorem qMG_wsOK (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    MWorkspaceOK L (qMG L inst m F) := by
  refine ⟨?_, rounds_wsOK L _ _ (qU_wsOK L inst m F) _⟩
  show L.GateWorkspaceOK (initY1 _)
  unfold initY1; split <;> trivial

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16 AFP12

/-! ## The whole quotient gate: `MKTrAs` with its own ledger budget (lane K's `sf_m16_h_gate`) -/

section Gate
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

/-- The clean set of the quotient run: lane K's `sf_S0 ∪ sf_Shost` and W1's qubits `≥ F`. -/
def TQ (RL : Reference.ReferenceShorLayout) (lay : KLayout) (F : ℕ) : Set ℕ :=
  (sf_S0 RL lay ∪ sf_Shost RL) ∪ {q | F ≤ q}

theorem core_supp_of (c N ctrl : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) (q : ℕ)
    (h : q ∈ (_root_.Shor.step1 c N ctrl y work hw).qubitSupport ∨ q ∈ (_root_.Shor.step2 N y work hw).qubitSupport ∨
      q ∈ (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw).qubitSupport) :
    q ∈ (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4).qubitSupport := by
  unfold CmodMulInPlaceCore
  simp only [Gate.qubitSupport, Set.mem_union]
  tauto

theorem qCoreG_supp {G : Gate} {c N ctrl : ℕ} {y work : ExtReg} {hw : ModMulCircuitWorkspaceOK y work} {q : ℕ}
    (h : q ∈ (qCoreG G c N ctrl y work hw).qubitSupport) :
    q ∈ (_root_.Shor.step1 c N ctrl y work hw).qubitSupport ∨ q ∈ (_root_.Shor.step2 N y work hw).qubitSupport ∨
      q ∈ G.qubitSupport ∨ q ∈ (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw).qubitSupport := by
  simpa [qCoreG, Gate.qubitSupport] using h

theorem qU_supp (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F j q : ℕ)
    (h : q ∈ (qU L inst m F j).qubitSupport) :
    q < layoutTop (RLr L inst m) ∨ q ∈ (w1GRef L inst m F).qubitSupport := by
  have hc : PhaseProductLowerer.Reference.referenceControl L inst m ∈ (RLr L inst m).x.ownedQubits := by
    refine List.mem_append_left _ ?_
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m]
    exact List.mem_cons_self ..
  have hlt := sf_core_supp_lt (RLr L inst m) ((inst.a ^ (2 ^ (regSize (RLr L inst m).x.active - 1 - j))) % inst.N)
    inst.N _ (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hc
  rcases qCoreG_supp h with h | h | h | h
  · exact Or.inl (hlt q (core_supp_of _ _ _ _ _ _ _ _ _ q (Or.inl h)))
  · exact Or.inl (hlt q (core_supp_of _ _ _ _ _ _ _ _ _ q (Or.inr (Or.inl h))))
  · exact Or.inr h
  · exact Or.inl (hlt q (core_supp_of _ _ _ _ _ _ _ _ _ q (Or.inr (Or.inr h))))

theorem q_gate_MKTrAs (h3 : Step3Stmt) (h4 : Step4Stmt) (hSu : SupportStmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofPolicyShaved P) (j5Run σ p (RLr (ofPolicyShaved P) inst m)) inst m F)
    (hws : MWorkspaceOK (ofPolicyShaved P) (qMG (ofPolicyShaved P) inst m F))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F))) :
    sf_n3_MKTrAs qs P .bands (j5Run σ p (RLr (ofPolicyShaved P) inst m)) 1 (j5Classifier (RLr (ofPolicyShaved P) inst m))
      (TQ (RLr (ofPolicyShaved P) inst m) (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay F)
      (qMG (ofPolicyShaved P) inst m F) hws hws'
      (sf_m16_budgetM P .bands (j5Run σ p (RLr (ofPolicyShaved P) inst m)) 1 (j5Classifier (RLr (ofPolicyShaved P) inst m))
        (qMG (ofPolicyShaved P) inst m F) hws) := by
  set L := ofPolicyShaved P with hLdef
  set RL := RLr L inst m with hRL
  set k := j5Run σ p RL with hk
  set T := TQ RL k.lay F with hT
  have hP' : L.policy.Admissible := hP
  have hL : PQ4.sf_J5Lowerer L := ⟨P, hP, Or.inl rfl⟩
  have hF : PQ4.sf_Below L inst m F := fun q hq => hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hcatF : ∀ q ∈ k.lay.cat.qubits, q < F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hsent : layoutTop RL < sentinel := (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1
  have hWd := (sf_N8_widths P inst m hK).1
  have hscr : 2 ≤ regSize RL.scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]
    unfold Reference.referenceScratchWidth; omega
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout L inst m
  set hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m with hhw
  set hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m with hhs4
  set c := PhaseProductLowerer.Reference.referenceControl L inst m with hcdef
  have hc : c ∈ RL.x.active.qubits := by
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m]
    exact List.mem_cons_self ..
  have hcc : ∀ q ∈ k.lay.cat.qubits ++ k.lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ k.lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hcxo : c ∈ RL.x.ownedQubits := List.mem_append_left _ hc
  have hcF : c < F := hF c (by
    show c ∈ RL.data.ownedQubits ++ RL.work.ownedQubits ++ RL.x.ownedQubits ++ RL.scratch.ownedQubits ++ [RL.flag]
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hcxo)))
  have hcT : c ∉ T := by
    rintro (h | h)
    · exact hdX c hc (Or.inl h)
    · exact absurd h (not_le.mpr hcF)
  have hcC : c ∉ sf16r2_catSet k.lay := fun h => hdX c hc (Or.inr h)
  obtain ⟨hdl, hwl, hfl⟩ := PQ4.sf_below_dwf L inst m F hF
  have hTw : ∀ q, (q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      q ∉ T ∪ sf16r2_catSet k.lay := by
    intro q hq hq'
    have hqF : q < F := by
      rcases hq with h | h | h
      · exact hdl q h
      · exact hwl q h
      · exact h ▸ hfl
    have ho := sf_w_out RL inst.N hw hs4 hlay k.lay hcc htI q (by
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
    rcases hq' with ((h | h) | h) | h
    · exact ho.1 h
    · exact ho.2.2 hq h
    · exact absurd h (not_le.mpr hqF)
    · exact ho.2.1 h
  have hTsub : sf_S0 RL k.lay ∪ sf_Shost RL ⊆ T := fun q hq => Or.inl hq
  have hw1sup := w1GRef_support hSu L hL inst m F hodd hF
  have hGcat : ∀ q ∈ k.lay.cat.qubits, q ∉ (w1GRef L inst m F).qubitSupport := by
    intro q hq h
    have h1 := hcc q (List.mem_append_left _ hq)
    have h2 := hcatF q hq
    rcases hw1sup q h with h' | h' | h' | h'
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inl (sf_grow_owned _ h'))); omega
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h')))); omega
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inr h')))); omega
    · omega
  have hGcl : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (plow (w1GRef L inst m F)) w) := by
    intro w hw'
    rw [plow_w1GRef]
    refine w1_cl h3 h4 L hL inst m F hodd hF _ (fun q hq => Or.inl (Or.inr hq)) (fun q hq => ?_) w hw'
    refine ⟨fun h => hTw q (Or.inl h) hq, fun h => hTw q (Or.inr (Or.inr h)) hq⟩
  have hGled : ledgerUnits (plow (w1GRef L inst m F)) = 0 := by rw [plow_w1GRef]; exact ledger_w1Low _ _ _ _ _
  have hcy : c ∉ RL.data.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hcxo (List.mem_append_left _ h)
  have hcw : c ∉ RL.work.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_work_disjoint hcxo (List.mem_append_left _ h)
  have hcg : c ∉ (RL.data.grow 1).active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hcxo (sf_grow_owned _ h)
  have hcore := fun j (hw' : L.GateWorkspaceOK (qU L inst m F j)) =>
    qcore_KTrA (qs := qs) P hP σ p hσ RL _ inst.N c hw hs4 hcy hcw hcg hscr hWd hlay hcxo hsent T hTsub hTw
      (w1GRef L inst m F) (plain_w1GRef L inst m F) (w1GRef_ne_zE L inst m F) hGcat hGled hGcl
      (PQ4.sf_C_core L inst m _) hw'
  have hUav : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (qU L inst m F j).qubitSupport := by
    intro j q hq h
    have h1 := hcc q (List.mem_append_left _ hq)
    have h' : q < layoutTop RL ∨ q ∈ (w1GRef L inst m F).qubitSupport := qU_supp L inst m F j q h
    rcases h' with h | h
    · omega
    · exact hGcat q hq h
  have hcΛ : c < layoutTop RL := sf_layoutTop_gt RL c (Or.inl hcxo)
  have hH := fun hw' => sf_m16_H_atom (qs := qs) P hP .bands k (j5Classifier RL) T c (by omega) hw'
  have hR := q_rounds_MKTrAs (qs := qs) P hP .bands k (j5Classifier RL) T c (qU L inst m F) hcT hcC hUav hH
    (fun j hw' => (hcore j hw').1) (fun j hw' => (hcore j hw').2) (regSize RL.x.active) hws.2 hws'.2
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hi := sf_initY1_zero (qs := qs) P hP .bands k (j5Classifier RL) (fun _ _ _ => rfl) T RL.data.active hws.1 hn2
  have P2 : sf_Pres qs (T ∪ sf16r2_catSet k.lay) (initY1 RL.data.active) := by
    refine sf_pres_of_write (by simp only [initY1]; split <;> trivial) ?_
    rw [Set.disjoint_left]
    intro q hq hqw
    have hqd : q ∈ RL.data.active.qubits := sf_initY1_writeSupport _ hqw
    have hqg : q ∈ (RL.data.grow 1).active.qubits := by
      simp only [ExtReg.grow, Reg.append, List.mem_append]; exact Or.inl hqd
    exact hTw q (Or.inl hqg) hq
  have T2 : sf_Tr qs L (T ∪ sf16r2_catSet k.lay) (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active))
      hws.1 (AF.fullBoardAF_wsOK L rfl 1 _ hws.1) :=
    sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hMT := sf_MTr_unitary (qs := qs) (L := L) hws.1 (AF.fullBoardAF_wsOK L rfl 1 _ hws.1) T2
  have ha := sf_n3_MKTrAs_unitary (qs := qs) P .bands k 1 (j5Classifier RL) T (initY1 RL.data.active) hws.1
    (hws'.1) 0 hi.1
  have hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (L.lowerM
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))) hws'.1).lowSupport := by
    intro q hq h
    have h1 := sf16r2_lowerM_support P _ hws'.1 q h
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    have h3' := Readout.initY1_qubitSupport _ h2
    have h4' := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ h3')))
    have h5 := hcc q (List.mem_append_left _ hq)
    omega
  have hT2 : ∀ ψ : MState qs, (∀ r, sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs L (qMG L inst m F) hws ψ →
        (∀ r, sf_Cl qs (T ∪ sf16r2_catSet k.lay)
          ((L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ r)) ∧
        MWorkspaceCleanState qs L
          (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws.2
          ((L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ) := by
    intro ψ hψ hwcs
    obtain ⟨c1, e1⟩ := hMT ψ hψ hwcs.1
    have l1 : (L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ c1
    have l2 : (L.lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ =
        (MGate.unitary (initY1 RL.data.active)).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ hwcs.1
    have l3 : (L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (L.lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ :=
      l1.trans (e1.trans l2.symm)
    refine ⟨?_, ?_⟩
    · intro r
      have l4 := l1.trans e1
      rw [l4]
      exact sf_pres_cl P2 (hψ r)
    · rw [l3]; exact hwcs.2
  have hseq := sf_n3_MKTrAs_seq (qs := qs) P hP .bands k 1 (j5Classifier RL) T T
    (MGate.unitary (initY1 RL.data.active)) (readoutRounds (qU L inst m F) c (regSize RL.x.active))
    hws hws'.1 hws'.2 0 _ ha hR hfoot hT2 hws'
  have hb : sf_m16_budgetM P .bands k 1 (j5Classifier RL) (qMG L inst m F) hws =
      0 + sf_m16_budgetM P .bands k 1 (j5Classifier RL)
        (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws.2 := by
    have h := sf_m16_budgetM_seq P .bands k 1 (j5Classifier RL)
      (MGate.unitary (initY1 RL.data.active)) (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws
    have hu := sf_m16_budgetM_unitary P .bands k 1 (j5Classifier RL) (initY1 RL.data.active) hws.1
    rw [hu, hi.2] at h
    exact h
  rw [hb]
  exact hseq

end Gate

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## The surgery is the lowering of `qMG` (kick form and printed form) -/

theorem step1_ne_zE (c N ctrl : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work) :
    ∀ r n, _root_.Shor.step1 c N ctrl y work hw ≠ Gate.zeroExtend r n := by
  intro r n h; unfold _root_.Shor.step1 at h; cases h

theorem step2_ne_zE (N : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work) :
    ∀ r n, _root_.Shor.step2 N y work hw ≠ Gate.zeroExtend r n := by
  intro r n h; unfold _root_.Shor.step2 at h; cases h

theorem lowerGateK_qCore (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (rho : ℚ) (cls : Classifier) (G : Gate) (hG : Plain G) (hGne : ∀ r n, G ≠ Gate.zeroExtend r n)
    (c N ctrl : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work)
    (h : Lw.GateWorkspaceOK (qCoreG G c N ctrl y work hw)) :
    lowerGateK P t Lw k rho cls (qCoreG G c N ctrl y work hw) h =
      LowGate.seq (lowerGateK P t Lw k rho cls _ h.1)
        (LowGate.seq (lowerGateK P t Lw k rho cls _ h.2.1)
          (LowGate.seq (plow G) (lowerGateK P t Lw k rho cls _ h.2.2.2))) := by
  have e := PQ5.sf8_seq3 P t Lw k rho cls (_root_.Shor.step1 c N ctrl y work hw) (_root_.Shor.step2 N y work hw)
    (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)) h
    (SF16.sf_macro_none _ _ (step1_ne_zE _ _ _ _ _ _)) (SF16.sf_macro_none _ _ (step2_ne_zE _ _ _ _))
  rw [show lowerGateK P t Lw k rho cls (qCoreG G c N ctrl y work hw) h = _ from e]
  have e2 : lowerGateK P t Lw k rho cls (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))
      h.2.2 = LowGate.seq (lowerGateK P t Lw k rho cls G h.2.2.1) (lowerGateK P t Lw k rho cls _ h.2.2.2) := by
    simp only [lowerGateK, SF16.sf_macro_none _ _ hGne]
  rw [e2, lowerGateK_plain P t Lw k rho cls hG]

theorem fba_qCore (G : Gate) (hG : Plain G) (hGne : ∀ r n, G ≠ Gate.zeroExtend r n)
    (c N ctrl : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work) :
    AF.fullBoardAF 1 (qCoreG G c N ctrl y work hw) =
      Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw))
        (Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))
          (Gate.seq G (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)))) := by
  unfold qCoreG AF.fullBoardAF
  rw [AF7bP.unextendBy_seq _ _ (step1_ne_zE _ _ _ _ _ _), AF7bP.unextendBy_seq _ _ (step2_ne_zE _ _ _ _),
    AF7bP.unextendBy_seq _ _ hGne, unextend_plain _ _ hG]

theorem lowerGate_fba_qCore (Lw : PhaseProductLowerer) (G : Gate) (hG : Plain G)
    (hGne : ∀ r n, G ≠ Gate.zeroExtend r n) (c N ctrl : ℕ) (y work : ExtReg) (hw : ModMulCircuitWorkspaceOK y work)
    (h : Lw.GateWorkspaceOK (AF.fullBoardAF 1 (qCoreG G c N ctrl y work hw))) :
    ∃ (h1 : Lw.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw)))
      (h2 : Lw.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)))
      (h5 : Lw.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))),
      Lw.lowerGate (AF.fullBoardAF 1 (qCoreG G c N ctrl y work hw)) h =
        LowGate.seq (Lw.lowerGate _ h1) (LowGate.seq (Lw.lowerGate _ h2) (LowGate.seq (plow G) (Lw.lowerGate _ h5))) := by
  have e := fba_qCore G hG hGne c N ctrl y work hw
  have h' := h
  rw [e] at h'
  refine ⟨h'.1, h'.2.1, h'.2.2.2, ?_⟩
  rw [PhaseProductLowerer.lowerGate_congr Lw e h h']
  show LowGate.seq _ (LowGate.seq _ (LowGate.seq (Lw.lowerGate G h'.2.2.1) _)) = _
  rw [lowerGate_plain Lw hG]

/-- `qSurgery` of lowered rounds (kick form). -/
theorem roundsK_surgery (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (rho : ℚ) (cls : Classifier) (w : LowGate) (UJ UQ : ℕ → Gate) (c : ℕ)
    (hJ : ∀ j, Lw.GateWorkspaceOK (UJ j)) (hQ : ∀ j, Lw.GateWorkspaceOK (UQ j))
    (he : ∀ j, replace34 w (lowerGateK P t Lw k rho cls (UJ j) (hJ j)) = lowerGateK P t Lw k rho cls (UQ j) (hQ j))
    (r : ℕ) (hwsJ : MWorkspaceOK Lw (readoutRounds UJ c r)) (hwsQ : MWorkspaceOK Lw (readoutRounds UQ c r)) :
    qSurgery w (lowerMK P t Lw k rho cls (readoutRounds UJ c r) hwsJ) =
      lowerMK P t Lw k rho cls (readoutRounds UQ c r) hwsQ := by
  rw [PQ5.sf_lowerMK_rounds P t Lw k rho cls UJ c hJ r hwsJ, PQ5.sf_lowerMK_rounds P t Lw k rho cls UQ c hQ r hwsQ,
    PQ5.sf_roundsAux_surgery w LowGate.id _ _ _ c r]
  congr 1
  funext j
  exact he j

/-- `qSurgery` of lowered rounds (printed form). -/
theorem roundsP_surgery (Lw : PhaseProductLowerer) (w : LowGate) (UJ UQ : ℕ → Gate) (c : ℕ)
    (he : ∀ j (hJ : Lw.GateWorkspaceOK (UJ j)) (hQ : Lw.GateWorkspaceOK (UQ j)),
      replace34 w (Lw.lowerGate (UJ j) hJ) = Lw.lowerGate (UQ j) hQ) :
    ∀ (r : ℕ) (hwsJ : MWorkspaceOK Lw (readoutRounds UJ c r)) (hwsQ : MWorkspaceOK Lw (readoutRounds UQ c r)),
      qSurgery w (lowerM Lw (readoutRounds UJ c r) hwsJ) = lowerM Lw (readoutRounds UQ c r) hwsQ
  | 0, _, _ => by simp [readoutRounds, lowerM, qSurgery, PhaseProductLowerer.lowerGate]
  | r + 1, hwsJ, hwsQ => by
    rw [PQ4.sf_N8a_surgery_succ, roundsP_surgery Lw w UJ UQ c he r hwsJ.1 hwsQ.1, he r hwsJ.2.2.1 hwsQ.2.2.1]
    rfl

theorem surgery_top (w I : LowGate) (H : LowGate) (U : ℕ → LowGate) (c : ℕ) (Z : LowGate) (r : ℕ) :
    qSurgery w (MLowGate.seq (MLowGate.unitary I) (PQ5.sf_roundsAux H U c Z r)) =
      MLowGate.seq (MLowGate.unitary I) (PQ5.sf_roundsAux H (fun j => replace34 w (U j)) c Z r) := by
  rw [PQ5.sf_rounds_root, PQ5.sf_roundsAux_surgery w I Z H U c r]
  rfl

section Ref
variable (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m F : ℕ)

/-- **The kick-form quotient board is the kick-form lowering of `qMG`.** -/
theorem quotientK_eq (mode : KMode) :
    quotientSemiclassicalK P σ p inst m F mode =
      lowerMK P .bands (ofPolicyShaved P) (j5Run σ p (RLr (ofPolicyShaved P) inst m) mode) 1
        (j5Classifier (RLr (ofPolicyShaved P) inst m)) (qMG (ofPolicyShaved P) inst m F)
        (qMG_wsOK (ofPolicyShaved P) inst m F) := by
  have hJ : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (semiclassicalMultipliers inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
      (regSize (RLr (ofPolicyShaved P) inst m).x.active)
      (RLr (ofPolicyShaved P) inst m).data (RLr (ofPolicyShaved P) inst m).work
      (RLr (ofPolicyShaved P) inst m).scratch (RLr (ofPolicyShaved P) inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) j) :=
    fun j => PQ4.sf_C_core (ofPolicyShaved P) inst m _
  unfold quotientSemiclassicalK KickBoards.j5SemiclassicalK
  simp only [ReferenceAF.j5SemiclassicalGate, orderFindingSemiclassical, qMG, lowerMK]
  rw [PQ5.sf_lowerMK_rounds P .bands (ofPolicyShaved P) _ 1 _ _ _ hJ,
    PQ5.sf_lowerMK_rounds P .bands (ofPolicyShaved P) _ 1 _ _ _ (qU_wsOK (ofPolicyShaved P) inst m F), surgery_top]
  congr 2
  funext j
  dsimp only [qU, semiclassicalMultipliers]
  refine Eq.trans ?_ (lowerGateK_qCore P .bands (ofPolicyShaved P) _ 1 _ _ (plain_w1GRef (ofPolicyShaved P) inst m F)
    (w1GRef_ne_zE (ofPolicyShaved P) inst m F) _ _ _ _ _ _ _).symm
  rw [plow_w1GRef, PQ5.sf_C2_N7c P .bands (ofPolicyShaved P) _ 1 _ _ _ _ _ _ _ _ _ _ (hJ j)]
  rfl

/-- **The printed quotient board is the printed lowering of `qMG`.** -/
theorem quotientP_eq (hws : MWorkspaceOK (ofPolicyShaved P)
    (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F))) :
    quotientSemiclassical P inst m F =
      (ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F)) hws := by
  have hJws := ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _
    (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m
      (regSize (RLr (ofPolicyShaved P) inst m).x.active))
  obtain ⟨hI, hR, -, e2⟩ := PQ4.sf_N8b_surgery_top (ofPolicyShaved P) (w1Ref (ofPolicyShaved P) inst m F) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
    (regSize (RLr (ofPolicyShaved P) inst m).x.active)
    (RLr (ofPolicyShaved P) inst m).data (RLr (ofPolicyShaved P) inst m).work
    (RLr (ofPolicyShaved P) inst m).scratch (RLr (ofPolicyShaved P) inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) hJws
  have hmap : ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F) =
      MGate.seq (MGate.unitary (AF.fullBoardAF 1 (initY1 (RLr (ofPolicyShaved P) inst m).data.active)))
        (readoutRounds (fun j => AF.fullBoardAF 1 (qU (ofPolicyShaved P) inst m F j))
          (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
          (regSize (RLr (ofPolicyShaved P) inst m).x.active)) := by
    simp only [qMG, ReferenceAF.mapUnitary]
    rw [PhaseProductLowerer.ReferenceAF.mapUnitary_readoutRounds (AF.fullBoardAF 1) (fun q => rfl) rfl]
  have e0 : quotientSemiclassical P inst m F = qSurgery (w1Ref (ofPolicyShaved P) inst m F)
      ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical inst.a inst.N (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
          (regSize (RLr (ofPolicyShaved P) inst m).x.active)
          (RLr (ofPolicyShaved P) inst m).data (RLr (ofPolicyShaved P) inst m).work
          (RLr (ofPolicyShaved P) inst m).scratch (RLr (ofPolicyShaved P) inst m).flag
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m))) hJws) := rfl
  rw [e0, e2]
  revert hws
  rw [hmap]
  intro hws
  show MLowGate.seq (MLowGate.unitary _) _ =
    MLowGate.seq (MLowGate.unitary ((ofPolicyShaved P).lowerGate _ hws.1)) (lowerM (ofPolicyShaved P) _ hws.2)
  rw [PhaseProductLowerer.lowerGate_congr (ofPolicyShaved P) rfl hI hws.1]
  congr 1
  refine roundsP_surgery (ofPolicyShaved P) (w1Ref (ofPolicyShaved P) inst m F) _ _ _ (fun j hJ hQ => ?_) _ hR hws.2
  dsimp only [qU, semiclassicalMultipliers] at hJ hQ ⊢
  obtain ⟨h1, h2, h3, h4, h5, hs⟩ := PQ4.sf_core_shape (ofPolicyShaved P) _ inst.N _ _ _ _ _ _ _ hJ
  obtain ⟨g1, g2, g5, eq⟩ := lowerGate_fba_qCore (ofPolicyShaved P) _ (plain_w1GRef (ofPolicyShaved P) inst m F)
    (w1GRef_ne_zE (ofPolicyShaved P) inst m F) _ _ _ _ _ _ hQ
  rw [eq, replace34, hs, plow_w1GRef]

end Ref

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## The lowered quotient run is clean (`semiclassical_clean` with W1 for Steps 3-4) -/

section Clean
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem gwcs_plain (L : PhaseProductLowerer) : ∀ {G : Gate}, Plain G → ∀ (h : L.GateWorkspaceOK G) (ψ : qs.State),
    L.GateWorkspaceCleanState qs G h ψ
  | _, .id, _, _ => trivial
  | _, .X _, _, _ => trivial
  | _, .CNOT _ _, _, _ => trivial
  | _, .Toffoli _ _ _, _, _ => trivial
  | _, .zeroExtend _ _, _, _ => trivial
  | _, .zeroDealloc _ _, _, _ => trivial
  | _, .seq h1 h2, h, ψ => ⟨gwcs_plain L h1 h.1 ψ, gwcs_plain L h2 h.2 _⟩

/-- A Step whose lowered run keeps J5's clean class, and writes only below `F`, keeps the quotient invariant. -/
theorem lcr_inv (L : PhaseProductLowerer) (hP : L.policy.Admissible) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (G : Gate) (hG : G.NoIdeal) (hwr : ∀ q ∈ G.sf_writeSupport, q < F) (hws : L.GateWorkspaceOK G) (φ : qs.State)
    (hφ : PQ4.sf_Inv qs L inst m F φ)
    (hr : PhaseProductLowerer.LoweredCleanResult qs L (Readout.SemiclassicalCleanState qs (RLr L inst m).data (RLr L inst m).work
      (RLr L inst m).scratch) G hws φ) :
    PhaseProductLowerer.LoweredCleanResult qs L (PQ4.sf_Inv qs L inst m F) G hws φ := by
  refine ⟨hr.1, hr.2, ?_⟩
  rw [PhaseProductLowerer.lowerGate_correctness qs L hP G hws φ hr.1]
  refine AFP12.sf_pres_cl (AFP12.sf_pres_of_write hG ?_) hφ.2
  rw [Set.disjoint_left]
  intro q hq hq'
  exact absurd (hwr q hq') (not_lt.mpr hq)

set_option maxHeartbeats 2000000 in
theorem lcr_qU (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5Lowerer L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) (j : ℕ)
    (hws : L.GateWorkspaceOK (qU L inst m F j)) (φ : qs.State) (hφ : PQ4.sf_Inv qs L inst m F φ) :
    PhaseProductLowerer.LoweredCleanResult qs L (PQ4.sf_Inv qs L inst m F) (qU L inst m F j) hws φ := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hneed : L.need = AF.zeroNeed := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> rfl
  set c' := (inst.a ^ (2 ^ (regSize (RLr L inst m).x.active - 1 - j))) % inst.N with hc'
  obtain ⟨hr1, hr2, hr5⟩ := PQ4.sf_C_lr125 (qs := qs) L hP (RLr L inst m).data (RLr L inst m).work
    (RLr L inst m).scratch c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m) (RLr L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  have hn := Readout.cmodMul_noIdeal (cm := c') (N := inst.N)
    (c := PhaseProductLowerer.Reference.referenceControl L inst m) (flag := (RLr L inst m).flag)
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, -, -, n5⟩ := hn
  obtain ⟨ws1, ws2, -, -, ws5⟩ := SF16.sf_w_steps c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
    (_root_.Shor.step5Constant c' inst.N) (RLr L inst m).data (RLr L inst m).work (RLr L inst m).scratch
    (RLr L inst m).flag (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  obtain ⟨hdl, hwl, hfl⟩ := PQ4.sf_below_dwf L inst m F hF
  have hlt : ∀ q, (q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨ q ∈ (RLr L inst m).work.active.qubits ∨
      q = (RLr L inst m).flag) → q < F := by
    rintro q (h | h | h)
    · exact hdl q h
    · exact hwl q h
    · exact h ▸ hfl
  have hws' : L.GateWorkspaceOK (Gate.seq (_root_.Shor.step1 c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
      (RLr L inst m).data (RLr L inst m).work (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))
      (Gate.seq (_root_.Shor.step2 inst.N (RLr L inst m).data (RLr L inst m).work
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))
        (Gate.seq (w1GRef L inst m F) (_root_.Shor.step5 (_root_.Shor.step5Constant c' inst.N) inst.N
          (PhaseProductLowerer.Reference.referenceControl L inst m) (RLr L inst m).data (RLr L inst m).work
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))))) := hws
  -- one round's round shape, for W1 = Steps 3-4 (`sf_N5_w1_eq_steps34`)
  obtain ⟨u1, u2, u3, u4, u5, hu, -⟩ := PQ4.sf_Nshape_round L hL inst m c'
    (AF.fullBoardAF_wsOK L hneed 1 _ (PQ4.sf_C_core L inst m c'))
  have l1 := lcr_inv (qs := qs) L hP inst m F _ n1 (fun q hq => hlt q (ws1 q hq)) hws'.1 φ hφ (hr1 hws'.1 φ hφ.1)
  set φ1 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.1) φ with hφ1
  have l2 := lcr_inv (qs := qs) L hP inst m F _ n2 (fun q hq => hlt q (ws2 q hq)) hws'.2.1 φ1 l1.2
    (hr2 hws'.2.1 φ1 l1.2.1)
  set φ2 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.2.1) φ1 with hφ2
  have lW : PhaseProductLowerer.LoweredCleanResult qs L (PQ4.sf_Inv qs L inst m F) (w1GRef L inst m F) hws'.2.2.1 φ2 := by
    refine ⟨gwcs_plain L (plain_w1GRef L inst m F) _ _, ?_⟩
    rw [lowerGate_plain L (plain_w1GRef L inst m F), plow_w1GRef]
    exact (PQ4.sf_N5_w1_eq_steps34 h3 h4 L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu φ2 l2.2).2
  set φ3 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.2.2.1) φ2 with hφ3
  have l5 := lcr_inv (qs := qs) L hP inst m F _ n5 (fun q hq => hlt q (ws5 q hq)) hws'.2.2.2 φ3 lW.2
    (hr5 hws'.2.2.2 φ3 lW.2.1)
  exact PhaseProductLowerer.LoweredCleanResult.seq hws φ l1 (PhaseProductLowerer.LoweredCleanResult.seq hws'.2 φ1 l2
    (PhaseProductLowerer.LoweredCleanResult.seq hws'.2.2 φ2 lW l5))

variable [MeasureClass qs]

theorem rounds_clean (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5Lowerer L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) :
    ∀ (n : ℕ) (hws : MWorkspaceOK L (readoutRounds (qU L inst m F)
      (PhaseProductLowerer.Reference.referenceControl L inst m) n)),
    PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F)
      (readoutRounds (qU L inst m F) (PhaseProductLowerer.Reference.referenceControl L inst m) n) hws := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hoff := Readout.offClean_of_layout hl
  have hcF : PhaseProductLowerer.Reference.referenceControl L inst m ∉ {q | F ≤ q} := by
    intro hc
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m
    have hmem : PhaseProductLowerer.Reference.referenceControl L inst m ∈ (RLr L inst m).x.ownedQubits :=
      List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self)
    have := hF _ (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)))
    exact absurd hc (not_le.mpr this)
  have hH : ∀ h : L.GateWorkspaceOK (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)),
      PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F)
        (.unitary (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m))) h :=
    fun h => PhaseProductLowerer.MCleanPreserving.free hP (WorkspaceFree.H _) h fun φ hφ =>
      ⟨Readout.cleanState_H hoff hφ.1, AFP12.sf_pres_cl (AFP12.sf_pres_of_write (U := Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) trivial (by
        rw [Set.disjoint_left]
        intro q hq hq'
        simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hq'
        exact hcF (hq' ▸ hq))) hφ.2⟩
  intro n
  induction n with
  | zero =>
      intro hws
      exact PhaseProductLowerer.MCleanPreserving.free hP WorkspaceFree.id hws fun φ hφ => by rw [qs.eval_id]; exact hφ
  | succ k ih =>
      intro hws
      refine PhaseProductLowerer.MCleanPreserving.seq hws (ih hws.1) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ (hH _) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ ?_ ?_
      · exact PhaseProductLowerer.MCleanPreserving.unitary _ fun φ hφ => lcr_qU h3 h4 L hL inst m F hodd hF k _ φ hφ
      refine PhaseProductLowerer.MCleanPreserving.seq _ (PhaseProductLowerer.MCleanPreserving.ffPhase _ fun θ _ hφ =>
        ⟨Readout.cleanState_Phase θ hφ.1, AFP12.sf_cl_evalL_phase _ _ hφ.2⟩) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ (hH _) ?_
      exact PhaseProductLowerer.MCleanPreserving.measureReset hP _ ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
        fun b _ hφ => ⟨Readout.cleanState_measureResetBranch hoff b hφ.1, AFP12.sf_cl_measureResetBranch hcF b hφ.2⟩

/-- **`MWorkspaceCleanState` of the quotient gate from the all-zero ket.** -/
theorem qMG_clean (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5Lowerer L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F)
    (hws : MWorkspaceOK L (qMG L inst m F)) :
    MWorkspaceCleanState qs L (qMG L inst m F) hws (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  obtain ⟨hinit, -⟩ := PQ4.sf_N10_start (qs := qs) L hL inst m F hodd hF
    (by show L.GateWorkspaceOK (AF.fullBoardAF 1 (initY1 (RLr L inst m).data.active))
        rw [AFP12.sf_fullBoardAF_initY1]; exact hws.1)
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m
  obtain ⟨hdl, -, -⟩ := PQ4.sf_below_dwf L inst m F hF
  have hall : PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F) (qMG L inst m F) hws :=
    PhaseProductLowerer.MCleanPreserving.seq hws
      (PhaseProductLowerer.MCleanPreserving.free hP (workspaceFree_initY1 _) hws.1 fun φ hφ =>
        ⟨Readout.cleanState_initY1 (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hφ.1,
          AFP12.sf_pres_cl (AFP12.sf_pres_of_write (by simp only [initY1]; split <;> trivial) (by
            rw [Set.disjoint_left]
            intro q hq hq'
            have hqd := AFP12.sf_initY1_writeSupport _ hq'
            have : q ∈ ((RLr L inst m).data.grow 1).active.qubits := by
              simp only [ExtReg.grow, Reg.append, List.mem_append]; exact Or.inl hqd
            exact absurd (hdl q this) (not_lt.mpr hq))) hφ.2⟩)
      (rounds_clean h3 h4 L hL inst m F hodd hF _ hws.2)
  exact (hall _ hinit).1

end Clean

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## Assembly -/

section Assembly
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem qMG_numMeas (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    (qMG L inst m F).numMeas = regSize (RLr L inst m).x.active := by
  simp only [qMG, MGate.numMeas, Readout.numMeas_readoutRounds, zero_add]

theorem qMG_avoid (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) (C : List ℕ)
    (hC : ∀ q ∈ C, layoutTop (RLr L inst m) ≤ q ∧ q ∉ (w1GRef L inst m F).qubitSupport) :
    ∀ q ∈ C, q ∉ (qMG L inst m F).qubitSupport := by
  have hc : PhaseProductLowerer.Reference.referenceControl L inst m ∈ (RLr L inst m).x.ownedQubits := by
    refine List.mem_append_left _ ?_
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m]
    exact List.mem_cons_self ..
  have hcl := sf_layoutTop_gt (RLr L inst m) _ (Or.inl hc)
  have hcC : PhaseProductLowerer.Reference.referenceControl L inst m ∉ C := fun h => by
    have := (hC _ h).1; omega
  have hU : ∀ j, ∀ q ∈ C, q ∉ (qU L inst m F j).qubitSupport := by
    intro j q hq h
    rcases qU_supp L inst m F j q h with h | h
    · have := (hC q hq).1; omega
    · exact (hC q hq).2 h
  intro q hq h
  simp only [qMG, MGate.qubitSupport, Set.mem_union] at h
  rcases h with h | h
  · have h3 := Readout.initY1_qubitSupport _ h
    have := sf_layoutTop_gt (RLr L inst m) q (Or.inr (Or.inl (List.mem_append_left _ h3)))
    have := (hC q hq).1; omega
  · exact q_rounds_avoid _ _ C hcC hU _ q hq h

/-- The kick distance of the quotient board (lane K's `sf_m16_assembly`). -/
theorem q_assembly (h3 : Step3Stmt) (h4 : Step4Stmt) (hSu : SupportStmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofPolicyShaved P) (j5Run σ p (RLr (ofPolicyShaved P) inst m)) inst m F) :
    Readout.l2 (regSize (RLr (ofPolicyShaved P) inst m).x.active)
      ((quotientSemiclassicalK P σ p inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis)))) -
        (quotientSemiclassical P inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (quotientSemiclassicalK P σ p inst m F .ledger)) := by
  have hL : PQ4.sf_J5Lowerer (ofPolicyShaved P) := ⟨P, hP, Or.inl rfl⟩
  have hF : PQ4.sf_Below (ofPolicyShaved P) inst m F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hws := qMG_wsOK (ofPolicyShaved P) inst m F
  have hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _ hws
  have hfit : LayoutFits (sf_catForm σ) p (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_AttK qs (j5Run σ p (RLr (ofPolicyShaved P) inst m))
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hcl : ∀ r, AFP12.sf_Cl qs
      (TQ (RLr (ofPolicyShaved P) inst m) (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay F ∪
        sf16r2_catSet (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hwcs := qMG_clean (qs := qs) h3 h4 (ofPolicyShaved P) hL inst m F hodd hF hws
  have h := q_gate_MKTrAs (qs := qs) h3 h4 hSu P hP σ p hσ inst m hK F hodd hW1 hws hws' _ hcl hwcs 0
  rw [zero_add, qMG_numMeas, Readout.l2_init, ket_norm_one, mul_one] at h
  rw [quotientK_eq P σ p inst m F .gadget, quotientP_eq P inst m F hws', hinit,
    quotientK_eq P σ p inst m F .ledger]
  exact h

/-- The printed quotient board from the catalyst's start state meets the reference bound. -/
theorem q_printed_success (h3 : Step3Stmt) (h4 : Step4Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (m : ℕ) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofPolicyShaved P) (j5Run σ p (RLr (ofPolicyShaved P) inst m)) inst m F) :
    _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (RLr (ofPolicyShaved P) inst m).x.active) (ord inst.a inst.N inst.coprime)
        (2 ^ regSize (RLr (ofPolicyShaved P) inst m).x.active)
        ((quotientSemiclassical P inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) := by
  have hF : PQ4.sf_Below (ofPolicyShaved P) inst m F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hcatF : ∀ q ∈ (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay.cat.qubits, q < F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hcc : ∀ q ∈ (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay.cat.qubits ++
      (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay.car.qubits, layoutTop (RLr (ofPolicyShaved P) inst m) ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have hL : PQ4.sf_J5Lowerer (ofPolicyShaved P) := ⟨P, hP, Or.inl rfl⟩
  have hfit : LayoutFits (sf_catForm σ) p (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_Att qs (sf_catForm σ) p (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_Att qs (sf_catForm σ) p (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hws := qMG_wsOK (ofPolicyShaved P) inst m F
  have hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofPolicyShaved P) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _ hws
  have hw1sup := w1GRef_support supportStmt (ofPolicyShaved P) hL inst m F hodd hF
  have hsupp : ∀ q ∈ (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay.cat.qubits,
      q ∉ (quotientSemiclassical P inst m F).lowSupport := by
    intro q hq hq'
    rw [quotientP_eq P inst m F hws'] at hq'
    have h1 := sf16r2_lowerM_support P _ hws' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    refine qMG_avoid (ofPolicyShaved P) inst m F _ (fun q hq => ⟨hcc q (List.mem_append_left _ hq), fun h => ?_⟩) q hq h2
    have hqF := hcatF q hq
    have hqT := hcc q (List.mem_append_left _ hq)
    rcases hw1sup q h with h' | h' | h' | h'
    · have := sf_layoutTop_gt (RLr (ofPolicyShaved P) inst m) q (Or.inr (Or.inl (sf_grow_owned _ h'))); omega
    · have := sf_layoutTop_gt (RLr (ofPolicyShaved P) inst m) q
        (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h')))); omega
    · have := sf_layoutTop_gt (RLr (ofPolicyShaved P) inst m) q (Or.inr (Or.inr (Or.inr (Or.inr h')))); omega
    · omega
  have hcomm := sf16r2_Att_comm_M_proof (qs := qs) (sf_catForm σ) p
    (j5Run σ p (RLr (ofPolicyShaved P) inst m)).lay (quotientSemiclassical P inst m F) hsupp
    (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))
  have htr := AFP12.sf_semiclassical_transport (qs := qs) P hP inst m
  have hcl := sf_n3_semi_cat_clean (qs := qs) P hP σ p hσ inst m hK
  have heq := PQ4.sf_N11_eq_policy (qs := qs) h3 h4 P hP inst m F hodd hF
  have hprob : ∀ rec, recordProb
      ((quotientSemiclassical P inst m F).eval
        (MState.init (runState qs (j5Run σ p (RLr (ofPolicyShaved P) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) rec =
      recordProb ((quotientSemiclassical P inst m F).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) rec := by
    intro rec
    rw [hinit, hcomm]
    unfold recordProb
    rw [sf16r2_Att_norm _ _ _ hfit _ (by rw [heq, htr]; exact hcl rec)]
  rw [Readout.probability_of_success_M_congr _ _ _ _ _ hprob]
  exact quotientSemiclassicalCorrect P hP qs m T hT inst F hodd hF

end Assembly

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-- **P-Q5 claim C1: the kick-form quotient board's success bound**, the workbench statement, closed (lane K's
K5 transport, P-Q1a/P-Q2/P-Q3/P-Q4). -/
theorem quotientSemiclassicalKickCorrect (P : ShorLoweringPolicy) : QuotientSemiclassicalKickCorrectStmt P := by
  intro hP σ p hσ _hfam qs _ _ _ _ m T hT inst F hodd hK RL hW1
  have h16 := PQ5c.q_assembly (qs := qs) step3Stmt step4Stmt supportStmt P hP σ p hσ inst m hK F hodd hW1
  have hn := sf_n3_runState_norm_one (qs := qs) P σ p hσ inst m hK
  have hws := PQ5c.qMG_wsOK (ofPolicyShaved P) inst m F
  have hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (PQ5c.qMG (ofPolicyShaved P) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _ hws
  have hP' : (ofPolicyShaved P).policy.Admissible := hP
  have hu : Readout.l2 (regSize RL.x.active) ((quotientSemiclassicalK P σ p inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientSemiclassicalK P σ p inst m F)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientSemiclassicalK P σ p inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientK_eq P σ p inst m F .gadget, sf_n3_measureCount_lowerMK, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hv : Readout.l2 (regSize RL.x.active) ((quotientSemiclassical P inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientSemiclassical P inst m F)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientSemiclassical P inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientP_eq P inst m F hws', sf_n3_measureCount_lowerM_mapUnitary, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hps := PQ5c.q_printed_success (qs := qs) step3Stmt step4Stmt P hP σ p hσ m T hT inst hK F hodd hW1
  have h3 := sf_N3_measured_prob (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active) rfl _ _ hu hv _ h16
  exact le_trans (sub_le_sub_right hps _) h3

end Shor.AF.Quotient
