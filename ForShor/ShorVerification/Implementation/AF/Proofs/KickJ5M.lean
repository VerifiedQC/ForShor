import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Final
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# The semiclassical J5 measured transport `MKTrA_j5` (package P-AF16m, promoted; `sf_runs/P-AF16m/run1`)

`SF16.sf_m16_MKTrA_j5_of_qft (hqft : sf16r2_KTrA_qft_Stmt) : sf16r2_MKTrA_j5_Stmt` and `sf_m16_MKTrA_j5_of_core`. Run
declarations verbatim; no `sorry`.
-/

namespace Shor.AF.SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section m16
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

/-- The ledger budget of a measured gate: `epsOf` of the ledger units of the ledger-mode kicked circuit
(the `MGate` analogue of `sf_budget`). -/
noncomputable abbrev sf_m16_budgetM (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) g) : ℝ :=
  epsOf k.p (ledgerUnitsM (lowerMK P t (ofPolicyShaved P) (k.withMode .ledger) rho cls g hws))

/-- **N1 (budget additivity).** `budgetM` of `seq` is the sum, of `unitary g` is `sf_budget g`, of
`measureReset`/`ffPhase` is `0`. Use: unfold `lowerMK`/`ledgerUnitsM`, `epsOf` is linear in the units
(cf. `sf16r2_budget_seq_adj`, `sf_n3_*` measureCount lemmas). -/
theorem sf_m16_budgetM_seq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (a b : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b)) :
    sf_m16_budgetM P t k rho cls (MGate.seq a b) hws =
      sf_m16_budgetM P t k rho cls a hws.1 + sf_m16_budgetM P t k rho cls b hws.2 := by
  unfold sf_m16_budgetM
  show epsOf k.p (ledgerUnitsM (MLowGate.seq _ _)) = _
  simp only [ledgerUnitsM, epsOf]
  push_cast
  ring

theorem sf_m16_budgetM_unitary (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK g) :
    sf_m16_budgetM P t k rho cls (MGate.unitary g) hws = sf_budget P t k rho cls g hws := by
  rfl

theorem sf_m16_budgetM_meas (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (q j : ℕ) (hw1 : MWorkspaceOK (ofPolicyShaved P) (MGate.measureReset q))
    (hw2 : MWorkspaceOK (ofPolicyShaved P) (MGate.ffPhase q j)) :
    sf_m16_budgetM P t k rho cls (MGate.measureReset q) hw1 = 0 ∧
    sf_m16_budgetM P t k rho cls (MGate.ffPhase q j) hw2 = 0 := by
  constructor <;> simp [sf_m16_budgetM, lowerMK, ledgerUnitsM, epsOf]

omit [MeasureClass qs] in
/-- **N2 (H atom).** `H c` has zero kick error and zero budget when `c ≠ sentinel`. Use: `lowerGateK` of an
atom is the printed circuit (`sf16r2_KTrA_atom_proof`, `sf16r2_KTrA_of_eq`, `sf16r2_ledger_eq_zero`,
`sf_printed_foot_sub`; pattern of `sf_Hreg_zero`). -/
theorem sf_m16_H_atom (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c : ℕ) (hc : c ≠ sentinel)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.H c)) :
    sf16r2_KTrA qs P t k 1 cls T (Gate.H c) hws 0 ∧ sf_budget P t k 1 cls (Gate.H c) hws = 0 := by
  have e : ∀ k' : KRun, lowerGateK P t (ofPolicyShaved P) k' 1 cls (Gate.H c) hws =
      sf_printed P (Gate.H c) hws := fun k' => rfl
  refine ⟨sf16r2_KTrA_of_eq P t k 1 cls T _ hws (e k), ?_⟩
  unfold sf_budget
  rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero]
  · simp [epsOf]
  · intro h
    have := sf_printed_foot_sub P _ hws sentinel h
    simp only [Gate.qubitSupport, Set.mem_singleton_iff] at this
    exact hc this.symm

omit [MeasureClass qs] in
/-- **N3 (core round facts, from `hcore`).** For the multiplier `U j` of the semiclassical circuit
(`semiclassicalMultipliers`), control `c` in the exponent register: (a) `KTrA` with budget `sf_budget`;
(b) the printed and the lowered circuit agree on clean workspace states and preserve `Cl (T_H ∪ Cat)`.
Use: `hcore` instantiated as in `sf_modExp` (`hl`, `hcs`, `hcy`, `hcw`, `hcg` from `hlay`), and `sf_core_hop`. -/
theorem sf_m16_core_round (hcore : sf_core_corrStmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N c m' : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hW : sf_widthsOK RL) (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hscr : 2 ≤ regSize RL.scratch.active) (hctrl : c ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel)
    (j : ℕ)
    (hws : (ofPolicyShaved P).GateWorkspaceOK
      (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j)) :
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws) ∧
    ∀ w : qs.State,
      AFP12.sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs
        (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws w →
      LowerGateClass.evalL (qs := qs) (((ofPolicyShaved P).lowerGate
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws)) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws) w ∧
      AFP12.sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
        (LowerGateClass.evalL (qs := qs) (((ofPolicyShaved P).lowerGate
          (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j) hws)) w) := by
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hcy : c ∉ RL.data.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hctrl (List.mem_append_left _ h)
  have hcw : c ∉ RL.work.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_work_disjoint hctrl (List.mem_append_left _ h)
  have hcg : c ∉ (RL.data.grow 1).active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hctrl (sf_grow_owned _ h)
  have hcs : c ∉ RL.scratch.ownedQubits := fun h =>
    List.disjoint_left.mp hlay.exponent_scratch_disjoint hctrl h
  have hl : ModMulCoreLayout RL.data RL.work RL.flag c := by
    refine ⟨hw.2.2, ?_, hs4.flag_not_work, fun h => List.disjoint_left.mp hlay.exponent_data_disjoint hctrl h,
      fun h => List.disjoint_left.mp hlay.exponent_work_disjoint hctrl h, fun h => hlay.flag_outside_exponent (h ▸ hctrl)⟩
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have hws0 : (ofPolicyShaved P).GateWorkspaceOK
      (CmodMulInPlaceCore ((a ^ 2 ^ (m' - 1 - j)) % N) N c RL.data RL.work RL.scratch RL.flag hw hs4) := hws
  refine ⟨?_, ?_⟩
  · exact hcore (qs := qs) P hP σ p hσ RL ((a ^ 2 ^ (m' - 1 - j)) % N) N c hw hs4 hl hcs hcy hcw hcg hscr hW hlay
      hctrl hsent hws0
  · intro w hCl hcl
    obtain ⟨he, hc5⟩ := sf_core_hop (qs := qs) P hP RL ((a ^ 2 ^ (m' - 1 - j)) % N) N c hw hs4 hl hcs hcy hcw hcg hlay
      (j5Run σ p RL).lay hcc htI hws0 w hCl hcl
    exact ⟨he.symm, by have h := hc5; rw [he] at h; exact h⟩

/-! ### helpers for N4 -/

/-- Agreement of the lowering of the mapped (printed) program with the lowering of the program, and
`S`-cleanliness of the result, on `S`-clean states with clean workspace. -/
noncomputable def sf_m16_h_Agree (P : ShorLoweringPolicy) (S : Set ℕ) (a : MGate)
    (hws : MWorkspaceOK (ofPolicyShaved P) a)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a)) : Prop :=
  ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs S (ψ r)) → MWorkspaceCleanState qs (ofPolicyShaved P) a hws ψ →
    ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hws').eval ψ =
        ((ofPolicyShaved P).lowerM a hws).eval ψ ∧
      ∀ r, AFP12.sf_Cl qs S (((ofPolicyShaved P).lowerM a hws).eval ψ r)

theorem sf_m16_h_agree_seq (P : ShorLoweringPolicy) (_hP : P.Admissible) (S : Set ℕ) (a b : MGate)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ha : sf_m16_h_Agree (qs := qs) P S a hws.1 hws'.1) (hb : sf_m16_h_Agree (qs := qs) P S b hws.2 hws'.2) :
    sf_m16_h_Agree (qs := qs) P S (MGate.seq a b) hws hws' := by
  intro ψ hψ hc
  obtain ⟨e1, c1⟩ := ha ψ hψ hc.1
  obtain ⟨e2, c2⟩ := hb _ c1 hc.2
  refine ⟨?_, c2⟩
  show ((ofPolicyShaved P).lowerM _ hws'.2).eval (((ofPolicyShaved P).lowerM _ hws'.1).eval ψ) =
    ((ofPolicyShaved P).lowerM b hws.2).eval (((ofPolicyShaved P).lowerM a hws.1).eval ψ)
  rw [e1]; exact e2

theorem sf_m16_h_agree_of_MPres (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (a : MGate)
    (hws : MWorkspaceOK (ofPolicyShaved P) a)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hpres : AFP12.sf_MPres qs S a)
    (heq : ∀ ψ : MState qs, MWorkspaceCleanState qs (ofPolicyShaved P) a hws ψ →
      ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hws').eval ψ =
        ((ofPolicyShaved P).lowerM a hws).eval ψ) :
    sf_m16_h_Agree (qs := qs) P S a hws hws' := by
  have hP' : (ofPolicyShaved P).policy.Admissible := hP
  intro ψ hψ hc
  refine ⟨heq ψ hc, fun r => ?_⟩
  rw [PhaseProductLowerer.lowerM_eval hP' a hws ψ hc]
  exact hpres ψ hψ r

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_m16_h_pres_H (S : Set ℕ) (c : ℕ) (hc : c ∉ S) : AFP12.sf_Pres qs S (Gate.H c) := by
  refine AFP12.sf_pres_of_write trivial ?_
  simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
  exact hc

theorem sf_m16_h_agree_H (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (c : ℕ) (hc : c ∉ S)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.unitary (Gate.H c)))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (Gate.H c)))) :
    sf_m16_h_Agree (qs := qs) P S (MGate.unitary (Gate.H c)) hws hws' :=
  sf_m16_h_agree_of_MPres P hP S _ hws hws' (AFP12.sf_MPres_unitary (sf_m16_h_pres_H S c hc))
    (fun _ψ _ => rfl)

theorem sf_m16_h_agree_ff (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (q j : ℕ)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.ffPhase q j))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j))) :
    sf_m16_h_Agree (qs := qs) P S (MGate.ffPhase q j) hws hws' :=
  sf_m16_h_agree_of_MPres P hP S _ hws hws' AFP12.sf_MPres_ffPhase (fun _ψ _ => rfl)

theorem sf_m16_h_agree_meas (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (q : ℕ) (hq : q ∉ S)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.measureReset q))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q))) :
    sf_m16_h_Agree (qs := qs) P S (MGate.measureReset q) hws hws' :=
  sf_m16_h_agree_of_MPres P hP S _ hws hws' (AFP12.sf_MPres_measureReset hq) (fun _ψ _ => rfl)

theorem sf_m16_h_agree_U (P : ShorLoweringPolicy) (_hP : P.Admissible) (S : Set ℕ) (G : Gate)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.unitary G))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary G)))
    (hUb : ∀ (w : qs.State), AFP12.sf_Cl qs S w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs G hws w →
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P G hws) w ∧
      AFP12.sf_Cl qs S (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate G hws) w)) :
    sf_m16_h_Agree (qs := qs) P S (MGate.unitary G) hws hws' := by
  intro ψ hψ hc
  refine ⟨?_, fun r => (hUb (ψ r) (hψ r) (hc r)).2⟩
  funext r
  exact ((hUb (ψ r) (hψ r) (hc r)).1).symm

theorem sf_m16_h_support_rounds (c Λ : ℕ) (U : ℕ → Gate) (hcΛ : c < Λ)
    (hUΛ : ∀ j, ∀ q ∈ (U j).qubitSupport, q < Λ) (n : ℕ) :
    ∀ q ∈ (readoutRounds U c n).qubitSupport, q < Λ := by
  induction n with
  | zero => intro q hq; simp [readoutRounds, MGate.qubitSupport, Gate.qubitSupport] at hq
  | succ n ih =>
    intro q hq
    simp only [readoutRounds, MGate.qubitSupport, Gate.qubitSupport, Set.mem_union,
      Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact ih q hq
    · rw [hq]; exact hcΛ
    · exact hUΛ n q hq
    · rw [hq]; exact hcΛ
    · rw [hq]; exact hcΛ
    · rw [hq]; exact hcΛ

theorem sf_m16_h_agree_rounds (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (c : ℕ) (hc : c ∉ S)
    (U : ℕ → Gate)
    (hUb : ∀ j (hw : (ofPolicyShaved P).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs S w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P (U j) hw) w ∧
      AFP12.sf_Cl qs S
        (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofPolicyShaved P) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n))) :
    sf_m16_h_Agree (qs := qs) P S (readoutRounds U c n) hws hws' := by
  induction n with
  | zero =>
    exact sf_m16_h_agree_of_MPres P hP S _ hws hws'
      (AFP12.sf_MPres_unitary (AFP12.sf_pres_of_write (U := Gate.id) trivial
        (by simp [Gate.sf_writeSupport]))) (fun ψ _ => rfl)
  | succ n ih =>
    refine sf_m16_h_agree_seq P hP S _ _ hws hws' (ih hws.1 hws'.1) ?_
    refine sf_m16_h_agree_seq P hP S _ _ _ _ (sf_m16_h_agree_H P hP S c hc _ _) ?_
    refine sf_m16_h_agree_seq P hP S _ _ _ _ (sf_m16_h_agree_U P hP S _ _ _ (hUb n _)) ?_
    refine sf_m16_h_agree_seq P hP S _ _ _ _ (sf_m16_h_agree_ff P hP S _ _ _ _) ?_
    exact sf_m16_h_agree_seq P hP S _ _ _ _ (sf_m16_h_agree_H P hP S c hc _ _)
      (sf_m16_h_agree_meas P hP S c hc _ _)

/-- **N4(i) (rounds preserve cleanliness; generic in `U`).** For `H c` (N2) and every `U j` (N3b), the lowered
rounds and the printed rounds agree on `Cl (T ∪ Cat)` states with clean workspace, and keep `Cl (T ∪ Cat)`.
Use: induct on `n`; `sf_pres_of_write` + `lowerGate_correctness` for `H c`; `sf_MPres_*`, `lowerM_eval` for
`ffPhase`/`measureReset`; the hypothesis `hUb` for `U j`. -/
theorem sf_m16_rounds_cl (P : ShorLoweringPolicy) (hP : P.Admissible) (k : KRun) (T : Set ℕ)
    (c Λ : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay) (_hcΛ : c < Λ)
    (_hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (_hUΛ : ∀ j, ∀ q ∈ (U j).qubitSupport, q < Λ)
    (hUb : ∀ j (hw : (ofPolicyShaved P).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printed P (U j) hw) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofPolicyShaved P) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n)))
    (ψ : MState qs) (hψ : ∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r))
    (hcs : MWorkspaceCleanState qs (ofPolicyShaved P) (readoutRounds U c n) hws ψ) :
    ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n)) hws').eval ψ =
        ((ofPolicyShaved P).lowerM (readoutRounds U c n) hws).eval ψ ∧
      ∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (((ofPolicyShaved P).lowerM (readoutRounds U c n) hws).eval ψ r) := by
  have hS : c ∉ T ∪ sf16r2_catSet k.lay := fun h => h.elim hcT hcC
  exact sf_m16_h_agree_rounds (qs := qs) P hP (T ∪ sf16r2_catSet k.lay) c hS U hUb n hws hws' ψ hψ hcs


theorem sf_m16_h_seq_MKTrAs (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (Λ : ℕ) (hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (a b : MGate)
    (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ba bb : ℝ) (hsupp : ∀ q ∈ a.qubitSupport, q < Λ)
    (ha : sf_n3_MKTrAs qs P t k 1 cls T a hws.1 hwa' ba) (hb : sf_n3_MKTrAs qs P t k 1 cls T b hws.2 hwb' bb)
    (hag : sf_m16_h_Agree (qs := qs) P (T ∪ sf16r2_catSet k.lay) a hws.1 hwa') :
    sf_n3_MKTrAs qs P t k 1 cls T (MGate.seq a b) hws hws' (ba + bb) := by
  refine sf_n3_MKTrAs_seq P hP t k 1 cls T T a b hws hwa' hwb' ba bb ha hb ?_ ?_ hws'
  · intro q hq hq'
    have h1 := sf16r2_lowerM_support P _ hwa' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support a h1
    have := hsupp q h2
    have := hCat q hq
    omega
  · intro ψ hψ hc
    obtain ⟨e, c⟩ := hag ψ hψ hc.1
    rw [e]
    exact ⟨c, hc.2⟩

/-- **N4(ii) (rounds `MKTrAs`; generic in `U`).** Sum of the multiplier budgets (as `budgetM`, which N1 splits).
Use: induct on `n`, unfold `readoutRounds` to the `seq` chain; `sf_n3_MKTrAs_seq` with `T1 = T2 = T` (`_hT2` from
`sf_m16_rounds_cl` and `hwcs.2`; `_hfoot` from `sf16r2_lowerM_support`, `sf16r2_mapUnitary_support`,
`sf16r2_fba_support` and `hUΛ`, `hCat`); `sf_n3_MKTrAs_unitary` (N2, `hUa`); `sf_n3_MKTrAs_meas`. -/
theorem sf_m16_rounds_MKTrAs (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c Λ : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay) (hcΛ : c < Λ)
    (hCat : ∀ q ∈ k.lay.cat.qubits, Λ ≤ q) (hUΛ : ∀ j, ∀ q ∈ (U j).qubitSupport, q < Λ)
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
  have hsupp := sf_m16_h_support_rounds c Λ U hcΛ hUΛ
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
  have hsH : ∀ q ∈ (MGate.unitary (Gate.H c)).qubitSupport, q < Λ := by
    intro q hq
    simp only [MGate.qubitSupport, Gate.qubitSupport, Set.mem_singleton_iff] at hq
    rw [hq]; exact hcΛ
  induction n with
  | zero =>
    have e : sf_m16_budgetM P t k 1 cls (readoutRounds U c 0) hws = 0 :=
      (sf_m16_budgetM_unitary P t k 1 cls Gate.id hws).trans (hid hws).2
    rw [e]
    exact sf_n3_MKTrAs_unitary P t k 1 cls T Gate.id hws hws' 0 (hid hws).1
  | succ n ih =>
    have hsF : ∀ q ∈ (MGate.ffPhase c n).qubitSupport, q < Λ := by
      intro q hq
      simp only [MGate.qubitSupport, Set.mem_singleton_iff] at hq
      rw [hq]; exact hcΛ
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
    have m5 := sf_m16_h_seq_MKTrAs P hP t k cls T Λ hCat (MGate.unitary (Gate.H c)) (MGate.measureReset c)
      hws.2.2.2.2 hws'.2.2.2.2.1 hws'.2.2.2.2.2 hws'.2.2.2.2 0 0 hsH
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.2.2.2.1 hws'.2.2.2.2.1 0 (hH _).1)
      (sf_n3_MKTrAs_meas P t k 1 cls T c n hws.2.2.2.2.2 hws'.2.2.2.2.2 trivial trivial hcT hcC).1
      (sf_m16_h_agree_H P hP _ c hS _ _)
    have m4 := sf_m16_h_seq_MKTrAs P hP t k cls T Λ hCat (MGate.ffPhase c n)
      (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))
      hws.2.2.2 hws'.2.2.2.1 hws'.2.2.2.2 hws'.2.2.2 0 (0 + 0) hsF
      (sf_n3_MKTrAs_meas P t k 1 cls T c n trivial trivial hws.2.2.2.1 hws'.2.2.2.1 hcT hcC).2 m5
      (sf_m16_h_agree_ff P hP _ c n _ _)
    have m3 := sf_m16_h_seq_MKTrAs P hP t k cls T Λ hCat (MGate.unitary (U n))
      (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c)))
      hws.2.2 hws'.2.2.1 hws'.2.2.2 hws'.2.2 _ (0 + (0 + 0)) (hUΛ n)
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.2.1 hws'.2.2.1 _ (hUa n _)) m4
      (sf_m16_h_agree_U P hP _ _ _ _ (hUb n hws.2.2.1))
    have m2 := sf_m16_h_seq_MKTrAs P hP t k cls T Λ hCat (MGate.unitary (Gate.H c))
      (MGate.seq (MGate.unitary (U n))
        (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))))
      hws.2 hws'.2.1 hws'.2.2 hws'.2 0 _ hsH
      (sf_n3_MKTrAs_unitary P t k 1 cls T _ hws.2.1 hws'.2.1 0 (hH _).1) m3
      (sf_m16_h_agree_H P hP _ c hS _ _)
    exact sf_m16_h_seq_MKTrAs P hP t k cls T Λ hCat _ _ hws hws'.1 hws'.2 hws' _ _ (hsupp n)
      (ih hws.1 hws'.1) m2 (sf_m16_h_agree_rounds P hP _ c hS U hUb n _ _)

open AFP12 in
/-- Generic-layout form of N5 (helper). -/
theorem sf_m16_h_gate (hcore : sf_core_corrStmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N c m' : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (hW : sf_widthsOK RL)
    (hscr : 2 ≤ regSize RL.scratch.active) (hsent : layoutTop RL < sentinel)
    (hc : c ∈ RL.x.active.qubits)
    (hws : MWorkspaceOK (ofPolicyShaved P)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4))) :
    sf_n3_MKTrAs qs P .bands (j5Run σ p RL) 1 (j5Classifier RL)
      (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws hws'
      (sf_m16_budgetM P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws) := by
  have hP' : (ofPolicyShaved P).policy.Admissible := hP
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hcxo : c ∈ RL.x.ownedQubits := List.mem_append_left _ hc
  have hcΛ : c < layoutTop RL := sf_layoutTop_gt RL c (Or.inl hcxo)
  have hcT : c ∉ sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL := fun h => hdX c hc (Or.inl h)
  have hcC : c ∉ sf16r2_catSet (j5Run σ p RL).lay := fun h => hdX c hc (Or.inr h)
  have hCat : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q :=
    fun q hq => hcc q (List.mem_append_left _ hq)
  have hUΛ : ∀ j, ∀ q ∈ (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4 j).qubitSupport,
      q < layoutTop RL := fun j q hq => sf_core_supp_lt RL _ N c hw hs4 hcxo q hq
  have hH := fun hw' => sf_m16_H_atom (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) c (by omega) hw'
  have hUa := fun j hw' => (sf_m16_core_round (qs := qs) hcore P hP σ p hσ RL a N c m' hw hs4 hW hlay hscr hcxo hsent j hw').1
  have hUb := fun j hw' => (sf_m16_core_round (qs := qs) hcore P hP σ p hσ RL a N c m' hw hs4 hW hlay hscr hcxo hsent j hw').2
  have hR := sf_m16_rounds_MKTrAs (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) c (layoutTop RL)
    (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4)
    hcT hcC hcΛ hCat hUΛ hH hUa hUb m' hws.2 hws'.2
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hi := sf_initY1_zero (qs := qs) P hP .bands (j5Run σ p RL) (j5Classifier RL) (fun _ _ _ => rfl)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) RL.data.active hws.1 hn2
  have P2 : sf_Pres qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (initY1 RL.data.active) :=
    sf_pres_of_write (by simp only [initY1]; split <;> trivial)
      (sf_disjA RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI _
        (fun q hq => Or.inl (List.mem_append_left _ (sf_initY1_writeSupport _ hq))))
  have T2 : sf_Tr qs (ofPolicyShaved P) ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active)) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1) :=
    sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hMT := sf_MTr_unitary (qs := qs) (L := ofPolicyShaved P) hws.1
    (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1) T2
  have ha := sf_n3_MKTrAs_unitary (qs := qs) P .bands (j5Run σ p RL) 1 (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (initY1 RL.data.active) hws.1
    (hws'.1) 0 hi.1
  have hfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ ((ofPolicyShaved P).lowerM
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))) hws'.1).lowSupport := by
    intro q hq h
    have h1 := sf16r2_lowerM_support P _ hws'.1 q h
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    have h3 := Readout.initY1_qubitSupport _ h2
    have h4 := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ h3)))
    have h5 := hCat q hq
    omega
  have hT2 : ∀ ψ : MState qs, (∀ r, sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪
        sf16r2_catSet (j5Run σ p RL).lay) (ψ r)) →
      MWorkspaceCleanState qs (ofPolicyShaved P)
        (MGate.seq (MGate.unitary (initY1 RL.data.active))
          (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m')) hws ψ →
        (∀ r, sf_Cl qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ r)) ∧
        MWorkspaceCleanState qs (ofPolicyShaved P)
          (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws.2
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ) := by
    intro ψ hψ hwcs
    obtain ⟨c1, e1⟩ := hMT ψ hψ hwcs.1
    have l1 : ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ c1
    have l2 : ((ofPolicyShaved P).lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ =
        (MGate.unitary (initY1 RL.data.active)).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ hwcs.1
    have l3 : ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        ((ofPolicyShaved P).lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ :=
      l1.trans (e1.trans l2.symm)
    refine ⟨?_, ?_⟩
    · intro r
      have l4 := l1.trans e1
      rw [l4]
      exact sf_pres_cl P2 (hψ r)
    · rw [l3]; exact hwcs.2
  have hseq := sf_n3_MKTrAs_seq (qs := qs) P hP .bands (j5Run σ p RL) 1 (j5Classifier RL)
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
    (MGate.unitary (initY1 RL.data.active))
    (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m')
    hws hws'.1 hws'.2 0 _ ha hR hfoot hT2 hws'
  have hb : sf_m16_budgetM P .bands (j5Run σ p RL) 1 (j5Classifier RL)
      (orderFindingSemiclassical a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      0 + sf_m16_budgetM P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws.2 := by
    have h := sf_m16_budgetM_seq P .bands (j5Run σ p RL) 1 (j5Classifier RL)
      (MGate.unitary (initY1 RL.data.active))
      (readoutRounds (semiclassicalMultipliers a N c m' RL.data RL.work RL.scratch RL.flag hw hs4) c m') hws
    have hu := sf_m16_budgetM_unitary P .bands (j5Run σ p RL) 1 (j5Classifier RL) (initY1 RL.data.active) hws.1
    rw [hu, hi.2] at h
    exact h
  rw [hb]
  exact hseq

/-- **N5 (whole semiclassical gate).** `initY1 ;; rounds`: `MKTrAs` on the invariant `T_H` with the
`budgetM` of the gate. Use: `sf_n3_MKTrAs_seq` with `sf_initY1_zero` (support below `layoutTop`, `Pres` of
`initY1`, as `P2` in `sf_gate_gen`) and `sf_m16_rounds_MKTrAs` with `U := semiclassicalMultipliers ..` fed by
`sf_m16_core_round`; layout facts from `sf_N8_widths`, `sf16r2_layoutTop_lt_sentinel`, `referenceSemiclassicalWorkspaceOK`. -/
theorem sf_m16_gate_MKTrAs (hcore : sf_core_corrStmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m)
    (hws : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.j5SemiclassicalGate P inst m))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m))) :
    sf_n3_MKTrAs qs P .bands (j5SemiclassicalRun P σ p inst m) 1
      (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
      (sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)
          (j5SemiclassicalRun P σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
      (ReferenceAF.j5SemiclassicalGate P inst m) hws hws'
      (sf_m16_budgetM P .bands (j5SemiclassicalRun P σ p inst m) 1
        (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
        (ReferenceAF.j5SemiclassicalGate P inst m) hws) := by
  have hsent := (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1
  have hW := (sf_N8_widths P inst m hK).1
  have hscr : 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]
    unfold Reference.referenceScratchWidth; omega
  have hc : PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m ∈
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits := by
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m]
    exact List.mem_cons_self ..
  have key := sf_m16_h_gate (qs := qs) hcore P hP σ p hσ
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofPolicyShaved P) inst m)
    hW hscr hsent
    hc hws hws'
  exact key

/-- **N6 (assembly).** From N5 at the start state `ψ0 = MState.init (ket 0)`: `init(runState) = AttK ∘ ψ0`
(cf. `sf_n3_semi_printed_success`), `Cl (T_H ∪ Cat) ψ0` (`CleanClosure.ket`), `MWCS G ψ0` from
`PhaseProductLowerer.semiclassical_clean` (copy `AFP12.sf_semiclassical_transport`), `l2 0 ψ0 = 1`
(`Readout.l2_init`, `ket_norm_one`), `numMeas G = regSize x` (`sf_n3_j5SemiclassicalGate_numMeas`), and
`budgetM G = epsOf p (ledgerUnitsM (j5SemiclassicalK .. .ledger))` (defeq: `withMode .ledger` vs `mode := .ledger`). -/
theorem sf_m16_assembly (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (hws : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.j5SemiclassicalGate P inst m))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)))
    (hN5 : sf_n3_MKTrAs qs P .bands (j5SemiclassicalRun P σ p inst m) 1
      (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
      (sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)
          (j5SemiclassicalRun P σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
      (ReferenceAF.j5SemiclassicalGate P inst m) hws hws'
      (sf_m16_budgetM P .bands (j5SemiclassicalRun P σ p inst m) 1
        (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
        (ReferenceAF.j5SemiclassicalGate P inst m) hws)) :
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      ((j5SemiclassicalK P σ p inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) -
        (ReferenceAF.j5Semiclassical P inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (j5SemiclassicalK P σ p inst m .ledger)) := by
  have hfit : LayoutFits (sf_catForm σ) p (j5SemiclassicalRun P σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5SemiclassicalRun P σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_AttK qs (j5SemiclassicalRun P σ p inst m)
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hcl : ∀ r, AFP12.sf_Cl qs
      ((sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)
          (j5SemiclassicalRun P σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)) ∪
        sf16r2_catSet (j5SemiclassicalRun P σ p inst m).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hsetup := (PhaseProductLowerer.Reference.referenceApproxSetup (qs := qs) (ofPolicyShaved P) inst m).toSemiclassicalShorSetup
    (PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst m)
  have hwcs : MWorkspaceCleanState qs (ofPolicyShaved P) (ReferenceAF.j5SemiclassicalGate P inst m) hws
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :=
    PhaseProductLowerer.semiclassical_clean (qs := qs) (L := ofPolicyShaved P) hP inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
      (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m)
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _)
      (PhaseProductLowerer.Reference.referenceSemiclassicalLayout (ofPolicyShaved P) inst m) _
      (Readout.SemiclassicalWorkspaceCleanInput.of_shor
        (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) (ofPolicyShaved P) inst m))
      hsetup.clean_input.2.2.2.2.2.1
  have h := hN5 _ hcl hwcs 0
  rw [zero_add, sf_n3_j5SemiclassicalGate_numMeas, Readout.l2_init, ket_norm_one, mul_one] at h
  rw [hinit]
  exact h

end m16

/-- The claim from the core multiplier statement: N5 then N6 for every instance. -/
theorem sf_m16_MKTrA_j5_of_core (hcore : sf_core_corrStmt) : sf16r2_MKTrA_j5_Stmt := by
  intro qs _ _ _ _ P hP σ p hσ inst m hK
  have hws : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.j5SemiclassicalGate P inst m) :=
    PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _
  have hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)) :=
    ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _
      (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _ hws
  exact sf_m16_assembly P hP σ p hσ inst m hK hws hws'
    (sf_m16_gate_MKTrAs hcore P hP σ p hσ inst m hK hws hws')

/-- The claim from the open kicked-QFT node (`hcore` from `sf_core (sf_step15 ..) (sf_step234 ..)`). -/
theorem sf_m16_MKTrA_j5_of_qft (hqft : sf16r2_KTrA_qft_Stmt) : sf16r2_MKTrA_j5_Stmt := by
  have hM : sf16r2_KTrA_macro_Stmt := sf16r2_KTrA_macro_of_leaf @sf_leaf_site_error
  intro qs _ _ _ _
  exact sf_m16_MKTrA_j5_of_core (sf_core (sf_step15 hM hqft) (sf_step234 hM hqft))

end Shor.AF.SF16
