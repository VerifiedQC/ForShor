import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Skel

/-!
# The J5 kick certificate's open nodes, as statements, and both claims proved from them (lane K)

Each open node of P-AF16r2 run 1 (`theorem X … := sorry`) is the `Prop` `X_Stmt` (its binders, plus the section's `qs`
and instances, `QSemantics` at universe 0), bundled in `SF16.J5Nodes`. The claims:
* `sf16r2_j5sc_of_nodes (H : SF16.J5Nodes) P : KickCert.J5SemiclassicalKickCorrectStmt P`;
* `sf16r2_j5co_of_nodes (H : SF16.J5Nodes) P : KickCert.J5CoherentKickCorrectStmt P`;
the run's assembly verbatim, each node `X` read as `H.X`. Discharging a field closes it; the packages P-AF16n1…n4 and
lane K's hand proofs (`KickJ5NodesHand.lean`) do.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **N2b.** The same branchwise for measured low gates. -/
abbrev sf16r2_Att_comm_M_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (f : Form) (p : KParams) (lay : KLayout) (g : MLowGate)
    (_hg : ∀ q ∈ lay.cat.qubits, q ∉ g.lowSupport) (ψ : MState qs),
    g.eval (fun r => sf16r2_Att qs f p lay (ψ r)) = fun r => sf16r2_Att qs f p lay (g.eval ψ r)

/-- **N5.** A kicked macro site on `Att w` is within `pi * allowance * ‖w‖` of the printed site (any form `f`
of the site; for a b3 site in a b2r run the diagonal argument is on every ket). -/
abbrev sf16r2_leaf_site_error_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (_hmode : k.mode = .gadget) (_htF : k.lay.tFresh = false) (s : KScope) (f : Form) (_hf : k.σ s = some f)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (_hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (_htc : tc = sf16r2_tc k ctrl)
    (_hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (S : Set ℕ)
    (_hS : tc ∈ S ∧ ∀ q ∈ k.lay.car.qubits, q ∈ S) (w : qs.State)
    (_hw' : AFP12.sf_Cl qs (S ∪ sf16r2_catSet k.lay) w),
    ‖LowerGateClass.evalL (qs := qs) (siteS P t (ofPolicyShaved P) k 1 s ctrl phi x z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false))
          (sf16r2_AttK qs k w)‖ ≤
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) * ‖w‖

/-- **N12d.** J5 site facts: `ProdHyps`, `ApartT`, widths, layout fit, host membership, for the four macro
sites (steps 1, 2, 4, 5: `ctrl` an exponent bit or none) of the J5 run on a layout, with `T` containing the
step invariant (`sf_S0 ∪ sf_Shost`, or `sf_S0` strictly inside step 4). -/
abbrev sf16r2_site_facts_Stmt : Prop :=
  ∀ (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (_hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (_hw : sf_widthsOK RL)
    (_hscr : 2 ≤ regSize RL.scratch.active) (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ⊆ T) (_hH : {q | q ∈ RL.scratch.active.qubits} ⊆ T)
    (ctrl : Option ℕ) (_hc : ∀ c, ctrl = some c → c ∈ RL.x.ownedQubits) (x z : Reg),
    sf16r2_SiteFacts RL (j5Run σ p RL) T ctrl x z

/-- **N8a.** A macro site (kicked scope, any form): error `<= budget`, from N5 and `sf_N15_ledger_site`. -/
abbrev sf16r2_KTrA_macro_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (_hmode : k.mode = .gadget) (T : Set ℕ) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (_hG : macroArgs? G = some (ctrl, phi, x, z)) (s : KScope) (_hs : cls.site ctrl x z = some s) (f : Form)
    (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hw : B2uWidthsOK f x.width z.width)
    (_hph : ProdHyps (f.config k.p (sf16r2_tc k ctrl)) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay (sf16r2_tc k ctrl) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hS : sf16r2_tc k ctrl ∈ T ∧ ∀ q ∈ k.lay.car.qubits, q ∈ T) (_htF : k.lay.tFresh = false),
    sf16r2_KTrA qs P t k 1 cls T G hws (sf_budget P t k 1 cls G hws)

/-- **N8b.** A macro site whose scope is not kicked (`cls.site = none` or `σ s = none`): error `0`, budget `0`
given that the printed site has no sentinel qubit. -/
abbrev sf16r2_KTrA_macro_unkicked_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (cls : Classifier) (T : Set ℕ) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hG : macroArgs? G = some (ctrl, phi, x, z))
    (_hs : ∀ s, cls.site ctrl x z = some s → k.σ s = none)
    (_hsent : sentinel ∉ (sf_printed P G hws).lowFootprint),
    sf16r2_KTrA qs P t k 1 cls T G hws 0 ∧ sf_budget P t k 1 cls G hws = 0

/-- **N8c.** An atom (not seq, adj, QFT; no product scope): `lowerGateK = lowerGate`, `fullBoardAF 1 G = G`,
error and budget `0`. -/
abbrev sf16r2_KTrA_atom_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (_hseq : ∀ U V, G ≠ Gate.seq U V) (_hadj : ∀ U, G ≠ Gate.adj U) (_hqft : ∀ r, G ≠ Gate.QFT r)
    (_hprod : ∀ ctrl x z, cls.prod ctrl x z = none) (_hsent : sentinel ∉ (sf_printed P G hws).lowFootprint),
    sf16r2_KTrA qs P t k 1 cls T G hws 0 ∧ sf_budget P t k 1 cls G hws = 0

/-- **N9.** A kicked twiddle product `prodS` on `Att w` is within `pi * allowance * ‖w‖` of the printed
`lowerSignedPhaseProd` (`AF.prod_diag`; every form, b3 included). -/
abbrev sf16r2_twiddle_leaf_error_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (_hmode : k.mode = .gadget) (s : KScope) (f : Form) (_hf : k.σ s = some f) (phi : Angle)
    (X Z : ExtReg) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hw : B2uWidthsOK f X.width Z.width)
    (_hph : ProdHyps (f.config k.p k.lay.tIdle) none X Z) (_hap : ApartT k.lay k.lay.tIdle none X Z)
    (S : Set ℕ) (_hS : k.lay.tIdle ∈ S ∧ (∀ q ∈ k.lay.car.qubits, q ∈ S) ∧ ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ S)
    (w : qs.State) (_hw' : AFP12.sf_Cl qs (S ∪ sf16r2_catSet k.lay) w),
    ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofPolicyShaved P) k s phi X Z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
      Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ) * ‖w‖

/-- **N10a.** Kicked QFT (plan induction `split = R ;; Ph ;; L ;; RadixReverse` with three hybrid steps and
leaves N9): error `<= budget`. -/
abbrev sf16r2_KTrA_qft_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (_hmode : k.mode = .gadget) (T : Set ℕ) (r : ExtReg)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r)) (s : KScope) (_hs : cls.qft r = some s) (f : Form)
    (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hSize : regSize r.active < bigMstar)
    (_hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (_hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (_hr : ∀ q ∈ r.active.qubits, q ∉ T),
    sf16r2_KTrA qs P t k 1 cls T (Gate.QFT r) hws (sf_budget P t k 1 cls (Gate.QFT r) hws)

/-- **N10b.** Unkicked QFT scope (`cls.qft r` is `none` or its scope has no form): error and budget `0`. -/
abbrev sf16r2_KTrA_qft_unkicked_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (T : Set ℕ) (r : ExtReg) (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (_hs : ∀ s, cls.qft r = some s → k.σ s = none)
    (_hsent : sentinel ∉ (sf_printed P (Gate.QFT r) hws).lowFootprint),
    sf16r2_KTrA qs P t k 1 cls T (Gate.QFT r) hws 0 ∧ sf_budget P t k 1 cls (Gate.QFT r) hws = 0

/-- **N13a (steps 1 and 5; `hcq`).** `step1 = H_reg ;; CPPU ;; IQFT` and `step5 = adj (H_reg ;; CPPU ;; IQFT)`,
at the invariant `T ⊇ sf_S ∪ scratch.active ∪ E`. -/
abbrev sf16r2_KTrA_step15_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl k5 : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work) (_hcy : ctrl ∉ RL.data.active.qubits)
    (_hcw : ctrl ∉ RL.work.active.qubits) (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T)
    (_hF1 : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) RL.data.active RL.work.active)
    (_hF5 : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) (RL.data.grow 1).active RL.work.active)
    (hws1 : (ofPolicyShaved P).GateWorkspaceOK (step1 c N ctrl RL.data RL.work hw))
    (hws5 : (ofPolicyShaved P).GateWorkspaceOK (step5 k5 N ctrl RL.data RL.work hw)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step1 c N ctrl RL.data RL.work hw) hws1
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) hws1) ∧
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (step5 k5 N ctrl RL.data RL.work hw) hws5
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step5 k5 N ctrl RL.data RL.work hw) hws5)

/-- **N13b (steps 2, 3, 4).** Step 2 and step 3 at `T ⊇ sf_S ∪ E` (step 3 has no site: error `0`); step 4 at the
host-dirty invariant `T0 = sf_S ∪ E` (no scratch). -/
abbrev sf16r2_KTrA_step234_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (T T0 : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T) (_hT0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T0)
    (_hF2 : sf16r2_SiteFacts RL (j5Run σ p RL) T none RL.work.active (RL.data.grow 1).active)
    (_hF4 : sf16r2_SiteFacts RL (j5Run σ p RL) T0 none RL.work.active RL.scratch.active)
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

/-- **N13c-i (core).** `U1 ;; (U2 ;; (U3 ;; (U4 ;; U5)))` by `seq`, `seq`, `seq3` with `T_H, T_H, T_H, T_0, T_H`
(N14 transports the invariant across `U3 ;; U4`). -/
abbrev sf16r2_KTrA_core_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (_hc : ctrl ∉ RL.scratch.ownedQubits)
    (_hcy : ctrl ∉ RL.data.active.qubits) (_hcw : ctrl ∉ RL.work.active.qubits)
    (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (_hscr : 2 ≤ regSize RL.scratch.active)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hctrl : ctrl ∈ RL.x.ownedQubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws)

/-- **N13c-ii (modExp).** List induction over the exponent bits (copy of `sf_Tr_modExp.key`): `T_H` is preserved
by each core (N14 and `sf_pres_of_write`). -/
abbrev sf16r2_KTrA_modExp_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (a N : ℕ) (x : Reg)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hscr : 2 ≤ regSize RL.scratch.active) (_hx : ∀ q ∈ x.qubits, q ∈ RL.x.ownedQubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrA qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
          (modExpApproxValid a N x RL.data RL.work RL.scratch RL.flag hw hs4) hws)

/-- **N13c-iii (whole gate).** `H_reg x ;; initY1 ;; modExp ;; IQFT x` on the AF layout, from the all-zero start
invariant.  The exponent QFT uses `T ⊇ x.reserve` (`sf_S0`). -/
abbrev sf16r2_KTrA_gate_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
    sf16r2_KTrA qs P .bands (j5CoherentRun P σ p inst m) 1
      (j5Classifier (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m))
      (sf_S0 (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) (j5CoherentRun P σ p inst m).lay ∪
        sf_Shost (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m))
      h.gate hws
      (sf_budget P .bands (j5CoherentRun P σ p inst m) 1
        (j5Classifier (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m)) h.gate hws)

/-- **N15a.** The all-zero ket has clean lowering workspace for the upstream gate (`LoweredShorReady.workspace_clean`). -/
abbrev sf16r2_coh_start_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
    (ofPolicyShaved P).GateWorkspaceCleanState qs h.gate hws (qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **N15b.** The printed circuit's success probability is the same from the catalyst start state as from the
bare ket (`Att` commutes with the printed circuit and with `measProj`; isometric on `Cl(cat)`). -/
abbrev sf16r2_coh_cat_inv_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes)
    (p : KParams) (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (T : ℕ → ℕ)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
    probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active) (C := sf_printed P h.gate hws)
        (ψ := runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active) (C := sf_printed P h.gate hws)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **N15c.** The printed circuit from the bare zero ket meets the reference bound (P-AF12's `sf_thm_coherent`
with the printed circuit as `C`). -/
abbrev sf16r2_coh_printed_success_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (qs : QSemantics.{0})
    [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ)
    (_hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
    Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active) (C := sf_printed P h.gate hws)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **N16a-unitary.** A unitary piece: branchwise from `KTrA`. -/
abbrev sf16r2_MKTrA_unitary_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (g : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK g)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary g))) (b : ℝ)
    (_h : sf16r2_KTrA qs P t k rho cls T g hws b),
    sf16r2_MKTrA qs P t k rho cls T (MGate.unitary g) hws hws' b

/-- **N16a-seq.** Measured seq with per-side invariants. -/
abbrev sf16r2_MKTrA_seq_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (_ha : sf16r2_MKTrA qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf16r2_MKTrA qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofPolicyShaved P) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofPolicyShaved P) b hws.2
          (((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))),
    sf16r2_MKTrA qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb)

/-- **N16a-meas.** `measureReset` and `ffPhase` are identical in the kicked and the printed circuit. -/
abbrev sf16r2_MKTrA_meas_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (q j : ℕ)
    (hw1 : MWorkspaceOK (ofPolicyShaved P) (MGate.measureReset q))
    (hw1' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q)))
    (hw2 : MWorkspaceOK (ofPolicyShaved P) (MGate.ffPhase q j))
    (hw2' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j)))
    (_hq : q ∉ T) (_hqc : q ∉ sf16r2_catSet k.lay),
    sf16r2_MKTrA qs P t k rho cls T (MGate.measureReset q) hw1 hw1' 0 ∧
    sf16r2_MKTrA qs P t k rho cls T (MGate.ffPhase q j) hw2 hw2' 0

/-- **N16b.** The kicked and printed semiclassical circuits, from the catalyst start state, are within the
ledger `epsilon` in branchwise `l2` (rounds `H c ;; core_j ;; ffPhase ;; H c ;; measureReset c`, N13c with
`ctrl = c`, N14 and the invariant `T_H` branchwise). -/
abbrev sf16r2_MKTrA_j5_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m),
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      ((j5SemiclassicalK P σ p inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) -
        (ReferenceAF.j5Semiclassical P inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (j5SemiclassicalK P σ p inst m .ledger))

/-- **N17a.** Both measured circuits preserve the total norm: `l2 = 1` from the catalyst start state. -/
abbrev sf16r2_semi_l2_one_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m),
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      ((j5SemiclassicalK P σ p inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) = 1 ∧
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      ((ReferenceAF.j5Semiclassical P inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) = 1

/-- **N17b.** The printed measured circuit from the catalyst start meets the reference bound (branchwise `Att`
and `recordProb`, `sf_semiclassical_transport`, `referenceSemiclassical_raw_success`, clamp). -/
abbrev sf16r2_semi_printed_success_Stmt : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (m : ℕ) (T : ℕ → ℕ) (_hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (_hK : KickSizeOK inst m),
    Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
        (ord inst.a inst.N inst.coprime)
        (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
        ((ReferenceAF.j5Semiclassical P inst m).eval
          (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))

/-- The open nodes of the J5 kick certificate, one field per node `X : X_Stmt`. -/
structure J5Nodes : Prop where
  sf16r2_Att_comm_M : sf16r2_Att_comm_M_Stmt
  sf16r2_leaf_site_error : sf16r2_leaf_site_error_Stmt
  sf16r2_site_facts : sf16r2_site_facts_Stmt
  sf16r2_KTrA_macro : sf16r2_KTrA_macro_Stmt
  sf16r2_KTrA_macro_unkicked : sf16r2_KTrA_macro_unkicked_Stmt
  sf16r2_KTrA_atom : sf16r2_KTrA_atom_Stmt
  sf16r2_twiddle_leaf_error : sf16r2_twiddle_leaf_error_Stmt
  sf16r2_KTrA_qft : sf16r2_KTrA_qft_Stmt
  sf16r2_KTrA_qft_unkicked : sf16r2_KTrA_qft_unkicked_Stmt
  sf16r2_KTrA_step15 : sf16r2_KTrA_step15_Stmt
  sf16r2_KTrA_step234 : sf16r2_KTrA_step234_Stmt
  sf16r2_KTrA_core : sf16r2_KTrA_core_Stmt
  sf16r2_KTrA_modExp : sf16r2_KTrA_modExp_Stmt
  sf16r2_KTrA_gate : sf16r2_KTrA_gate_Stmt
  sf16r2_coh_start : sf16r2_coh_start_Stmt
  sf16r2_coh_cat_inv : sf16r2_coh_cat_inv_Stmt
  sf16r2_coh_printed_success : sf16r2_coh_printed_success_Stmt
  sf16r2_MKTrA_unitary : sf16r2_MKTrA_unitary_Stmt
  sf16r2_MKTrA_seq : sf16r2_MKTrA_seq_Stmt
  sf16r2_MKTrA_meas : sf16r2_MKTrA_meas_Stmt
  sf16r2_MKTrA_j5 : sf16r2_MKTrA_j5_Stmt
  sf16r2_semi_l2_one : sf16r2_semi_l2_one_Stmt
  sf16r2_semi_printed_success : sf16r2_semi_printed_success_Stmt

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **N18 (semiclassical).** From N16b (hybrid), N17a (norms), N17b (printed success) and `sf_N3_measured_prob`. -/
theorem sf16r2_j5sc_of_nodes (H : SF16.J5Nodes) (P : ShorLoweringPolicy) : KickCert.J5SemiclassicalKickCorrectStmt P := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK RL
  have h16 := H.sf16r2_MKTrA_j5 (qs := qs) P hP σ p hσ inst m hK
  have h17 := H.sf16r2_semi_l2_one (qs := qs) P hP σ p hσ inst m hK
  have h17b := H.sf16r2_semi_printed_success (qs := qs) P hP σ p hσ m T hT inst hK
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

/-- **N18 (coherent).** From N13c-iii (hybrid), N3 (`runState = Att (ket 0)`), N15 (start, invariance, printed
success) and `sf_N2_coherent_prob`. -/
theorem sf16r2_j5co_of_nodes (H : SF16.J5Nodes) (P : ShorLoweringPolicy) : KickCert.J5CoherentKickCorrectStmt P := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst hK h hws
  have hKT := H.sf16r2_KTrA_gate (qs := qs) P hP σ p hσ inst m hK h hws
  have hcs := H.sf16r2_coh_start (qs := qs) P hP inst m h hws
  have hci := H.sf16r2_coh_cat_inv (qs := qs) P hP σ p hσ inst m T h hws
  have hps := H.sf16r2_coh_printed_success P hP qs m T hT inst h hws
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

end AF
end Shor
