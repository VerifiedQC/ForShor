import ForShor.ShorVerification.Submission.ShaveJ5AqftKickCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Final
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKick
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N2
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Q

/-!
# J5 + driver + kick forms: node D1, the kicked pieces (package P-AF22d1, promoted; `sf_runs/P-AF22d1/run1`)

P-AF22d1 run 1: CHECK 1/1, no banned declarations, every judge faithful, the transcript within its own scratch. The
run's declarations are kept as they are (`Hybrid.J5Aqft.KickCert.sf_*`; lint only: unused binders renamed `_…`, two
`done`s and two simp arguments the linter reported dropped). The run's claim is
`sf_j5AqftK_pieces : J5AqftKickPiecesStmt`, the frozen Prop of `Submission/ShaveJ5AqftKickCert.lean` verbatim;
`j5AqftKickPieces` is its reference name. Axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Hybrid
namespace J5Aqft
namespace KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- `q` is a sub-plan of `p` (helper; only structural recursion on the existing `ArithmeticPlan`). -/
def sf_Piece (p : ArithmeticPlan) (q : ArithmeticPlan) : Prop :=
  match p with
  | .atom .. => q = p
  | .qft _ => q = p
  | .seq a b => sf_Piece a q ∨ sf_Piece b q
  | .adj a => sf_Piece a q

/-- Leaf obligations: every kicked piece `q` of `p` satisfying `F`, from any `T`-clean state with clean workspace. -/
def sf_LeafOK (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (T : Set ℕ) (p : ArithmeticPlan) (F : ArithmeticPlan → Prop) : Prop :=
  ∀ (q : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (q.erase ctx)) (φ : Model.State),
    sf_Piece p q → F q → Kicked A q → AFP12.sf_Cl Model.qs T φ →
    A.compiler.GateWorkspaceCleanState Model.qs (q.erase ctx) h φ → AttPiece P k cls A ctx q h φ

def sf_isAtom : ArithmeticPlan → Prop
  | .atom .. => True
  | _ => False

def sf_isQft : ArithmeticPlan → Prop
  | .qft _ => True
  | _ => False

/-- **N1.** -/
theorem sf_N1_attBound (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (T : Set ℕ) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (b : ℝ)
    (hK : sf16r2_KTrA Model.qs P .bands k 1 cls T G hws b)
    (w : Model.State) (hw : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet k.lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs G hws w)
    (hTr : LowerGateClass.evalL (qs := Model.qs) (sf_printed P G hws) w = Model.evalG G w)
    (hcat : ∀ q ∈ k.lay.cat.qubits, q ∉ (sf_printed P G hws).lowFootprint) :
    AttBound k (lowerGateK P .bands (ofPolicyShaved P) k 1 cls G hws) G b w := by
  have h1 := hK w hw hcl
  have h2 : LowerGateClass.evalL (qs := Model.qs) (sf_printed P G hws) (att k w) =
      att k (Model.evalG G w) := by
    rw [← hTr]
    exact sf16r2_Att_comm (qs := Model.qs) _ _ _ _ hcat w
  unfold AttBound
  rw [← h2]
  exact h1

/-- **N2a.** -/
theorem sf_N2_atom (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (g : Gate) (hg) (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.atom g hg).erase ctx))
    (hA : A.compiler = ofPolicyShaved P) :
    pieceBound P k cls A ctx (.atom g hg) h =
      sf_budget P .bands k 1 cls g (hA ▸ h) := by
  obtain ⟨c, hc⟩ := A
  simp only at hA
  subst hA
  unfold pieceBound sf_budget
  simp [ArithmeticPlan.budget, j5LowerRK]

/-- **N2b.** -/
theorem sf_N2_qft (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (s : Site) (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx))
    (hA : A.compiler = ofPolicyShaved P) (hex : A.choice (siteRole s) = .exact) :
    pieceBound P k cls A ctx (.qft s) h =
      sf_budget P .bands k 1 cls (.QFT (siteRegister ctx s)) (hA ▸ h) := by
  obtain ⟨c, hc⟩ := A
  simp only at hA hex
  subst hA
  unfold pieceBound sf_budget
  simp [ArithmeticPlan.budget, j5LowerRK, hex]
  have e : ∀ g : LowGate, scratchRelease ctx FourierChoice.exact s g = g := by
    intro g; cases s <;> rfl
  have e2 : ({ compiler := ofPolicyShaved P, choice := hc } : ArithmeticPolicy).roleBound ctx (siteRole s) = 0 := by
    unfold ArithmeticPolicy.roleBound
    simp only [hex]
    rfl
  rw [e, e2]
  simp

/-- **N3.** -/
theorem sf_N3_planAll_kick_gen (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (hP : A.compiler.policy.Admissible)
    (ctx : ArithmeticContext) (T : Set ℕ) (p : ArithmeticPlan) (hn : (p.erase ctx).NoIdeal)
    (hd : _root_.Disjoint T (p.erase ctx).sf_writeSupport)
    (leaf : sf_LeafOK P k cls A ctx T p fun _ => True)
    (hw : A.compiler.GateWorkspaceOK (p.erase ctx)) (ψ : Model.State)
    (hcl : AFP12.sf_Cl Model.qs T ψ)
    (cr : A.compiler.GateWorkspaceCleanState Model.qs (p.erase ctx) hw ψ) :
    PlanAll ctx A.compiler (fun q h φ => Kicked A q → AttPiece P k cls A ctx q h φ) p hw ψ := by
  induction p generalizing ψ with
  | atom g h0 =>
    intro hk
    exact leaf _ hw ψ rfl trivial hk hcl cr
  | qft s =>
    intro hk
    exact leaf _ hw ψ rfl trivial hk hcl cr
  | seq a b ia ib =>
    have hd' : _root_.Disjoint T ((a.erase ctx).sf_writeSupport ∪ (b.erase ctx).sf_writeSupport) := hd
    have hd_a := (Set.disjoint_union_right.mp hd').1
    have hd_b := (Set.disjoint_union_right.mp hd').2
    have hn_a : (a.erase ctx).NoIdeal := hn.1
    have hn_b : (b.erase ctx).NoIdeal := hn.2
    have he := PhaseProductLowerer.lowerGate_correct Model.qs A.compiler hP
      (a.erase ctx) hw.1 ψ cr.1
    have hclx : AFP12.sf_Cl Model.qs T (Model.evalG (a.erase ctx) ψ) :=
      AFP12.sf_pres_cl (AFP12.sf_pres_of_write hn_a hd_a) hcl
    have hc : A.compiler.GateWorkspaceCleanState Model.qs (b.erase ctx) hw.2 (Model.evalG (a.erase ctx) ψ) := by
      change A.compiler.GateWorkspaceCleanState Model.qs (b.erase ctx) hw.2
        (Model.qs.eval (a.erase ctx) ψ)
      rw [← he]
      exact cr.2
    refine ⟨ia hn_a hd_a ?_ hw.1 ψ hcl cr.1, ib hn_b hd_b ?_ hw.2 _ hclx hc⟩
    · intro q h φ hp; exact leaf q h φ (Or.inl hp)
    · intro q h φ hp; exact leaf q h φ (Or.inr hp)
  | adj a ia =>
    have hn_a : (a.erase ctx).NoIdeal := hn
    have hd_a : _root_.Disjoint T (a.erase ctx).sf_writeSupport := hd
    have hcl' : AFP12.sf_Cl Model.qs T ((Model.evalG (a.erase ctx)).symm ψ) := by
      have : (Model.evalG (a.erase ctx)).symm ψ = Model.qs.eval (Gate.adj (a.erase ctx)) ψ := rfl
      rw [this]
      exact AFP12.sf_pres_cl (AFP12.sf_pres_adj (AFP12.sf_pres_of_write hn_a hd_a)) hcl
    exact ia hn_a hd_a leaf hw _ hcl' cr


open Shor.AF.SF16 in
theorem sf_atom_att (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (g : Gate)
    (hg : (ofPolicyShaved P).GateWorkspaceOK g)
    (hK : sf16r2_KTrA Model.qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T g hg
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) g hg))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T g (AF.fullBoardAF 1 g) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (hsup : ∀ q ∈ g.qubitSupport, q < layoutTop RL)
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs g hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) g hg) g
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) g hg) φ := by
  have hge := (sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))).1
  have hclT : AFP12.sf_Cl Model.qs T φ := sf_Cl_mono Set.subset_union_left hcl
  refine sf_N1_attBound P (j5Run σ p RL) (j5Classifier RL) T g hg _ hK φ hcl hc
    (sf_printed_eval P hP hg hTr φ hclT hc).2 ?_
  intro q hq hq'
  have h1 := hsup q (sf_printed_foot_sub P g hg q hq')
  have h2 := hge q (List.mem_append_left _ hq)
  omega

theorem sf_Tr_mono {P : ShorLoweringPolicy} {S T : Set ℕ} (h : S ⊆ T) {g g' : Gate} {hg hg'}
    (H : AFP12.sf_Tr Model.qs (ofPolicyShaved P) S g g' hg hg') :
    AFP12.sf_Tr Model.qs (ofPolicyShaved P) T g g' hg hg' :=
  fun ψ hψ hc => H ψ (sf_Cl_mono h hψ) hc

open Shor.AF.SF16 in
theorem sf_ok_hreg (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (W : Reg)
    (hW : ∀ q ∈ W.qubits, q < layoutTop RL) (hsent : layoutTop RL < sentinel)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (H_reg W))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (H_reg W) (AF.fullBoardAF 1 (H_reg W)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (H_reg W) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (H_reg W) hg)
      (H_reg W) (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (H_reg W) hg) φ := by
  obtain ⟨h0, hb⟩ := sf_Hreg_zero (qs := Model.qs) P .bands (j5Run σ p RL) (j5Classifier RL) T W hg
    (fun q hq h => by have := hW q hq; omega)
  exact sf_atom_att P hP σ p RL T _ hg (by rw [hb]; exact h0) hTr (fun q hq => hW q (Readout.H_reg_qubitSupport W hq)) φ hcl hc

open Shor.AF.SF16 in
theorem sf_ok_macro (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (G : Gate) (hg : (ofPolicyShaved P).GateWorkspaceOK G)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (hG : macroArgs? G = some (ctrl, phi, x, z))
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T ctrl x z)
    (hsup : ∀ q ∈ G.qubitSupport, q < layoutTop RL) (hsent : layoutTop RL < sentinel)
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T G (AF.fullBoardAF 1 G) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs G hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) G hg)
      G (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) G hg) φ :=
  sf_atom_att P hP σ p RL T G hg
    (sf_leaf_macro (qs := Model.qs) (sf16r2_KTrA_macro_of_leaf @sf_leaf_site_error) P hP σ p RL T G hg ctrl phi x z hG F
      (sf_sentinel_not_foot P G hg (layoutTop RL) hsent hsup)) hTr hsup φ hcl hc

open Shor.AF.SF16 in
theorem sf_ok_step3 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (N : ℕ) (d s : ExtReg) (flag : ℕ)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (step3 N d s flag))
    (hsup : ∀ q ∈ (step3 N d s flag).qubitSupport, q < layoutTop RL) (hsent : layoutTop RL < sentinel)
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (step3 N d s flag) (AF.fullBoardAF 1 (step3 N d s flag)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (step3 N d s flag) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (step3 N d s flag) hg)
      (step3 N d s flag) (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step3 N d s flag) hg) φ := by
  have hb := sf_step3_budget (qs := Model.qs) P hP .bands (j5Run σ p RL) RL T N d s flag hg
    (fun q hq h => by have := hsup q hq; have := hsent; subst h; omega)
  exact sf_atom_att P hP σ p RL T _ hg (by rw [hb]; exact sf_step3_K P σ p RL T N d s flag hg) hTr hsup φ hcl hc

open Shor.AF.SF16 in
theorem sf_ok_diff (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (data work scratch : ExtReg) (hd : data.CanGrow 1)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (cmpLtNWDifference data work scratch hd))
    (hsup : ∀ q ∈ (cmpLtNWDifference data work scratch hd).qubitSupport, q < layoutTop RL)
    (hsent : layoutTop RL < sentinel)
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (cmpLtNWDifference data work scratch hd)
      (AF.fullBoardAF 1 (cmpLtNWDifference data work scratch hd)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (cmpLtNWDifference data work scratch hd) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (cmpLtNWDifference data work scratch hd) hg)
      (cmpLtNWDifference data work scratch hd)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (cmpLtNWDifference data work scratch hd) hg) φ := by
  have hsD : sentinel ∉ (sf_printed P (cmpLtNWDifference data work scratch hd) hg).lowFootprint :=
    sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsup
  have hbD : sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (cmpLtNWDifference data work scratch hd) hg = 0 := by
    unfold sf_budget
    rw [sf_D_K P hP _ _ _ _ _ _ _ _ hg, sf16r2_ledger_eq_zero _ hsD]
    simp [epsOf]
  exact sf_atom_att P hP σ p RL T _ hg (by
    rw [hbD]; exact sf16r2_KTrA_of_eq P .bands _ 1 _ T _ hg (sf_D_K P hP _ _ _ _ _ _ _ _ hg)) hTr hsup φ hcl hc

open Shor.AF.SF16 in
theorem sf_ok_cnot (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (a b : ℕ)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (Gate.CNOT a b))
    (ha : a < layoutTop RL) (hb : b < layoutTop RL) (hsent : layoutTop RL < sentinel)
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (Gate.CNOT a b) (AF.fullBoardAF 1 (Gate.CNOT a b)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (Gate.CNOT a b) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CNOT a b) hg)
      (Gate.CNOT a b) (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.CNOT a b) hg) φ := by
  have hsup : ∀ q ∈ (Gate.CNOT a b).qubitSupport, q < layoutTop RL := by
    intro q hq
    simp only [Gate.qubitSupport] at hq
    rcases hq with h | h <;> simp_all
  obtain ⟨hC, hbC⟩ := sf16r2_KTrA_atom_proof (qs := Model.qs) P hP .bands (j5Run σ p RL) (j5Classifier RL) T
    (Gate.CNOT a b) hg (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
    (sf_sentinel_not_foot P _ _ (layoutTop RL) hsent hsup)
  exact sf_atom_att P hP σ p RL T _ hg (by rw [hbC]; exact hC) hTr hsup φ hcl hc

section sf_atoms_RL
open Shor.AF.SF16

theorem sf_lt_data (RL : Reference.ReferenceShorLayout) : ∀ q ∈ RL.data.ownedQubits, q < layoutTop RL :=
  fun q hq => sf_layoutTop_gt RL q (Or.inr (Or.inl hq))
theorem sf_lt_work (RL : Reference.ReferenceShorLayout) : ∀ q ∈ RL.work.ownedQubits, q < layoutTop RL :=
  fun q hq => sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl hq)))
theorem sf_lt_scr (RL : Reference.ReferenceShorLayout) : ∀ q ∈ RL.scratch.ownedQubits, q < layoutTop RL :=
  fun q hq => sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl hq))))
theorem sf_lt_grow (RL : Reference.ReferenceShorLayout) : ∀ q ∈ (RL.data.grow 1).active.qubits, q < layoutTop RL :=
  fun q hq => by
    have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    refine sf_lt_data RL q ?_
    rcases this with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)

theorem sf_at_cppu1 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (_N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work) (ctrl : ℕ)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel) (T : Set ℕ) (phi : Angle)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) RL.data.active RL.work.active)
    (hg : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T
      (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace) hg)
      (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CPhaseProdUsing ctrl phi RL.data.active RL.work.active hw.step1Workspace) hg) φ := by
  refine sf_ok_macro P hP σ p RL T _ hg (some ctrl) phi _ _ (sf_macroArgs_cppu ctrl phi _) F ?_ hsent hTr φ hcl hc
  intro q hq
  rcases sf_cppu_support ctrl phi hw.step1Workspace q hq with h | h | h | h | h
  · exact h ▸ sf_layoutTop_gt RL ctrl (Or.inl hctrl)
  · exact sf_lt_data RL q (List.mem_append_left _ h)
  · exact sf_lt_data RL q (List.mem_append_right _ (List.mem_of_mem_drop h))
  · exact sf_lt_work RL q (List.mem_append_left _ h)
  · exact sf_lt_work RL q (List.mem_append_right _ h)

theorem sf_at_cppu5 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (_N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work) (ctrl : ℕ)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel) (T : Set ℕ) (phi : Angle)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T (some ctrl) (RL.data.grow 1).active RL.work.active)
    (hg : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T
      (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace) hg)
      (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CPhaseProdUsing ctrl phi (RL.data.grow 1).active RL.work.active hw.step5Workspace) hg) φ := by
  refine sf_ok_macro P hP σ p RL T _ hg (some ctrl) phi _ _ (sf_macroArgs_cppu ctrl phi _) F ?_ hsent hTr φ hcl hc
  intro q hq
  rcases sf_cppu_support ctrl phi hw.step5Workspace q hq with h | h | h | h | h
  · exact h ▸ sf_layoutTop_gt RL ctrl (Or.inl hctrl)
  · exact sf_lt_grow RL q h
  · exact sf_lt_data RL q (List.mem_append_right _ (List.mem_of_mem_drop h))
  · exact sf_lt_work RL q (List.mem_append_left _ h)
  · exact sf_lt_work RL q (List.mem_append_right _ h)

theorem sf_at_ppu2 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (_N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hsent : layoutTop RL < sentinel) (T : Set ℕ) (phi : Angle)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T none RL.work.active (RL.data.grow 1).active)
    (hg : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T
      (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace) hg)
      (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.PhaseProdUsing phi RL.work.active (RL.data.grow 1).active hw.step2Workspace) hg) φ := by
  refine sf_ok_macro P hP σ p RL T _ hg none phi _ _ (sf_macroArgs_ppu phi _) F ?_ hsent hTr φ hcl hc
  intro q hq
  rcases sf_ppu_support phi hw.step2Workspace q hq with h | h | h | h
  · exact sf_lt_work RL q (List.mem_append_left _ h)
  · exact sf_lt_work RL q (List.mem_append_right _ h)
  · exact sf_lt_grow RL q h
  · exact sf_lt_data RL q (List.mem_append_right _ (List.mem_of_mem_drop h))

theorem sf_at_ppu4 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (N : ℕ)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hsent : layoutTop RL < sentinel) (T : Set ℕ) (phi : Angle)
    (F : sf16r2_SiteFacts RL (j5Run σ p RL) T none RL.work.active RL.scratch.active)
    (hg : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T
      (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace) hg)
      (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.PhaseProdUsing phi RL.work.active RL.scratch.active hs4.mulWorkspace) hg) φ := by
  refine sf_ok_macro P hP σ p RL T _ hg none phi _ _ (sf_macroArgs_ppu phi _) F ?_ hsent hTr φ hcl hc
  intro q hq
  rcases sf_ppu_support phi hs4.mulWorkspace q hq with h | h | h | h
  · exact sf_lt_work RL q (List.mem_append_left _ h)
  · rw [hs4.mul_xReserve_eq] at h; exact sf_lt_work RL q (List.mem_append_right _ h)
  · exact sf_lt_scr RL q (List.mem_append_left _ h)
  · rw [hs4.mul_zReserve_eq] at h; exact sf_lt_scr RL q (List.mem_append_right _ h)

end sf_atoms_RL

section sf_atoms_RL2
open Shor.AF.SF16

theorem sf_step4_supp_lt (RL : Reference.ReferenceShorLayout) (N : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) :
    ∀ q ∈ (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4).qubitSupport, q < layoutTop RL := by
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

theorem sf_at_step3 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel) (T : Set ℕ)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (step3 N (RL.data.grow 1) RL.scratch RL.flag))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (step3 N (RL.data.grow 1) RL.scratch RL.flag)
      (AF.fullBoardAF 1 (step3 N (RL.data.grow 1) RL.scratch RL.flag)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (step3 N (RL.data.grow 1) RL.scratch RL.flag) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (step3 N (RL.data.grow 1) RL.scratch RL.flag) hg)
      (step3 N (RL.data.grow 1) RL.scratch RL.flag)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (step3 N (RL.data.grow 1) RL.scratch RL.flag) hg) φ := by
  refine sf_ok_step3 P hP σ p RL T N _ _ _ hg ?_ hsent hTr φ hcl hc
  intro q hq
  refine sf_core_supp_lt RL c N ctrl hw hs4 hctrl q ?_
  simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]
  exact Or.inr (Or.inr (Or.inl hq))

theorem sf_at_diff (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hsent : layoutTop RL < sentinel) (T : Set ℕ)
    (hg : (ofPolicyShaved P).GateWorkspaceOK
      (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T
      (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow)
      (AF.fullBoardAF 1 (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow) hg)
      (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow) hg) φ := by
  refine sf_ok_diff P hP σ p RL T _ _ _ _ hg ?_ hsent hTr φ hcl hc
  intro q hq
  refine sf_step4_supp_lt RL N hw hs4 q ?_
  unfold step4 cmpLtNW
  simp only [Gate.qubitSupport, Set.mem_union]
  tauto

theorem sf_at_cnot (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hsent : layoutTop RL < sentinel) (T : Set ℕ) (hsg)
    (hg : (ofPolicyShaved P).GateWorkspaceOK (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag))
    (hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag)
      (AF.fullBoardAF 1 (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag)) hg
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg))
    (φ : Model.State) (hcl : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ)
    (hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs
      (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag) hg φ) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag) hg)
      (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.CNOT (cmpLtNWSignQubit RL.scratch hsg) RL.flag) hg) φ := by
  have h1 := sf_step4_supp_lt RL N hw hs4
  refine sf_ok_cnot P hP σ p RL T _ _ hg ?_ ?_ hsent hTr φ hcl hc
  · refine h1 _ ?_
    unfold step4 cmpLtNW
    simp only [Gate.qubitSupport, Set.mem_union]
    exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
  · refine h1 _ ?_
    unfold step4 cmpLtNW
    simp only [Gate.qubitSupport, Set.mem_union]
    exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))

end sf_atoms_RL2

theorem sf_attPiece_atom (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (g : Gate) (hg0 : qftTrace g = []) (h : (ofPolicyShaved P).GateWorkspaceOK g) (φ : Model.State)
    (H : AttBound (j5Run σ p RL)
      (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) g h) g
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) g h) φ) :
    AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx (.atom g hg0) h φ := by
  unfold AttPiece
  rw [sf_N2_atom P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx g hg0 h rfl]
  exact H

theorem sf_core_shape (ctx : ArithmeticContext) :
    ∃ (phi1 phi2 phi4 phi5 : Angle) (h1 : qftTrace (H_reg ctx.work.active) = [])
      (h2 : qftTrace (Gate.CPhaseProdUsing ctx.ctrl phi1 ctx.data.active ctx.work.active
        ctx.hworkspace.step1Workspace) = [])
      (h3 : qftTrace (Gate.PhaseProdUsing phi2 ctx.work.active (ctx.data.grow 1).active
        ctx.hworkspace.step2Workspace) = [])
      (h4 : qftTrace (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) = [])
      (h5 : qftTrace (Gate.PhaseProdUsing phi4 ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace) = [])
      (h6 : qftTrace (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) = [])
      (h7 : qftTrace (Gate.CNOT (cmpLtNWSignQubit ctx.scratch
        (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) ctx.flag) = [])
      (h9 : qftTrace (Gate.CPhaseProdUsing ctx.ctrl phi5 (ctx.data.grow 1).active ctx.work.active
        ctx.hworkspace.step5Workspace) = []),
      corePlan ctx =
        .seq (.seq (.atom (H_reg ctx.work.active) h1) (.seq (.atom (Gate.CPhaseProdUsing ctx.ctrl phi1
            ctx.data.active ctx.work.active ctx.hworkspace.step1Workspace) h2) (.adj (.qft .step1))))
        (.seq (.seq (.qft .step2Enter) (.seq (.atom (Gate.PhaseProdUsing phi2 ctx.work.active
            (ctx.data.grow 1).active ctx.hworkspace.step2Workspace) h3) (.adj (.qft .step2Exit))))
        (.seq (.atom (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) h4)
        (.seq (.seq (.seq (.qft .step4ComputeEnter) (.seq (.atom (Gate.PhaseProdUsing phi4 ctx.work.active
            ctx.scratch.active ctx.hstep4.mulWorkspace) h5) (.adj (.qft .step4ComputeExit))))
          (.seq (.atom (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) h6)
          (.seq (.atom (Gate.CNOT (cmpLtNWSignQubit ctx.scratch
            (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) ctx.flag) h7)
          (.seq (.adj (.atom (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch
            ctx.hstep4.data_can_grow) h6))
          (.adj (.seq (.qft .step4UncomputeExit) (.seq (.atom (Gate.PhaseProdUsing phi4 ctx.work.active
            ctx.scratch.active ctx.hstep4.mulWorkspace) h5) (.adj (.qft .step4UncomputeEnter)))))))))
        (.adj (.seq (.atom (H_reg ctx.work.active) h1) (.seq (.atom (Gate.CPhaseProdUsing ctx.ctrl phi5
            (ctx.data.grow 1).active ctx.work.active ctx.hworkspace.step5Workspace) h9)
            (.adj (.qft .step5)))))))) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- **N4 (atom leaves of the core plan).** Steps 1,2,3,5 at `coreT`, step 4 at `S0 ∪ cat`. -/
theorem sf_N4_leaf_atoms (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η) (ch : Role → FourierChoice)
    (hL : KickCoreLayout σ p RL (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (_fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s))
    (s1 s2 s3 s4 s5 : ArithmeticPlan)
    (hplan : corePlan (configContext cfg) = .seq s1 (.seq s2 (.seq s3 (.seq s4 s5)))) :
    (∀ s ∈ [s1, s2, s3, s5], sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩
        (configContext cfg) (coreT σ p RL) s sf_isAtom) ∧
    sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ (configContext cfg)
        (sf_S0 RL (j5Run σ p RL).lay ∪ sf16r2_catSet (j5Run σ p RL).lay) s4 sf_isAtom := by
  obtain ⟨phi1, phi2, phi4, phi5, h1, h2, h3, h4, h5, h6, h7, h9, hcp⟩ := sf_core_shape (configContext cfg)
  rw [hcp] at hplan
  cases hplan
  have hcd : (configContext cfg).ctrl ∉ (configContext cfg).data.active.qubits :=
    fun h => iso.1 (List.mem_append_left _ h)
  have hcg : (configContext cfg).ctrl ∉ ((configContext cfg).data.grow 1).active.qubits := by
    intro h
    apply iso.1
    rw [← Gate.ExtReg.ownedQubits_grow (configContext cfg).data 1]
    exact List.mem_append_left _ h
  have hcw : (configContext cfg).ctrl ∉ (configContext cfg).work.active.qubits :=
    fun h => iso.2.1 (List.mem_append_left _ h)
  have hσ := hL.scopes
  have hlay := hL.space
  have hW := hL.widths
  have hscr := hL.scr
  have hctrl := hL.ctrl
  have hsent := hL.sent
  have hdata := hL.data
  have hwork := hL.work
  have hscratch := hL.scratch
  have hflag := hL.flag
  rcases RL with ⟨x0, d0, w0, sc0, f0⟩
  have e1 : cfg.env.data = d0 := hdata
  have e2 : cfg.env.work = w0 := hwork
  have e3 : cfg.env.scratch = sc0 := hscratch
  have e4 : cfg.flag = f0 := hflag
  subst e1 e2 e3 e4
  set RL : Reference.ReferenceShorLayout := ⟨x0, cfg.env.data, cfg.env.work, cfg.env.scratch, cfg.flag⟩ with hRL
  have hw := cfg.env.circuit_workspace
  have hs4 := cfg.step4_workspace
  have hT0' : sf_S0 RL (j5Run σ p RL).lay ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) := Set.subset_union_left
  have hHs : {q | q ∈ RL.scratch.active.qubits} ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) :=
    Set.subset_union_right
  have hsS0 : AFP12.sf_S RL.data RL.work RL.scratch ⊆ sf_S0 RL (j5Run σ p RL).lay :=
    fun q hq => Or.inl (Or.inl (Or.inl hq))
  have hsTH : AFP12.sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) :=
    hsS0.trans hT0'
  have hF1 := sf_site_facts_corr σ p hσ RL hlay hW hscr cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some cfg.ctrl)
    (fun c' h => by cases h; exact hctrl) RL.data.active RL.work.active
  have hF5 := sf_site_facts_corr σ p hσ RL hlay hW hscr cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some cfg.ctrl)
    (fun c' h => by cases h; exact hctrl) (RL.data.grow 1).active RL.work.active
  have hF2 := sf_site_facts_corr σ p hσ RL hlay hW hscr cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace
    (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
    (fun c' h => by cases h) RL.work.active (RL.data.grow 1).active
  have hF4 := sf_sitefacts_T0 RL (j5Run σ p RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
    (sf_S0 RL (j5Run σ p RL).lay) _ _
    (sf_site_facts_corr σ p hσ RL hlay hW hscr cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace
      (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
      (fun c' h => by cases h) RL.work.active RL.scratch.active)
    (Or.inl (Or.inr rfl)) (fun q hq => Or.inl (Or.inl (Or.inr hq)))
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · intro q h φ hq hF _ hcl hcl'
      simp only [sf_Piece] at hq
      rcases hq with rfl | rfl | rfl
      · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_ok_hreg P hP σ p RL _ _ (fun q hq => sf_lt_work RL q (List.mem_append_left _ hq)) hsent h
            (sf_Tr_mono hsTH (sf_j5_tr_hreg P _ _ h)) φ hcl hcl')
      · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_at_cppu1 P hP σ p RL cfg.env.N cfg.env.circuit_workspace _ hctrl hsent _ _ hF1 h
            (sf_Tr_mono hsTH (sf_j5_tr_cphase1 P (configContext cfg) hcd hcw _ h)) φ hcl hcl')
      · exact hF.elim
    · intro q h φ hq hF _ hcl hcl'
      simp only [sf_Piece] at hq
      rcases hq with rfl | rfl | rfl
      · exact hF.elim
      · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_at_ppu2 P hP σ p RL cfg.env.N cfg.env.circuit_workspace hsent _ _ hF2 h
            (sf_Tr_mono hsTH (sf_j5_tr_phase2 P (configContext cfg) _ h)) φ hcl hcl')
      · exact hF.elim
    · intro q h φ hq hF _ hcl hcl'
      simp only [sf_Piece] at hq
      subst hq
      exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_at_step3 P hP σ p RL cfg.c cfg.env.N cfg.ctrl cfg.env.circuit_workspace cfg.step4_workspace hctrl hsent _ h
            (sf_Tr_mono hsTH (sf_j5_tr_step3 P _ (configContext cfg) h)) φ hcl hcl')
    · intro q h φ hq hF _ hcl hcl'
      simp only [sf_Piece] at hq
      rcases hq with rfl | rfl | rfl
      · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_ok_hreg P hP σ p RL _ _ (fun q hq => sf_lt_work RL q (List.mem_append_left _ hq)) hsent h
            (sf_Tr_mono hsTH (sf_j5_tr_hreg P _ _ h)) φ hcl hcl')
      · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
          (sf_at_cppu5 P hP σ p RL cfg.env.N cfg.env.circuit_workspace _ hctrl hsent _ _ hF5 h
            (sf_Tr_mono hsTH (sf_j5_tr_cphase5 P (configContext cfg) hcg hcw _ h)) φ hcl hcl')
      · exact hF.elim
  · intro q h φ hq hF _ hcl hcl'
    simp only [sf_Piece] at hq
    have ppu : ∀ hg, AFP12.sf_Tr Model.qs (ofPolicyShaved P) (sf_S0 RL (j5Run σ p RL).lay)
        (Gate.PhaseProdUsing phi4 RL.work.active RL.scratch.active cfg.step4_workspace.mulWorkspace)
        (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi4 RL.work.active RL.scratch.active
          cfg.step4_workspace.mulWorkspace)) hg
        (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hg) :=
      fun hg => sf_Tr_mono hsS0 (sf_j5_tr_phase4 P (configContext cfg) _ hg)
    rcases hq with (rfl | rfl | rfl) | rfl | rfl | rfl | (rfl | rfl | rfl)
    · exact hF.elim
    · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
        (sf_at_ppu4 P hP σ p RL cfg.env.N cfg.step4_workspace hsent _ _ hF4 h (ppu h) φ hcl hcl')
    · exact hF.elim
    · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
        (sf_at_diff P hP σ p RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hsent _ h
          (sf_Tr_mono hsS0 (sf_j5_tr_diff P _ (configContext cfg) h)) φ hcl hcl')
    · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
        (sf_at_cnot P hP σ p RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hsent _ _ h
          (sf_Tr_mono hsS0 (sf_j5_tr_cnot P _ _ _ h)) φ hcl hcl')
    · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
        (sf_at_diff P hP σ p RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hsent _ h
          (sf_Tr_mono hsS0 (sf_j5_tr_diff P _ (configContext cfg) h)) φ hcl hcl')
    · exact hF.elim
    · exact sf_attPiece_atom P σ p RL ch _ _ _ h φ
        (sf_at_ppu4 P hP σ p RL cfg.env.N cfg.step4_workspace hsent _ _ hF4 h (ppu h) φ hcl hcl')
    · exact hF.elim


theorem sf_qft_att (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (hσ : ScopesOK σ p) (hsent : layoutTop RL < sentinel)
    (T : Set ℕ) (hS0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T) (r : ExtReg)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (hlt : ∀ q ∈ r.ownedQubits, q < layoutTop RL) (hres : ∀ q ∈ r.reserve.qubits, q ∈ T)
    (hact : ∀ q ∈ r.active.qubits, q ∉ T) (hSize : regSize r.active < bigMstar)
    (w : Model.State) (hw : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (Gate.QFT r) hws w) :
    AttBound (j5Run σ p RL) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
      (Gate.QFT r) hws) (Gate.QFT r)
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) hws) w := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have hApart : ∀ q ∈ r.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧
      q ∉ (j5Run σ p RL).lay.car.qubits ∧ q ≠ (j5Run σ p RL).lay.tIdle := by
    intro q hq
    have h1 := hlt q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hcatge q h; omega
    · have := hcarge q h; omega
    · have := hge.2; omega
  have hfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.QFT r).qubitSupport :=
    fun q hq hq' => (hApart q hq').1 hq
  have hsf : sentinel ∉ (sf_printed P (Gate.QFT r) hws).lowFootprint := fun h => by
    have := hlt _ (sf_printed_foot_sub P _ hws sentinel h); omega
  have hK : sf16r2_KTrA Model.qs P .bands (j5Run σ p RL) 1 (j5Classifier RL) T (Gate.QFT r) hws
      (sf_budget P .bands (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) hws) :=
    sf_leaf_qft sf_qk_main P hP σ p RL T r hws
      (fun s f _ hσs => sf_N8_layoutFits σ p hσ (layoutTop RL) (some (scratchHost RL)) s f hσs)
      hSize hApart
      ⟨hres, fun q hq => hS0 (Or.inl (Or.inl (Or.inr hq))), hS0 (Or.inl (Or.inr rfl))⟩
      hact hsf
  have hQz : ∀ q ∈ T ∪ sf16r2_catSet (j5Run σ p RL).lay, q ∉ r.active.qubits := by
    rintro q (hq | hq) hq'
    · exact hact q hq' hq
    · exact hfoot q hq (by
        show q ∈ r.ownedQubits
        exact List.mem_append_left _ hq')
  have hTr : AFP12.sf_Tr Model.qs (ofPolicyShaved P) T (Gate.QFT r) (AF.fullBoardAF 1 (Gate.QFT r)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := AFP12.sf_Tr_fba_fix rfl hws
  obtain ⟨e, -, -⟩ := sf_hop hP (Set.subset_union_left) hTr (AFP12.sf_pres_QFT r hQz) hw hcl
  exact sf_N1_attBound P (j5Run σ p RL) (j5Classifier RL) T (Gate.QFT r) hws _ hK w hw hcl
    (by rw [e]; rfl) (sf16r2_printed_foot P (j5Run σ p RL) (Gate.QFT r) hws hfoot)


theorem sf_qft_piece (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (hσ : ScopesOK σ p) (hsent : layoutTop RL < sentinel)
    (ch : Role → FourierChoice) (ctx : ArithmeticContext) (s : Site)
    (T : Set ℕ) (hS0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T)
    (hlt : ∀ q ∈ (siteRegister ctx s).ownedQubits, q < layoutTop RL)
    (hres : ∀ q ∈ (siteRegister ctx s).reserve.qubits, q ∈ T)
    (hact : ∀ q ∈ (siteRegister ctx s).active.qubits, q ∉ T)
    (hSize : regSize (siteRegister ctx s).active < bigMstar) :
    ∀ (h : (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx))
      (φ : Model.State), Kicked ⟨ofPolicyShaved P, ch⟩ (.qft s) →
      AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) φ →
      (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceCleanState Model.qs
        ((ArithmeticPlan.qft s).erase ctx) h φ →
      AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx (.qft s) h φ := by
  intro h φ hK hCl hcl
  have hex : ch (siteRole s) = .exact := hK
  have e2 := sf_N2_qft P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx s h rfl hex
  unfold AttPiece
  rw [e2]
  have e1 : j5LowerRK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx (.qft s) h =
      lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL) (.QFT (siteRegister ctx s)) h := by
    simp only [j5LowerRK, hex]
    cases s <;> rfl
  rw [e1]
  exact sf_qft_att P hP σ p RL hσ hsent T hS0 (siteRegister ctx s) h hlt hres hact hSize φ hCl hcl


theorem sf_N5_core (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (ctx : ArithmeticContext) (ch : Role → FourierChoice)
    (hL : KickCoreLayout σ p RL ctx)
    (s1 s2 s3 s4 s5 : ArithmeticPlan)
    (hplan : corePlan ctx = .seq s1 (.seq s2 (.seq s3 (.seq s4 s5)))) :
    (∀ s ∈ [s1, s2, s3, s5], sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩
        ctx (coreT σ p RL) s sf_isQft) ∧
    sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ ctx
        (sf_S0 RL (j5Run σ p RL).lay ∪ sf16r2_catSet (j5Run σ p RL).lay) s4 sf_isQft := by
  have key : ∃ a1 a2 a3 a4 a5 : ArithmeticPlan, corePlan ctx = .seq a1 (.seq a2 (.seq a3 (.seq a4 a5))) ∧
      (∀ q, sf_Piece a1 q → sf_isQft q → q = .qft .step1) ∧
      (∀ q, sf_Piece a2 q → sf_isQft q → q = .qft .step2Enter ∨ q = .qft .step2Exit) ∧
      (∀ q, sf_Piece a3 q → ¬ sf_isQft q) ∧
      (∀ q, sf_Piece a4 q → sf_isQft q → q = .qft .step4ComputeEnter ∨ q = .qft .step4ComputeExit ∨
        q = .qft .step4UncomputeEnter ∨ q = .qft .step4UncomputeExit) ∧
      (∀ q, sf_Piece a5 q → sf_isQft q → q = .qft .step5) := by
    refine ⟨_, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq hQ
      have hq' : sf_Piece (.seq (.atom _ _) (.seq (.atom _ _) (.adj (.qft .step1)))) q := hq
      simp only [sf_Piece] at hq'
      rcases hq' with h | h | h <;> subst h <;> first | (simp [sf_isQft] at hQ; done) | rfl
    · intro q hq hQ
      have hq' : sf_Piece (.seq (.qft .step2Enter) (.seq (.atom _ _) (.adj (.qft .step2Exit)))) q := hq
      simp only [sf_Piece] at hq'
      rcases hq' with h | h | h <;> subst h <;> first | (simp [sf_isQft] at hQ; done) | simp
    · intro q hq hQ
      have hq' : sf_Piece (.atom _ _) q := hq
      simp only [sf_Piece] at hq'
      subst hq'; simp [sf_isQft] at hQ
    · intro q hq hQ
      have hq' : sf_Piece (.seq (.seq (.qft .step4ComputeEnter) (.seq (.atom _ _) (.adj (.qft .step4ComputeExit))))
        (.seq (.atom _ _) (.seq (.atom _ _) (.seq (.adj (.atom _ _))
          (.adj (.seq (.qft .step4UncomputeExit) (.seq (.atom _ _) (.adj (.qft .step4UncomputeEnter))))))))) q := hq
      simp only [sf_Piece] at hq'
      rcases hq' with (h | h | h) | h | h | h | h | h | h <;> subst h <;>
        first | (simp [sf_isQft] at hQ; done) | simp
    · intro q hq hQ
      have hq' : sf_Piece (.adj (.seq (.atom _ _) (.seq (.atom _ _) (.adj (.qft .step5))))) q := hq
      simp only [sf_Piece] at hq'
      rcases hq' with h | h | h <;> subst h <;> first | (simp [sf_isQft] at hQ; done) | rfl
  obtain ⟨a1, a2, a3, a4, a5, hcp, h1, h2, h3, h4, h5⟩ := key
  rw [hcp] at hplan
  simp only [ArithmeticPlan.seq.injEq] at hplan
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hplan
  clear hcp
  obtain ⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ := ctx
  obtain ⟨x, d, wk, sc, f⟩ := RL
  obtain ⟨hσ, hd, hwk, hsc, hfl, hlay, hW, hscr, hctrl, hsent⟩ := hL
  change data = d at hd
  change work = wk at hwk
  change scratch = sc at hsc
  change flag = f at hfl
  subst hd hwk hsc hfl
  set RL : Reference.ReferenceShorLayout := ⟨x, data, work, scratch, flag⟩ with hRL
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hS0 : sf_S0 RL (j5Run σ p RL).lay ⊆ sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL := Set.subset_union_left
  have hres15 : ∀ q, q ∈ (data.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits →
      q ∈ sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL := by
    intro q hq
    refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
    rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hdis15 : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (data.grow 1).active.qubits ∨ q ∈ work.active.qubits ∨ q = flag) →
      ∀ q ∈ W, q ∉ sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL := fun W hW' q hq hT =>
    Set.disjoint_left.1 (sf_disjA RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI W hW') (Or.inl hT) hq
  have L15 : ∀ s : Site, (s = .step1 ∨ s = .step2Enter ∨ s = .step2Exit ∨ s = .step5) →
      ∀ (h : (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceOK
          ((ArithmeticPlan.qft s).erase (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext)))
        (φ : Model.State), Kicked ⟨ofPolicyShaved P, ch⟩ (.qft s) →
        AFP12.sf_Cl Model.qs (coreT σ p RL) φ →
        (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceCleanState Model.qs
          ((ArithmeticPlan.qft s).erase (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext)) h φ →
        AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩
          (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) (.qft s) h φ := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine sf_qft_piece P hP σ p RL hσ hsent ch _ .step1 _ hS0 ?_ ?_ ?_ hW.2.2.2.1
      · intro q hq
        have h' : q ∈ work.ownedQubits := hq
        exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl h')))
      · intro q hq
        exact hres15 q (Or.inr hq)
      · exact hdis15 {q | q ∈ (siteRegister (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) .step1).active.qubits}
          (fun q hq => Or.inr (Or.inl hq))
    · refine sf_qft_piece P hP σ p RL hσ hsent ch _ .step2Enter _ hS0 ?_ ?_ ?_ hW.2.2.1
      · intro q hq
        have h' : q ∈ (data.grow 1).ownedQubits := hq
        rw [Gate.ExtReg.ownedQubits_grow] at h'
        exact sf_layoutTop_gt RL q (Or.inr (Or.inl h'))
      · intro q hq
        exact hres15 q (Or.inl hq)
      · exact hdis15 {q | q ∈ (siteRegister (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) .step2Enter).active.qubits}
          (fun q hq => Or.inl hq)
    · refine sf_qft_piece P hP σ p RL hσ hsent ch _ .step2Exit _ hS0 ?_ ?_ ?_ hW.2.2.1
      · intro q hq
        have h' : q ∈ (data.grow 1).ownedQubits := hq
        rw [Gate.ExtReg.ownedQubits_grow] at h'
        exact sf_layoutTop_gt RL q (Or.inr (Or.inl h'))
      · intro q hq
        exact hres15 q (Or.inl hq)
      · exact hdis15 {q | q ∈ (siteRegister (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) .step2Exit).active.qubits}
          (fun q hq => Or.inl hq)
    · refine sf_qft_piece P hP σ p RL hσ hsent ch _ .step5 _ hS0 ?_ ?_ ?_ hW.2.2.2.1
      · intro q hq
        have h' : q ∈ work.ownedQubits := hq
        exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl h')))
      · intro q hq
        exact hres15 q (Or.inr hq)
      · exact hdis15 {q | q ∈ (siteRegister (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) .step5).active.qubits}
          (fun q hq => Or.inr (Or.inl hq))
  have hres4 : ∀ q ∈ scratch.reserve.qubits, q ∈ sf_S0 RL (j5Run σ p RL).lay :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hq))))
  have L4 : ∀ s : Site, (s = .step4ComputeEnter ∨ s = .step4ComputeExit ∨ s = .step4UncomputeEnter ∨
      s = .step4UncomputeExit) →
      ∀ (h : (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceOK
          ((ArithmeticPlan.qft s).erase (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext)))
        (φ : Model.State), Kicked ⟨ofPolicyShaved P, ch⟩ (.qft s) →
        AFP12.sf_Cl Model.qs (sf_S0 RL (j5Run σ p RL).lay ∪ sf16r2_catSet (j5Run σ p RL).lay) φ →
        (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.GateWorkspaceCleanState Model.qs
          ((ArithmeticPlan.qft s).erase (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext)) h φ →
        AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩
          (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) (.qft s) h φ := by
    intro s hs
    have hsite : ∀ s' : Site, (s' = .step4ComputeEnter ∨ s' = .step4ComputeExit ∨ s' = .step4UncomputeEnter ∨
        s' = .step4UncomputeExit) → siteRegister (⟨c, N, ctrl, data, work, scratch, flag, hw, hs4⟩ : ArithmeticContext) s' = hs4.mulWorkspace.zExt := by
      rintro s' (rfl | rfl | rfl | rfl) <;> rfl
    have hsr := hsite s hs
    refine sf_qft_piece P hP σ p RL hσ hsent ch _ s _ subset_rfl ?_ ?_ ?_ ?_
    · intro q hq
      rw [hsr] at hq
      have h' : q ∈ scratch.active.qubits ++ hs4.mulWorkspace.zReserve.qubits := hq
      rw [hs4.mul_zReserve_eq] at h'
      exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · intro q hq
      rw [hsr] at hq
      have h' : q ∈ hs4.mulWorkspace.zReserve.qubits := hq
      rw [hs4.mul_zReserve_eq] at h'
      exact hres4 q h'
    · intro q hq hT
      rw [hsr] at hq
      exact Set.disjoint_left.1 (sf_disjA0 RL N hw hs4 hlay (j5Run σ p RL).lay hcc htI
        {q | q ∈ scratch.active.qubits} (fun q hq => Or.inr (Or.inr (Or.inr hq)))) (Or.inl hT) hq
    · rw [hsr]; exact hW.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    intro q h φ hpc hF hK hCl hcl
    rcases hs with rfl | rfl | rfl | rfl
    · obtain rfl := h1 q hpc hF
      exact L15 _ (Or.inl rfl) h φ hK hCl hcl
    · rcases h2 q hpc hF with rfl | rfl
      · exact L15 _ (Or.inr (Or.inl rfl)) h φ hK hCl hcl
      · exact L15 _ (Or.inr (Or.inr (Or.inl rfl))) h φ hK hCl hcl
    · exact absurd hF (h3 q hpc)
    · obtain rfl := h5 q hpc hF
      exact L15 _ (Or.inr (Or.inr (Or.inr rfl))) h φ hK hCl hcl
  · intro q h φ hpc hF hK hCl hcl
    rcases h4 q hpc hF with rfl | rfl | rfl | rfl
    · exact L4 _ (Or.inl rfl) h φ hK hCl hcl
    · exact L4 _ (Or.inr (Or.inl rfl)) h φ hK hCl hcl
    · exact L4 _ (Or.inr (Or.inr (Or.inl rfl))) h φ hK hCl hcl
    · exact L4 _ (Or.inr (Or.inr (Or.inr rfl))) h φ hK hCl hcl

/-- **N5 (exact-QFT leaves of the core plan).** Same sets as N4. -/
theorem sf_N5_leaf_qft (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η) (ch : Role → FourierChoice)
    (hL : KickCoreLayout σ p RL (configContext cfg)) (_iso : FullControlIsolated (configContext cfg))
    (_fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s))
    (s1 s2 s3 s4 s5 : ArithmeticPlan)
    (hplan : corePlan (configContext cfg) = .seq s1 (.seq s2 (.seq s3 (.seq s4 s5)))) :
    (∀ s ∈ [s1, s2, s3, s5], sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩
        (configContext cfg) (coreT σ p RL) s sf_isQft) ∧
    sf_LeafOK P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ (configContext cfg)
        (sf_S0 RL (j5Run σ p RL).lay ∪ sf16r2_catSet (j5Run σ p RL).lay) s4 sf_isQft := by
  exact sf_N5_core P hP σ p RL (configContext cfg) ch hL s1 s2 s3 s4 s5 hplan

section sf_chainEv
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
/-- `sf_core_chain` phrased on the exact trajectory states `qs.eval step_i ..`. -/
theorem sf_core_chain_ev (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofPolicyShaved P).GateWorkspaceCleanState qs (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws w) :
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step1 c N ctrl RL.data RL.work hw) hws.1 w ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step2 N RL.data RL.work hw) hws.2.1
        (qs.eval (step1 c N ctrl RL.data RL.work hw) w) ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.2.2.1
        (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)) ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.2.2.1
        (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))) ∧
      (ofPolicyShaved P).GateWorkspaceCleanState qs (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2.2.2
        (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)))) ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (qs.eval (step1 c N ctrl RL.data RL.work hw) w) ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay)
        (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)) ∧
      sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay)
        (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))) ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay)
        (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)))) := by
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
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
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
  exact ⟨c1, c2, c3, c4, c5, cl1, cl2, cl3', cl4⟩

end sf_chainEv

theorem sf_piece_kind : ∀ (p q : ArithmeticPlan), sf_Piece p q → sf_isAtom q ∨ sf_isQft q := by
  intro p
  induction p with
  | atom g hg => intro q h; subst h; exact Or.inl trivial
  | qft s => intro q h; subst h; exact Or.inr trivial
  | seq a b ia ib =>
    intro q h
    rcases h with h | h
    · exact ia q h
    · exact ib q h
  | adj a ia => intro q h; exact ia q h

theorem sf_leaf_combine {P : ShorLoweringPolicy} {k : KRun} {cls : Classifier} {A : ArithmeticPolicy}
    {ctx : ArithmeticContext} {T : Set ℕ} {p : ArithmeticPlan}
    (LA : sf_LeafOK P k cls A ctx T p sf_isAtom) (LQ : sf_LeafOK P k cls A ctx T p sf_isQft) :
    sf_LeafOK P k cls A ctx T p fun _ => True := by
  intro q h φ hp _ hk hcl cr
  rcases sf_piece_kind p q hp with ha | hq
  · exact LA q h φ hp ha hk hcl cr
  · exact LQ q h φ hp hq hk hcl cr

def sf_seqL : ArithmeticPlan → ArithmeticPlan
  | .seq a _ => a
  | p => p

def sf_seqR : ArithmeticPlan → ArithmeticPlan
  | .seq _ b => b
  | p => p

theorem sf_planAll_seq {ctx : ArithmeticContext} {L : PhaseProductLowerer}
    {Q : (p : ArithmeticPlan) → L.GateWorkspaceOK (p.erase ctx) → Model.State → Prop}
    {a b : ArithmeticPlan} {h : L.GateWorkspaceOK ((ArithmeticPlan.seq a b).erase ctx)} {ψ : Model.State}
    (H1 : PlanAll ctx L Q a h.1 ψ) (H2 : PlanAll ctx L Q b h.2 (Model.evalG (a.erase ctx) ψ)) :
    PlanAll ctx L Q (.seq a b) h ψ := ⟨H1, H2⟩

set_option maxRecDepth 8192 in
theorem sf_j5AqftK_pieces : J5AqftKickPiecesStmt := by
  intro P hP σ p RL η cfg ch hL iso fits hw ψ hψ hCl
  obtain ⟨x, d, wk, sc, f⟩ := RL
  have h1 : cfg.env.data = d := hL.data
  have h2 : cfg.env.work = wk := hL.work
  have h3 : cfg.env.scratch = sc := hL.scratch
  have h4 : cfg.flag = f := hL.flag
  subst h1 h2 h3 h4
  set RL : Reference.ReferenceShorLayout := ⟨x, cfg.env.data, cfg.env.work, cfg.env.scratch, cfg.flag⟩ with hRL
  set ctx := configContext cfg with hctx
  have hcr := coreInput_compilerReady cfg (ofPolicyShaved P) hP iso hw hψ
  have hcy : cfg.ctrl ∉ cfg.env.data.active.qubits := fun h => iso.1 (List.mem_append_left _ h)
  have hcg : cfg.ctrl ∉ (cfg.env.data.grow 1).active.qubits := by
    intro h
    apply iso.1
    show cfg.ctrl ∈ cfg.env.data.ownedQubits
    rw [← Gate.ExtReg.ownedQubits_grow cfg.env.data 1]
    exact List.mem_append_left _ h
  have hcw : cfg.ctrl ∉ cfg.env.work.active.qubits := fun h => iso.2.1 (List.mem_append_left _ h)
  have hc : cfg.ctrl ∉ cfg.env.scratch.ownedQubits := iso.2.2.1
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  obtain ⟨c1, c2, c3, c4, c5, cl1, cl2, cl3, cl4⟩ :=
    sf_core_chain_ev (qs := Model.qs) P hP RL cfg.c cfg.env.N cfg.ctrl cfg.env.circuit_workspace
      cfg.step4_workspace cfg.layout hc hcy hcw hcg hL.space (j5Run σ p RL).lay hcc htI hw ψ hCl hcr
  have hn := Readout.cmodMul_noIdeal (cm := cfg.c) (N := cfg.env.N) (c := cfg.ctrl) (flag := cfg.flag)
    cfg.env.circuit_workspace cfg.step4_workspace
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps cfg.c cfg.env.N cfg.ctrl (step5Constant cfg.c cfg.env.N)
    cfg.env.data cfg.env.work cfg.env.scratch cfg.flag cfg.env.circuit_workspace cfg.step4_workspace
  have dA := fun W hW => sf_disjA RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hL.space
    (j5Run σ p RL).lay hcc htI W hW
  have dA0 := fun W hW => sf_disjA0 RL cfg.env.N cfg.env.circuit_workspace cfg.step4_workspace hL.space
    (j5Run σ p RL).lay hcc htI W hW
  have hcp : corePlan ctx = .seq (sf_seqL (corePlan ctx)) (.seq (sf_seqL (sf_seqR (corePlan ctx)))
      (.seq (sf_seqL (sf_seqR (sf_seqR (corePlan ctx))))
      (.seq (sf_seqL (sf_seqR (sf_seqR (sf_seqR (corePlan ctx)))))
        (sf_seqR (sf_seqR (sf_seqR (sf_seqR (corePlan ctx)))))))) := rfl
  have LA := sf_N4_leaf_atoms P hP σ p RL cfg ch hL iso fits _ _ _ _ _ hcp
  have LQ := sf_N5_leaf_qft P hP σ p RL cfg ch hL iso fits _ _ _ _ _ hcp
  have L1 := sf_leaf_combine (LA.1 (sf_seqL (corePlan ctx)) (by simp)) (LQ.1 _ (by simp))
  have L2 := sf_leaf_combine (LA.1 (sf_seqL (sf_seqR (corePlan ctx))) (by simp)) (LQ.1 _ (by simp))
  have L3 := sf_leaf_combine (LA.1 (sf_seqL (sf_seqR (sf_seqR (corePlan ctx)))) (by simp))
    (LQ.1 _ (by simp))
  have L5 := sf_leaf_combine (LA.1 (sf_seqR (sf_seqR (sf_seqR (sf_seqR (corePlan ctx))))) (by simp))
    (LQ.1 _ (by simp))
  have L4 := sf_leaf_combine LA.2 LQ.2
  have hA : (⟨ofPolicyShaved P, ch⟩ : ArithmeticPolicy).compiler.policy.Admissible := hP
  show PlanAll ctx (ofPolicyShaved P) _ (.seq (sf_seqL (corePlan ctx)) (.seq (sf_seqL (sf_seqR (corePlan ctx)))
      (.seq (sf_seqL (sf_seqR (sf_seqR (corePlan ctx))))
      (.seq (sf_seqL (sf_seqR (sf_seqR (sf_seqR (corePlan ctx)))))
        (sf_seqR (sf_seqR (sf_seqR (sf_seqR (corePlan ctx))))))))) hw ψ
  refine sf_planAll_seq ?_ (sf_planAll_seq ?_ (sf_planAll_seq ?_ (sf_planAll_seq ?_ ?_)))
  · exact sf_N3_planAll_kick_gen P _ _ _ hA ctx _ (sf_seqL (corePlan ctx)) n1 (dA _ ws1) L1 _ ψ hCl c1
  · exact sf_N3_planAll_kick_gen P _ _ _ hA ctx _ (sf_seqL (sf_seqR (corePlan ctx))) n2 (dA _ ws2) L2 _ _ cl1 c2
  · exact sf_N3_planAll_kick_gen P _ _ _ hA ctx _ (sf_seqL (sf_seqR (sf_seqR (corePlan ctx)))) n3 (dA _ ws3) L3 _ _ cl2 c3
  · exact sf_N3_planAll_kick_gen P _ _ _ hA ctx _ (sf_seqL (sf_seqR (sf_seqR (sf_seqR (corePlan ctx))))) n4 (dA0 _ ws4) L4 _ _ cl3 c4
  · exact sf_N3_planAll_kick_gen P _ _ _ hA ctx _ (sf_seqR (sf_seqR (sf_seqR (sf_seqR (corePlan ctx))))) n5 (dA _ ws5) L5 _ _ cl4 c5

/-- **D1** (reference name): every kicked piece of the driver core on the upstream trajectory, within its ledger. -/
theorem j5AqftKickPieces : J5AqftKickPiecesStmt := sf_j5AqftK_pieces

end KickCert
end J5Aqft
end Hybrid
