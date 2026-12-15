import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickSites
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrectTree

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- D1: the kicked leaves of B20's tree driver on the upstream trajectory. -/
def TreePiecesStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofTreeShaved P t).GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        PlanAll (configContext cfg) (ofTreeShaved P t)
          (fun q h φ => Kicked ⟨ofTreeShaved P t, ch⟩ q →
            AttPieceT P t (j5Run σ p RL) (j5Classifier RL) ⟨ofTreeShaved P t, ch⟩ (configContext cfg) q h φ)
          (corePlan (configContext cfg)) hw ψ

/-- The rounding ledger of the tree driver itself, including its release. -/
noncomputable def kickEpsT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : ℝ :=
  epsOf p (ledgerUnits (j5AqftTreeCoreRK P t ((j5Run σ p RL).withMode .ledger) (j5Classifier RL) ch ctx hw))

/-- D3: the tree driver's attached one-core error against the ideal multiplier. -/
def TreeCoreErrorStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofTreeShaved P t).GateWorkspaceOK (configContext cfg).coreGate),
      ∀ ψ ∈ coreInputCode (configContext cfg), AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        ‖Model.evalLG (j5AqftTreeCoreRK P t (j5Run σ p RL) (j5Classifier RL) ch (configContext cfg) hw)
              (att (j5Run σ p RL) ψ) - att (j5Run σ p RL) (Model.evalG cfg.idealGate ψ)‖ ≤
          (kickEpsT P t σ p RL ch (configContext cfg) hw +
            (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖

/-! ## D1 interface to Q20 -/

theorem j5LowerRKT_kicked (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK (q.erase ctx)) (hk : Kicked A q) :
    j5LowerRKT P t k cls A ctx q h = lowerGateK P t A.compiler k 1 cls (q.erase ctx) h := by
  cases q with
  | atom => rfl
  | qft s =>
    change A.choice (siteRole s) = .exact at hk
    rw [j5LowerRKT, hk]
    cases s <;> rfl
  | seq | adj => exact False.elim hk

/-- Q20 charges the whole kicked leaf. The separate driver budget is zero there. -/
theorem pieceBoundT_kicked (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (ch : Role → FourierChoice) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : (ofTreeShaved P t).GateWorkspaceOK (q.erase ctx)) (hk : Kicked ⟨ofTreeShaved P t, ch⟩ q) :
    pieceBoundT P t k cls ⟨ofTreeShaved P t, ch⟩ ctx q h = sf_budgetTq P t k 1 cls (q.erase ctx) h := by
  let A : ArithmeticPolicy := ⟨ofTreeShaved P t, ch⟩
  have hz : q.budget (A.roleBound ctx) = 0 := by
    cases q with
    | atom => rfl
    | qft s =>
      change A.choice (siteRole s) = .exact at hk
      rw [ArithmeticPlan.budget, ArithmeticPolicy.roleBound, hk]
      rfl
    | seq | adj => exact False.elim hk
  unfold pieceBoundT
  rw [j5LowerRKT_kicked _ _ _ _ _ _ _ _ hk, hz, Rat.cast_zero, add_zero]
  rfl

/-- At a kicked leaf D1 can supply a gate-level bound using Q20's ledger. -/
theorem attPieceT_kicked_iff (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (ch : Role → FourierChoice) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : (ofTreeShaved P t).GateWorkspaceOK (q.erase ctx)) (ψ : Model.State)
    (hk : Kicked ⟨ofTreeShaved P t, ch⟩ q) :
    AttPieceT P t k cls ⟨ofTreeShaved P t, ch⟩ ctx q h ψ ↔
      AttBound k (lowerGateK P t (ofTreeShaved P t) k 1 cls (q.erase ctx) h) (q.erase ctx)
        (sf_budgetTq P t k 1 cls (q.erase ctx) h) ψ := by
  unfold AttPieceT
  rw [pieceBoundT_kicked _ _ _ _ _ _ _ _ hk, j5LowerRKT_kicked _ _ _ _ _ _ _ _ hk]

/-! ## D0: combine the leaf estimates on the upstream trajectory -/

theorem pieceBoundT_seq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (a b : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.seq a b).erase ctx)) :
    pieceBoundT P t k cls A ctx (.seq a b) h =
      pieceBoundT P t k cls A ctx a h.1 + pieceBoundT P t k cls A ctx b h.2 := by
  unfold pieceBoundT
  rw [j5LowerRKT, ledgerUnits, epsOf_add, ArithmeticPlan.budget, Rat.cast_add, add_add_add_comm]

theorem pieceBoundT_adj (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (a : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.adj a).erase ctx)) :
    pieceBoundT P t k cls A ctx (.adj a) h = pieceBoundT P t k cls A ctx a h := rfl

theorem planAll_attPieceT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK (q.erase ctx)) (ψ : Model.State)
    (hall : PlanAll ctx A.compiler (AttPieceT P t k cls A ctx) q h ψ) :
    AttPieceT P t k cls A ctx q h ψ := by
  induction q generalizing ψ with
  | atom | qft => exact hall
  | seq a b ia ib =>
    unfold AttPieceT
    rw [pieceBoundT_seq]
    exact attBound_seq (ia h.1 ψ hall.1) (ib h.2 _ hall.2)
  | adj a ia =>
    unfold AttPieceT
    rw [pieceBoundT_adj]
    exact attBound_adj (ia h _ hall)

/-! ## D3: compare first to the upstream core, then to the ideal multiplier -/

private theorem attached_arithmetic_error {σ : KScopes} {p : KParams} {RL : Shor.Reference.ReferenceShorLayout}
    {η : ℝ} (cfg : ModMulConfig η) (hL : KickCoreLayout σ p RL (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg))
    (hcl : AFP12.sf_Cl Model.qs (coreT σ p RL) ψ) :
    ‖att (j5Run σ p RL) (Model.evalG cfg.approxGate ψ) - att (j5Run σ p RL) (Model.evalG cfg.idealGate ψ)‖ ≤
      stepErr 1600 η * ‖ψ‖ := by
  let k := j5Run σ p RL
  have hc : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay) ψ := sf_Cl_mono (fun _ h => Or.inr h) hcl
  obtain ⟨ha, hi⟩ := j5AqftTreeKickSpectator σ p RL cfg hL iso ψ hψ hc
  have hd : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Model.evalG cfg.idealGate ψ)]
    exact CleanClosure.add ha (CleanClosure.smul _ hi)
  have hf : LayoutFits (sf_catForm σ) p k.lay := sf16r2_catForm_fits σ p hL.scopes _ _
  rw [← map_sub]
  refine (sf16r2_Att_norm (qs := Model.qs) _ _ _ hf _ hd).le.trans ?_
  obtain ⟨K, _, hK, he⟩ := arithmetic_error_homogeneous
  have hη := cfg.env.precision.1
  have hstep : stepErr K η ≤ stepErr 1600 η := by
    unfold stepErr
    apply Real.sqrt_le_sqrt
    gcongr
  exact (he η cfg ψ (coreInput_valid cfg hψ)).trans (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))

set_option maxRecDepth 8192 in
/-- The only open node is D1. D2 and Dc are the proved tree theorems. -/
theorem j5AqftTreeK_core_error_of_pieces (h1 : TreePiecesStmt)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) : TreeCoreErrorStmt P t := by
  intro hP σ p RL η cfg ch hL iso fits hw ψ hψ hcl
  let k := j5Run σ p RL
  let ctx := configContext cfg
  let cls := j5Classifier RL
  let A : ArithmeticPolicy := ⟨ofTreeShaved P t, ch⟩
  have hall : PlanAll ctx A.compiler (AttPieceT P t k cls A ctx) (corePlan ctx) hw ψ := by
    have kicked := h1 P t hP σ p RL cfg ch hL iso fits hw ψ hψ hcl
    have driver := j5AqftTreeKickDriverSites P t hP σ p RL cfg ch hL iso fits hw ψ hψ hcl
    refine planAll_mono ?_ _ _ _ (planAll_and _ _ _ kicked driver)
    intro q h φ both
    exact Classical.byCases both.1 both.2
  have upstream := (attPieceT_core_iff P t k cls ch ctx hw ψ).mp
    (planAll_attPieceT P t k cls A ctx (corePlan ctx) hw ψ hall)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (att k (Model.evalG cfg.approxGate ψ)) _).trans
    (add_le_add upstream (attached_arithmetic_error cfg hL iso ψ hψ hcl))

end Hybrid.J5Aqft.KickCert
