import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickSites

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- Charge the tree circuit's own ledger plus the budget of its tagged QFT sites. -/
noncomputable def pieceBoundT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK (q.erase ctx)) : ℝ :=
  epsOf k.p (ledgerUnits (j5LowerRKT P t (k.withMode .ledger) cls A ctx q h)) +
    (q.budget (A.roleBound ctx) : ℝ)

def AttPieceT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (A : ArithmeticPolicy) (ctx : ArithmeticContext) (q : ArithmeticPlan)
    (h : A.compiler.GateWorkspaceOK (q.erase ctx)) (ψ : Model.State) : Prop :=
  AttBound k (j5LowerRKT P t k cls A ctx q h) (q.erase ctx) (pieceBoundT P t k cls A ctx q h) ψ

/-- The full-plan instance uses B20's named tree core in both modes. -/
theorem attPieceT_core_iff (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) (ψ : Model.State) :
    AttPieceT P t k cls ⟨ofTreeShaved P t, ch⟩ ctx (corePlan ctx) hw ψ ↔
      AttBound k (j5AqftTreeCoreRK P t k cls ch ctx hw) ctx.coreGate
        (epsOf k.p (ledgerUnits (j5AqftTreeCoreRK P t (k.withMode .ledger) cls ch ctx hw)) +
          (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ ctx : ℝ)) ψ := by
  unfold AttPieceT pieceBoundT
  rw [corePlan_budget]
  rfl

/-- D2 for the tree board, on the exact trajectory of the original core. -/
def J5AqftTreeKickDriverSitesStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofTreeShaved P t).GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        PlanAll (configContext cfg) (ofTreeShaved P t)
          (fun q h φ => ¬ Kicked ⟨ofTreeShaved P t, ch⟩ q →
            AttPieceT P t (j5Run σ p RL) (j5Classifier RL) ⟨ofTreeShaved P t, ch⟩ (configContext cfg) q h φ)
          (corePlan (configContext cfg)) hw ψ

/-- Dc concerns the two upstream gates. Neither gate nor the catalyst layout depends on the compiler. -/
def J5AqftTreeKickSpectatorStmt : Prop := J5AqftKickSpectatorStmt

theorem j5AqftTreeKickSpectator : J5AqftTreeKickSpectatorStmt := j5AqftKickSpectator

/-- Only the kick selector changes here. Both sides use the very same `A.compiler`,
including when the provider emits an arithmetic table through the tree. -/
theorem j5LowerRKT_driver_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site)
    (hw : A.compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx))
    (hne : A.choice (siteRole s) ≠ .exact) :
    j5LowerRKT P t k cls A ctx (.qft s) hw = j5LowerRK P k cls A ctx (.qft s) hw := by
  rw [driver_site_lower _ _ _ _ _ _ _ hne, j5LowerRKT]
  cases h : A.choice (siteRole s) with
  | exact => exact (hne h).elim
  | classic | directCT | arithmeticCT => rfl

private theorem tree_driver_piece (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site)
    (hw : A.compiler.GateWorkspaceOK ((ArithmeticPlan.qft s).erase ctx)) (ψ : Model.State)
    (hne : A.choice (siteRole s) ≠ .exact) :
    AttPiece P k cls A ctx (.qft s) hw ψ → AttPieceT P t k cls A ctx (.qft s) hw ψ := by
  unfold AttPieceT pieceBoundT
  rw [j5LowerRKT_driver_eq P t k cls A ctx s hw hne,
      j5LowerRKT_driver_eq P t (k.withMode .ledger) cls A ctx s hw hne]
  exact id

set_option maxRecDepth 8192 in
theorem j5AqftTreeKickDriverSites : J5AqftTreeKickDriverSitesStmt := by
  intro P t hP σ p RL η cfg ch hL _ fits hw ψ hψ hcl
  let A : ArithmeticPolicy := ⟨ofTreeShaved P t, ch⟩
  let ctx := configContext cfg
  let k := j5Run σ p RL
  let cls := j5Classifier RL
  exact driverSites_of_facts A (ofTreeShavedFacts P t) hP ctx hL fits
    (AttPieceT P t k cls A ctx) (tree_driver_piece P t k cls A ctx) hw ψ hψ hcl

end Hybrid.J5Aqft.KickCert
