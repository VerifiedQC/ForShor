import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandMerge
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCore

/-!
# B20fit's tree J5 driver with kicks and banded arithmetic families

Only the non-kicked leaves can change in this comparison. At atoms and exact
unbanded QFTs the two circuits use the same tree `t`, including in ledger mode.
The first scratch transform may differ by a zero-deallocation, so gate syntax
equality requires `SameRelease`, whereas evaluation and ledger equality do not.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft.BandMerge

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards PhaseProductLowerer Hybrid.J5Aqft.KickCert

/-- Bind the actual tree recursion, not `j5LowerRKB` with a substituted compiler. -/
theorem tree_kicked_plan (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (ch : Role → FourierChoice) (cuts : Cuts)
    (ctx : ArithmeticContext) (q : ArithmeticPlan) (h : L.GateWorkspaceOK (q.erase ctx)) :
    Agreement (SameRelease ch cuts) (j5LowerRKBT P t k cls ⟨L, ch⟩ cuts ctx q h)
      (j5LowerRKT P t k cls ⟨L, merged ch cuts⟩ ctx q h) := by
  induction q with
  | atom => exact Agreement.refl _ _
  | seq a b ia ib => exact (ia h.1).seq (ib h.2)
  | adj a ia => exact (ia h).adj
  | qft s =>
    have site := kicked_plan P k cls L hN ch cuts ctx (.qft s) h
    dsimp only [j5LowerRKBT, j5LowerRKT, merged]
    cases he : ch (siteRole s) with
    | exact =>
      cases hc : cuts.lookup (roleFamily (siteRole s)) with
      | none => exact Agreement.refl _ _
      | some c =>
        -- At a banded leaf both calls are unkicked and use L's own middle.
        simp only [j5LowerRKB, j5LowerRK, merged, he, hc] at site
        exact site
    | classic | directCT | arithmeticCT => exact Agreement.refl _ _

theorem tree_kicked_core (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    Agreement (SameRelease ch cuts) (j5AqftTreeCoreRKB P t k cls ch cuts ctx hw)
      (j5AqftTreeCoreRK P t k cls (merged ch cuts) ctx hw) :=
  tree_kicked_plan P t k cls (ofTreeShaved P t) rfl ch cuts ctx (corePlan ctx) hw

/-- A work-only band preserves the exact syntax at every tree and every run mode. -/
theorem tree_work_gates (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (cut : ℕ) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    j5AqftTreeCoreRKB P t k cls ch [("work", cut)] ctx hw =
      j5AqftTreeCoreRK P t k cls (merged ch [("work", cut)]) ctx hw :=
  (tree_kicked_core P t k cls ch [("work", cut)] ctx hw).gates (fun _ => rfl)

set_option maxRecDepth 8192 in
/-- Counterexample to dropping the syntax condition, on B20fit's actual core. -/
theorem tree_scratch_ne (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (he : ch .scratch = .exact) (cut : ℕ) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    j5AqftTreeCoreRKB P t k cls ch [("scratch", cut)] ctx hw ≠
      j5AqftTreeCoreRK P t k cls (merged ch [("scratch", cut)]) ctx hw := by
  intro e
  have e2345 := (LowGate.seq.inj e).2
  have e345 := (LowGate.seq.inj e2345).2
  have e45 := (LowGate.seq.inj e345).2
  have e4 := (LowGate.seq.inj e45).1
  have entry := (LowGate.seq.inj (LowGate.seq.inj e4).1).1
  have hne := scratch_site_ne P k cls (ofTreeShaved P t) rfl ch he cut ctx hw.2.2.2.1.1.1
  dsimp only [j5LowerRKB, j5LowerRK, merged, siteRole, roleFamily] at hne
  dsimp only [j5LowerRKBT, j5LowerRKT, merged, siteRole, roleFamily] at entry
  rw [he] at entry hne
  exact hne entry

noncomputable def kickEpsTB (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (rl : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : ℝ :=
  epsOf p (ledgerUnits (j5AqftTreeCoreRKB P t ((j5Run σ p rl).withMode .ledger)
    (j5Classifier rl) ch cuts ctx hw))

theorem kickEpsTB_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (rl : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext)
    (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    kickEpsTB P t σ p rl ch cuts ctx hw = kickEpsT P t σ p rl (merged ch cuts) ctx hw :=
  congrArg (epsOf p) (tree_kicked_core P t ((j5Run σ p rl).withMode .ledger) (j5Classifier rl) ch cuts ctx hw).ledger

set_option maxRecDepth 8192 in
/-- Transfer the tree estimate. `bandBudget` only covers roles the original driver
left exact. Charge it once, with the actual banded circuit's rounding ledger. -/
theorem tree_band_error {P : ShorLoweringPolicy} {t : ShorLoweringTree} (base : TreeCoreErrorStmt P t)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (rl : Reference.ReferenceShorLayout)
    {η : ℝ} (cfg : ModMulConfig η) (ch : Role → FourierChoice) (cuts : Cuts) (hc : PositiveCuts cuts)
    (hL : KickCoreLayout σ p rl (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext cfg) s))
    (hw : (ofTreeShaved P t).GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State)
    (hψ : ψ ∈ coreInputCode (configContext cfg)) (hcl : AFP12.sf_Cl Model.qs (coreT σ p rl) ψ) :
    let ctx := configContext cfg
    let k := j5Run σ p rl
    ‖Model.evalLG (j5AqftTreeCoreRKB P t k (j5Classifier rl) ch cuts ctx hw) (att k ψ) -
        att k (Model.evalG cfg.idealGate ψ)‖ ≤
      (kickEpsTB P t σ p rl ch cuts ctx hw +
        ((coreQFTBudget ⟨ofTreeShaved P t, ch⟩ ctx + bandBudget ch cuts ctx : ℚ) : ℝ) + stepErr 1600 η) * ‖ψ‖ := by
  dsimp only
  rw [(tree_kicked_core P t _ _ ch cuts _ hw).eval, kickEpsTB_eq, ← budget_eq]
  exact base hP σ p rl cfg (merged ch cuts) hL iso (merged_fits _ rfl _ _ hc _ hw fits) hw ψ hψ hcl

/-- Whole measured loop equality on every state, with no restrictions on the
driver's scratch role. Choosing ledger mode also gives the loop ledger identity. -/
theorem tree_band_rounds (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ℕ → ArithmeticContext)
    (hw : ∀ j, (ofTreeShaved P t).GateWorkspaceOK (ctx j).coreGate) (c m : ℕ) :
    let U := fun j => j5AqftTreeCoreRKB P t k cls ch cuts (ctx j) (hw j)
    let V := fun j => j5AqftTreeCoreRK P t k cls (merged ch cuts) (ctx j) (hw j)
    (∀ ψ : MState Model.qs, (lowRounds U c m).eval ψ = (lowRounds V c m).eval ψ) ∧
      ledgerUnitsM (lowRounds U c m) = ledgerUnitsM (lowRounds V c m) := by
  intro U V
  have h (j : ℕ) := tree_kicked_core P t k cls ch cuts (ctx j) (hw j)
  refine ⟨j5R_lowRounds_eval U V (fun j => (h j).eval) c m, ?_⟩
  rw [AF.SF16.sf17_ledger_rounds, AF.SF16.sf17_ledger_rounds]
  exact Finset.sum_congr rfl fun j _ => (h j).ledger

/-- Only the multiplication chain. An exponent band has its own site and budget. -/
theorem tree_band_steps (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ℕ → ℕ → ArithmeticContext)
    (hw : ∀ e q, (ofTreeShaved P t).GateWorkspaceOK (ctx e q).coreGate) (e : ℕ) (qs : List ℕ) :
    let U := fun i q => j5AqftTreeCoreRKB P t k cls ch cuts (ctx i q) (hw i q)
    let V := fun i q => j5AqftTreeCoreRK P t k cls (merged ch cuts) (ctx i q) (hw i q)
    Agreement (SameRelease ch cuts) (lowSteps U e qs) (lowSteps V e qs) := by
  intro U V
  induction qs generalizing e with
  | nil => exact Agreement.refl _ _
  | cons q qs ih => exact (tree_kicked_core P t k cls ch cuts (ctx e q) (hw e q)).seq (ih (e + 1))

end Hybrid.J5Aqft.BandMerge
