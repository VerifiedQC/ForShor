import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandMerge
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKick

/-! Transfer the exact DL19 kick certificate interfaces to the banded driver.
Only the arithmetic roles change. The coherent claim concerns the multiplier chain. -/

set_option autoImplicit false

namespace Hybrid.J5Aqft.BandMerge

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards PhaseProductLowerer Hybrid.J5Aqft.KickCert

noncomputable def kickEpsB (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext)
    (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : ℝ :=
  epsOf p (ledgerUnits (j5AqftCoreRKB P ((j5Run σ p RL).withMode .ledger) (j5Classifier RL) ch cuts ctx hw))

theorem kickEpsB_eq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (RL : Reference.ReferenceShorLayout) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext)
    (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    kickEpsB P σ p RL ch cuts ctx hw = kickEps P σ p RL (merged ch cuts) ctx hw :=
  congrArg (epsOf p) (kicked_core P ((j5Run σ p RL).withMode .ledger) (j5Classifier RL) ch cuts ctx hw).ledger

def combinedBudget (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext) : ℚ :=
  coreQFTBudget ⟨ofPolicyShaved P, ch⟩ ctx + bandBudget ch cuts ctx

theorem combinedBudget_eq (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (cuts : Cuts)
    (ctx : ArithmeticContext) : combinedBudget P ch cuts ctx =
      coreQFTBudget ⟨ofPolicyShaved P, merged ch cuts⟩ ctx := (budget_eq _ _ _ _).symm

theorem plain_error (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (ch : Role → FourierChoice) (cuts : Cuts) (hc : PositiveCuts cuts)
    (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s))
    (hw : (ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate) :
    ∀ ψ ∈ coreInputCode (configContext cfg),
      ‖Model.evalLG (j5AqftCoreRB P ch cuts (configContext cfg) hw) ψ - Model.evalG cfg.idealGate ψ‖ ≤
        ((combinedBudget P ch cuts (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖ := by
  rw [(plain_core P ch cuts _ hw).eval, combinedBudget_eq]
  exact j5AqftR_core_error P hP cfg (merged ch cuts) iso (merged_fits _ rfl _ _ hc _ hw fits) hw

def BandCoreErrorStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice) (cuts : Cuts), PositiveCuts cuts →
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate),
      ∀ ψ ∈ coreInputCode (configContext cfg), AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        ‖Model.evalLG (j5AqftCoreRKB P (j5Run σ p RL) (j5Classifier RL) ch cuts (configContext cfg) hw)
              (att (j5Run σ p RL) ψ) - att (j5Run σ p RL) (Model.evalG cfg.idealGate ψ)‖ ≤
          (kickEpsB P σ p RL ch cuts (configContext cfg) hw +
            (combinedBudget P ch cuts (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖

def BandMeasuredStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
      (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop),
      1 < N → N ≤ ASize data → Nat.Coprime a N → c ∉ data.qubits →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x)) →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat data v x)) →
      (∀ x, Pb x → ∀ q ∈ coreT σ p RL, RegEncoding.bit q x = false) →
      ∀ (ψ₀ : Model.qs.State), InRangeOn c data N Pb ψ₀ → ‖ψ₀‖ = 1 →
      ∀ {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (ch : Role → FourierChoice) (cuts : Cuts), PositiveCuts cuts →
        (∀ j, KickCoreLayout σ p RL (configContext (cfgOf j))) →
        (∀ j, FullControlIsolated (configContext (cfgOf j))) →
        (∀ j s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext (cfgOf j)) s)) →
        ∀ (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf j)).coreGate),
        (∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
          (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c) →
        (∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) →
        ∑ w : List.Vector Bool m,
            |recordProb ((lowRounds (fun j => j5AqftCoreRKB P (j5Run σ p RL) (j5Classifier RL) ch cuts
                  (configContext (cfgOf j)) (hw j)) c m).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1
              - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1|
          ≤ 2 * ∑ j ∈ Finset.range m,
              (kickEpsB P σ p RL ch cuts (configContext (cfgOf j)) (hw j) +
                (combinedBudget P ch cuts (configContext (cfgOf j)) : ℝ) + stepErr 1600 η)

def BandCoherentStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (S : Submodule ℂ Model.State)
      (cfgOf : ℕ → ℕ → ModMulConfig η) (ch : Role → FourierChoice) (cuts : Cuts), PositiveCuts cuts →
      (∀ e c, KickCoreLayout σ p RL (configContext (cfgOf e c))) →
      (∀ e c, FullControlIsolated (configContext (cfgOf e c))) →
      (∀ e c s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext (cfgOf e c)) s)) →
      ∀ (hw : ∀ e c, (ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf e c)).coreGate)
        (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i)) →
      (∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i)))) →
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) →
      (∀ ψ ∈ S, AFP12.sf_Cl Model.qs (coreT σ p RL) ψ) →
      ∀ ψ ∈ S,
        ‖evalLowCLM (lowSteps (fun e c => j5AqftCoreRKB P (j5Run σ p RL) (j5Classifier RL) ch cuts
              (configContext (cfgOf e c)) (hw e c)) e ctrls) (att (j5Run σ p RL) ψ)
            - evalHighCLM (highSteps I e ctrls) (att (j5Run σ p RL) ψ)‖
          ≤ (∑ i ∈ Finset.range ctrls.length,
              (kickEpsB P σ p RL ch cuts (configContext (cfgOf (e + i) (ctrls.getD i 0))) (hw (e + i) (ctrls.getD i 0)) +
                (combinedBudget P ch cuts (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ) +
                stepErr 1600 η)) * ‖ψ‖

set_option maxRecDepth 8192 in
theorem core_of_kick {P : ShorLoweringPolicy} (base : J5AqftKickCoreErrorStmt P) : BandCoreErrorStmt P := by
  intro hP σ p RL η cfg ch cuts hc hL iso fits hw ψ hψ hcl
  rw [(kicked_core P _ _ ch cuts _ hw).eval, kickEpsB_eq, combinedBudget_eq]
  exact base hP σ p RL cfg (merged ch cuts) hL iso (merged_fits _ rfl _ _ hc _ hw fits) hw ψ hψ hcl

set_option maxRecDepth 8192 in
theorem measured_of_kick {P : ShorLoweringPolicy} (base : J5AqftKickMeasuredStmt P) : BandMeasuredStmt P := by
  intro hP σ p RL a N m data c Pb hN hd ha hctrl hPc hPd hT ψ hin hn η cfg ch cuts hc hL iso fits hw hcfg hz
  let U := fun j => j5AqftCoreRK P (j5Run σ p RL) (j5Classifier RL) (merged ch cuts) (configContext (cfg j)) (hw j)
  rw [j5R_lowRounds_eval _ U (fun j => (kicked_core P _ _ ch cuts _ (hw j)).eval)]
  simp only [kickEpsB_eq, combinedBudget_eq]
  exact base hP σ p RL a N m data c Pb hN hd ha hctrl hPc hPd hT ψ hin hn cfg (merged ch cuts) hL iso
    (fun j => merged_fits _ rfl _ _ hc _ (hw j) (fits j)) hw hcfg hz

set_option maxRecDepth 8192 in
theorem coherent_of_kick {P : ShorLoweringPolicy} (base : J5AqftKickCoherentStmt P) : BandCoherentStmt P := by
  intro hP σ p RL η S cfg ch cuts hc hL iso fits hw I ctrls e he hv hI hT ψ hψ
  let A := fun i q => j5AqftCoreRKB P (j5Run σ p RL) (j5Classifier RL) ch cuts (configContext (cfg i q)) (hw i q)
  let B := fun i q => j5AqftCoreRK P (j5Run σ p RL) (j5Classifier RL) (merged ch cuts)
    (configContext (cfg i q)) (hw i q)
  have eq := j5R_lowSteps_evalLG A B (fun i q => (kicked_core P _ _ ch cuts _ (hw i q)).eval) e ctrls
  have el : evalLowCLM (lowSteps A e ctrls) = evalLowCLM (lowSteps B e ctrls) := by
    ext φ : 1
    exact DFunLike.congr_fun eq φ
  rw [el]
  simp only [kickEpsB_eq, combinedBudget_eq]
  exact base hP σ p RL S cfg (merged ch cuts) hL iso (fun i q => merged_fits _ rfl _ _ hc _ (hw i q) (fits i q))
    hw I ctrls e he hv hI hT ψ hψ

/-- PP-19bk's actual driver; the only band is the work family. -/
def pilot : Role → FourierChoice := Shor.AFSym.Driver.roleChoice { scratch := .directCT 40 }

theorem pilot_merge (cut : ℕ) : merged pilot [("work", cut)] =
    Shor.AFSym.Driver.roleChoice { work := .arithmeticCT cut, scratch := .directCT 40 } := by
  funext r
  cases r <;> rfl

/-- In particular this is an equality of gates in gadget and ledger modes, with
no state, workspace-cleanliness, or kick-scope assumptions. -/
theorem pilot_gates (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (cut : ℕ)
    (ctx : ArithmeticContext) (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    j5AqftCoreRKB P k cls pilot [("work", cut)] ctx hw =
      j5AqftCoreRK P k cls (Shor.AFSym.Driver.roleChoice { work := .arithmeticCT cut, scratch := .directCT 40 }) ctx hw := by
  rw [← pilot_merge]
  exact (kicked_core P k cls pilot [("work", cut)] ctx hw).gates (fun h => by cases h)

theorem pilot_budget (P : ShorLoweringPolicy) (ctx : ArithmeticContext) (cut : ℕ) :
    combinedBudget P pilot [("work", cut)] ctx =
      2 * ctBound ctx.work.width cut + 4 * ctBound ctx.scratch.width 40 := by
  rw [combinedBudget_eq, pilot_merge]
  change 2 * ctBound ctx.work.width cut + 2 * 0 + 4 * ctBound ctx.scratch.width 40 = _
  rw [mul_zero, add_zero]

/-- Every round has the layout's work width. Sum its two band calls before
applying `cutFor`; the resulting allowance occurs once inside the D4 factor 2. -/
theorem pilot_sum {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout}
    {η : ℝ} (cfg : ℕ → ModMulConfig η) (hL : ∀ j, KickCoreLayout σ p RL (configContext (cfg j)))
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (configContext (cfg j)).coreGate) (m cut : ℕ) :
    (∑ j ∈ Finset.range m, (kickEpsB P σ p RL pilot [("work", cut)] (configContext (cfg j)) (hw j) +
      (combinedBudget P pilot [("work", cut)] (configContext (cfg j)) : ℝ) + stepErr 1600 η)) =
    (∑ j ∈ Finset.range m, (kickEpsB P σ p RL pilot [("work", cut)] (configContext (cfg j)) (hw j) +
      (coreQFTBudget ⟨ofPolicyShaved P, pilot⟩ (configContext (cfg j)) : ℝ) + stepErr 1600 η)) +
      (QftBand.familyBound [(RL.work.width, 2 * m)] cut : ℝ) := by
  have hb (j : ℕ) : (combinedBudget P pilot [("work", cut)] (configContext (cfg j)) : ℝ) =
      (coreQFTBudget ⟨ofPolicyShaved P, pilot⟩ (configContext (cfg j)) : ℝ) +
        (2 * ctBound RL.work.width cut : ℚ) := by
    rw [combinedBudget, Rat.cast_add]
    congr 1
    have he : bandBudget pilot [("work", cut)] (configContext (cfg j)) =
        2 * ctBound (configContext (cfg j)).work.width cut + 2 * 0 + 4 * 0 := rfl
    rw [he, (hL j).work, mul_zero, mul_zero, add_zero, add_zero]
  simp only [hb, ← add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, QftBand.familyBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

set_option maxRecDepth 8192 in
/-- PP-19bk with a resolved work cut (`cutFor_sound` or `work35`). The left side is the actual `RKB` run;
the right side contains the actual banded ledger, original driver and a single
family allowance. No assumption about the unbanded kick census is needed. -/
theorem pilot_measured {P : ShorLoweringPolicy} (base : J5AqftKickMeasuredStmt P) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop)
    (hN : 1 < N) (hd : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPd : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (hT : ∀ x, Pb x → ∀ q ∈ coreT σ p RL, RegEncoding.bit q x = false)
    (ψ₀ : Model.qs.State) (hin : InRangeOn c data N Pb ψ₀) (hn : ‖ψ₀‖ = 1)
    {η : ℝ} (cfg : ℕ → ModMulConfig η)
    (hL : ∀ j, KickCoreLayout σ p RL (configContext (cfg j)))
    (iso : ∀ j, FullControlIsolated (configContext (cfg j)))
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (configContext (cfg j)).coreGate)
    (hcfg : ∀ j < m, (cfg j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfg j).env.N = N ∧
      (cfg j).env.data.active = data ∧ (cfg j).ctrl = c)
    (hz : ∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfg j)) x)
    (ε : ℚ) (cut : ℕ) (hcut : 0 < cut ∧ QftBand.familyBound [(RL.work.width, 2 * m)] cut ≤ ε) :
    ∑ w : List.Vector Bool m,
      |recordProb ((lowRounds (fun j => j5AqftCoreRKB P (j5Run σ p RL) (j5Classifier RL) pilot [("work", cut)]
            (configContext (cfg j)) (hw j)) c m).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1
        - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1| ≤
      2 * ((∑ j ∈ Finset.range m,
        (kickEpsB P σ p RL pilot [("work", cut)] (configContext (cfg j)) (hw j) +
          (coreQFTBudget ⟨ofPolicyShaved P, pilot⟩ (configContext (cfg j)) : ℝ) + stepErr 1600 η)) + (ε : ℝ)) := by
  obtain ⟨hpos, hbound⟩ := hcut
  have hp : PositiveCuts [("work", cut)] := by
    intro r t ht
    cases r <;> simp [roleFamily, List.lookup] at ht
    exact ht ▸ hpos
  have fits : ∀ j s, (pilot (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext (cfg j)) s) := by
    intro j s
    cases s <;> first | exact ⟨trivial, trivial⟩ | exact ⟨(by decide : 0 < 40), trivial⟩
  have h := measured_of_kick base hP σ p RL a N m data c Pb hN hd ha hc hPc hPd hT ψ₀ hin hn
    cfg pilot [("work", cut)] hp hL iso fits hw hcfg hz
  rw [pilot_sum cfg hL hw m cut] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (by exact_mod_cast hbound) _) (by norm_num))

end Hybrid.J5Aqft.BandMerge
