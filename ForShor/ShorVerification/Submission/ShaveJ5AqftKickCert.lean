import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKick
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Skel

/-!
# J5 + the approximate-QFT driver + kick forms: the certificate's statements and nodes (lane B, build 19)

The construction is `j5AqftCoreRK P k cls ch ctx hw` (B17a). Its claims compare it, on the catalyst-attached state
`Att ψ` (lane K's `SF16.sf16r2_AttK`), with ForShor's ideal multiplier on `ψ`:

* `J5AqftKickCoreErrorStmt P`: one core, within `kickEps + coreQFTBudget + stepErr 1600 η`. `kickEps` is the rounding
  ledger of the kicked driver core itself (`epsOf` of its ledger-mode circuit), as K's J5 statements;
* `J5AqftKickMeasuredStmt P`, `J5AqftKickCoherentStmt P`: the measured loop and the coherent chain of such cores
  (P-AF21's `J5AqftMeasuredStmt` / `J5AqftCoherentStmt` with the kick forms; the ideal runs on the same attached input).

The layout is lane K's: the run `j5Run σ p RL` and the classifier `j5Classifier RL` on a reference layout `RL`
whose registers are the context's (`KickCoreLayout`).

**Proof route** (the hybrid over the plan's pieces on the *exact* gate trajectory; HANDOVER_B19):
* `AttBound k L G β ψ`: `‖L (Att ψ) − Att (G ψ)‖ ≤ β ‖ψ‖`.
* `PlanAll ctx L Q p h ψ`: `Q` at every piece of the plan `p`, each on the state the *upstream gates* of the plan
  before it produce from `ψ` (as ApproxQFT's `ProviderReady`).
* `AttPiece`: a piece's `AttBound`, within its own ledger plus its role's QFT bound (`pieceBound`).
* **D0** (`Proofs/ShaveJ5AqftKick.lean`, by hand): `PlanAll AttPiece` gives the whole plan's `AttPiece`.
* **D1** `J5AqftKickPiecesStmt`: every kicked piece (an atom, or a site whose role is exact) on the trajectory from a
  core input (lane K's `KTrA` per gate, J5 agreement, the invariants of the steps at piece granularity).
* **D2** `J5AqftKickDriverSitesStmt`: every approximated site (ApproxQFT's provider bound; the catalyst is a spectator).
* **Dc** `J5AqftKickSpectatorStmt`: the upstream core and the ideal multiplier keep the catalyst clean.
* **D3** (`Proofs/ShaveJ5AqftKick.lean`, by hand): `J5AqftKickCoreErrorStmt` from D0, D1, D2, Dc and the arithmetic
  error (`arithmetic_error_homogeneous`).
* **D4** `J5AqftKickRunStmt`: the measured and the coherent claims from D3.
-/

namespace Hybrid
namespace J5Aqft
namespace KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- The catalyst attach map of a run, on the model. -/
noncomputable abbrev att (k : KRun) : Model.qs.State →ₗ[ℂ] Model.qs.State := sf16r2_AttK Model.qs k

/-- `L` transports `G` under the catalyst at `ψ`, within `β`. -/
def AttBound (k : KRun) (L : LowGate) (G : Gate) (β : ℝ) (ψ : Model.State) : Prop :=
  ‖Model.evalLG L (att k ψ) - att k (Model.evalG G ψ)‖ ≤ β * ‖ψ‖

/-- `Q` at every piece of a plan, each on the upstream trajectory's state in front of it. -/
def PlanAll (ctx : ArithmeticContext) (L : PhaseProductLowerer)
    (Q : (p : ArithmeticPlan) → L.GateWorkspaceOK (p.erase ctx) → Model.State → Prop) :
    (p : ArithmeticPlan) → L.GateWorkspaceOK (p.erase ctx) → Model.State → Prop
  | .atom g hg, h, ψ => Q (.atom g hg) h ψ
  | .qft s, h, ψ => Q (.qft s) h ψ
  | .seq a b, h, ψ => PlanAll ctx L Q a h.1 ψ ∧ PlanAll ctx L Q b h.2 (Model.evalG (a.erase ctx) ψ)
  | .adj a, h, ψ => PlanAll ctx L Q a h ((Model.evalG (a.erase ctx)).symm ψ)

/-- A piece the kick forms lower: an atom, or a site whose role is exact. -/
def Kicked (A : ArithmeticPolicy) : ArithmeticPlan → Prop
  | .atom .. => True
  | .qft s => A.choice (siteRole s) = .exact
  | _ => False

/-- A piece's budget: the rounding ledger of its kicked lowering plus its roles' QFT bounds. -/
noncomputable def pieceBound (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (p.erase ctx)) : ℝ :=
  epsOf k.p (ledgerUnits (j5LowerRK P (k.withMode .ledger) cls A ctx p h)) + (p.budget (A.roleBound ctx) : ℝ)

/-- A piece's transport: its kicked driver lowering against its upstream gate, within `pieceBound`. -/
def AttPiece (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (p.erase ctx)) (ψ : Model.State) : Prop :=
  AttBound k (j5LowerRK P k cls A ctx p h) (p.erase ctx) (pieceBound P k cls A ctx p h) ψ

/-- Lane K's J5 kick layout on the context's registers (the hypotheses of K's `sf_core_corrStmt`). -/
structure KickCoreLayout (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (ctx : ArithmeticContext) :
    Prop where
  scopes : ScopesOK σ p
  data : ctx.data = RL.data
  work : ctx.work = RL.work
  scratch : ctx.scratch = RL.scratch
  flag : ctx.flag = RL.flag
  space : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag
  widths : sf_widthsOK RL
  scr : 2 ≤ regSize RL.scratch.active
  ctrl : ctx.ctrl ∈ RL.x.ownedQubits
  sent : layoutTop RL < sentinel

/-- The clean set of a core input: K's core invariant (`sf_S0 ∪ sf_Shost`) and the catalyst. -/
def coreT (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) : Set ℕ :=
  sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ∪ sf16r2_catSet (j5Run σ p RL).lay

/-- The rounding ledger of the kicked driver core. -/
noncomputable def kickEps (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
    (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : ℝ :=
  epsOf p (ledgerUnits (j5AqftCoreRK P ((j5Run σ p RL).withMode .ledger) (j5Classifier RL) ch ctx hw))

/-! ## Nodes -/

/-- **D1 (node).** Every kicked piece of the driver core, on the upstream trajectory of a clean core input, is within
its ledger of its upstream gate under the catalyst. -/
def J5AqftKickPiecesStmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        PlanAll (configContext cfg) (ofPolicyShaved P)
          (fun q h φ => Kicked ⟨ofPolicyShaved P, ch⟩ q →
            AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ (configContext cfg) q h φ)
          (corePlan (configContext cfg)) hw ψ

/-- **D2 (node).** Every approximated site of the driver core, on the same trajectory, is within its ledger and its
role's bound of the exact QFT under the catalyst. -/
def J5AqftKickDriverSitesStmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        PlanAll (configContext cfg) (ofPolicyShaved P)
          (fun q h φ => ¬ Kicked ⟨ofPolicyShaved P, ch⟩ q →
            AttPiece P (j5Run σ p RL) (j5Classifier RL) ⟨ofPolicyShaved P, ch⟩ (configContext cfg) q h φ)
          (corePlan (configContext cfg)) hw ψ

/-- **Dc (node).** The upstream core and the ideal multiplier keep the catalyst clean on a core input. -/
def J5AqftKickSpectatorStmt : Prop :=
  ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η),
    KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
    ∀ ψ : Model.State, ψ ∈ coreInputCode (configContext cfg) →
      AFP12.sf_Cl Model.qs (sf16r2_catSet (j5Run σ p RL).lay) ψ →
      AFP12.sf_Cl Model.qs (sf16r2_catSet (j5Run σ p RL).lay) (Model.evalG cfg.approxGate ψ) ∧
        AFP12.sf_Cl Model.qs (sf16r2_catSet (j5Run σ p RL).lay) (Model.evalG cfg.idealGate ψ)

/-! ## Claims -/

/-- **Statement (D3, one core).** -/
def J5AqftKickCoreErrorStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (cfg : ModMulConfig η)
      (ch : Role → FourierChoice),
      KickCoreLayout σ p RL (configContext cfg) → FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate),
      ∀ ψ ∈ coreInputCode (configContext cfg), AFP12.sf_Cl Model.qs (coreT σ p RL) ψ →
        ‖Model.evalLG (j5AqftCoreRK P (j5Run σ p RL) (j5Classifier RL) ch (configContext cfg) hw)
              (att (j5Run σ p RL) ψ) - att (j5Run σ p RL) (Model.evalG cfg.idealGate ψ)‖ ≤
          (kickEps P σ p RL ch (configContext cfg) hw +
            (coreQFTBudget ⟨ofPolicyShaved P, ch⟩ (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖

/-- **Statement (D4, measured).** P-AF21's measured loop with the kicked driver cores, from the attached input. -/
def J5AqftKickMeasuredStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
      (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop),
      1 < N → N ≤ ASize data → Nat.Coprime a N → c ∉ data.qubits →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x)) →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat data v x)) →
      (∀ x, Pb x → ∀ q ∈ coreT σ p RL, RegEncoding.bit q x = false) →
      ∀ (ψ₀ : Model.qs.State), InRangeOn c data N Pb ψ₀ → ‖ψ₀‖ = 1 →
      ∀ {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (ch : Role → FourierChoice),
        (∀ j, KickCoreLayout σ p RL (configContext (cfgOf j))) →
        (∀ j, FullControlIsolated (configContext (cfgOf j))) →
        (∀ j s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (configContext (cfgOf j)) s)) →
        ∀ (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf j)).coreGate),
        (∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
          (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c) →
        (∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) →
        ∑ w : List.Vector Bool m,
            |recordProb ((lowRounds (fun j => j5AqftCoreRK P (j5Run σ p RL) (j5Classifier RL) ch
                  (configContext (cfgOf j)) (hw j)) c m).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1
              - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1|
          ≤ 2 * ∑ j ∈ Finset.range m,
              (kickEps P σ p RL ch (configContext (cfgOf j)) (hw j) +
                (coreQFTBudget ⟨ofPolicyShaved P, ch⟩ (configContext (cfgOf j)) : ℝ) + stepErr 1600 η)

/-- **Statement (D4, coherent).** P-AF21's coherent chain with the kicked driver cores, on the attached input. -/
def J5AqftKickCoherentStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (S : Submodule ℂ Model.State)
      (cfgOf : ℕ → ℕ → ModMulConfig η) (ch : Role → FourierChoice),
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
        ‖evalLowCLM (lowSteps (fun e c => j5AqftCoreRK P (j5Run σ p RL) (j5Classifier RL) ch
              (configContext (cfgOf e c)) (hw e c)) e ctrls) (att (j5Run σ p RL) ψ)
            - evalHighCLM (highSteps I e ctrls) (att (j5Run σ p RL) ψ)‖
          ≤ (∑ i ∈ Finset.range ctrls.length,
              (kickEps P σ p RL ch (configContext (cfgOf (e + i) (ctrls.getD i 0))) (hw (e + i) (ctrls.getD i 0)) +
                (coreQFTBudget ⟨ofPolicyShaved P, ch⟩ (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ) +
                stepErr 1600 η)) * ‖ψ‖

/-- **Statement (D4).** The measured and the coherent claims from the core claim. -/
def J5AqftKickRunStmt : Prop :=
  ∀ P : ShorLoweringPolicy, J5AqftKickCoreErrorStmt P → J5AqftKickMeasuredStmt P ∧ J5AqftKickCoherentStmt P

end KickCert
end J5Aqft
end Hybrid
