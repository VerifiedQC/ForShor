import AqftArithPeak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed

/-!
# The J5 core with the approximate-QFT driver's transforms (statements; package P-AF21)

`.grow` offers the approximate-QFT driver on the scratch comparator as ApproxQFT's `buildCore ⟨compiler, roles⟩ ctx`:
the reference core's tagged plan `corePlan ctx` lowered with each Fourier site realised by its role's choice
(`exact`, `classic m`, `directCT t`, `arithmeticCT t`) and every other atom lowered by the compiler. Its certificates
(`core_total_error_1600`, `aqftMeasured_dist`, `aqftCoherent_dist`, `AqftPeak.aqftCore_fact`) are generic in the
compiler.

The `.shave` full board prints **J5**: every `PhaseProdUsing` / `CPhaseProdUsing` macro of the order-finding gate
replaced by its unsigned square+strip site (`AF.fullBoardAF 1`), lowered through `ofPolicyShaved P` (12,893 coherent,
8,799 semiclassical). **The J5 core with the driver** (owner ruling 2026-12-11: printed = priced = certified) is the same
tagged plan with every atom passed through `AF.fullBoardAF 1` before lowering:

* `j5Erase ctx p`: the plan's gate with each atom's macros replaced by J5 sites (QFT sites kept);
* `j5Lower A ctx p hw`: `ArithmeticPlan.lower` with each atom lowered as `A.compiler.lowerGate (fullBoardAF 1 g)`;
* `j5AqftCore A ctx hw := j5Lower A ctx (corePlan ctx) _` (the workspace witness transferred by `j5Erase_wsOK`, proved
  here: `fullBoardAF` keeps the zero-need lowerer's workspace);
* `j5Core L ctx hw := L.lowerGate (fullBoardAF 1 ctx.coreGate) _`: the J5 round core.

Statements (P-AF21):
* `J5EraseStmt`: `j5Erase ctx (corePlan ctx) = fullBoardAF 1 ctx.coreGate` (the macro rewriting does not cross the plan's
  atom/site boundaries);
* `J5AqftBaselineStmt P`: at the all-exact driver the J5 driver core **is** the J5 core;
* `J5AqftCoreErrorStmt P`: on the core input code the J5 driver core is within `coreQFTBudget + stepErr 1600 η` of
  ForShor's ideal multiplier (grow's `core_total_error_1600` grade);
* `J5AqftPeakStmt P`: from every `MulSpace` live set the J5 driver core returns to it and peaks no higher than the J5 core.
  **False as stated** (P-AF21 run 1, `j5Aqft_peak_false`): with a non-exact scratch role the Step-3 scratch unit
  `allocBits ctx.scratch 1` stays live after `j5AqftCore` (the J5 strip site has no `zeroDealloc`; `.grow`'s macro
  `PhaseProdUsing` and the exact QFT's workspace walk released it). True with an exact scratch
  (`j5Aqft_peak_scratchExact`);
* `J5AqftMeasuredStmt P`, `J5AqftCoherentStmt P`: grow's `aqftMeasured_dist` / `aqftCoherent_dist` with the J5 driver
  cores.

**The repaired driver core** `j5AqftCoreR` (lane B, after P-AF21 run 1): `j5Lower` with the release
`zeroDealloc ctx.scratch 1` in front of the first Step-4 site (`step4ComputeEnter`, right after Step 3, which returns the
unit clean) when the scratch role is not exact (`scratchRelease`). It evaluates as `j5AqftCore` (`zeroDealloc` is the
identity), equals it with an exact scratch, so `thm:erase`–`thm:coherent` carry over (`Proofs/ShaveJ5Aqft.lean`).
`J5AqftPeakRStmt P` is `thm:peak` for it (package P-AF21p). The J5 printed circuit `j5Core` is unchanged.
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount

/-- The plan's gate with every atom's macro sites replaced by J5 square+strip sites. -/
def j5Erase (ctx : ArithmeticContext) : ArithmeticPlan → Gate
  | .atom g _ => AF.fullBoardAF 1 g
  | .qft s => .QFT (siteRegister ctx s)
  | .seq a b => .seq (j5Erase ctx a) (j5Erase ctx b)
  | .adj a => .adj (j5Erase ctx a)

/-- `ArithmeticPlan.lower` with each atom lowered through its J5 sites. -/
def j5Lower (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (j5Erase ctx p) → LowGate
  | .atom g _, h => A.compiler.lowerGate (AF.fullBoardAF 1 g) h
  | .qft s, h => (A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) h
  | .seq a b, h => .seq (j5Lower A ctx a h.1) (j5Lower A ctx b h.2)
  | .adj a, h => .adj (j5Lower A ctx a h)

/-- `fullBoardAF` keeps a zero-need lowerer's workspace, atom by atom (proved). -/
theorem j5Erase_wsOK (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (ctx : ArithmeticContext) :
    ∀ p : ArithmeticPlan, L.GateWorkspaceOK (p.erase ctx) → L.GateWorkspaceOK (j5Erase ctx p)
  | .atom g _, h => AF.fullBoardAF_wsOK L hN 1 g h
  | .qft _, h => h
  | .seq a b, h => ⟨j5Erase_wsOK L hN ctx a h.1, j5Erase_wsOK L hN ctx b h.2⟩
  | .adj a, h => j5Erase_wsOK L hN ctx a h

/-- The J5 driver core of `P` with roles `ch` (`A = ⟨ofPolicyShaved P, ch⟩`). -/
def j5AqftCore (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5Lower ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx (corePlan ctx)
    (j5Erase_wsOK _ rfl ctx (corePlan ctx) hw)

/-- The J5 round core (no driver). -/
def j5Core (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  (PhaseProductLowerer.ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 ctx.coreGate) (AF.fullBoardAF_wsOK _ rfl 1 _ hw)

/-- **Statement (`thm:erase`).** -/
def J5EraseStmt : Prop :=
  ∀ ctx : ArithmeticContext, j5Erase ctx (corePlan ctx) = AF.fullBoardAF 1 ctx.coreGate

/-- **Statement (`thm:baseline`).** At the all-exact driver the J5 driver core is the J5 core. -/
def J5AqftBaselineStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate),
    j5AqftCore P (fun _ => .exact) ctx hw = j5Core P ctx hw

/-- **Statement (`thm:core`).** The J5 driver core is within grow's driver grade of ForShor's ideal multiplier. -/
def J5AqftCoreErrorStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ {η : ℝ} (cfg : ModMulConfig η) (ch : Role → FourierChoice),
      FullControlIsolated (configContext cfg) →
      (∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (configContext cfg) s)) →
      ∀ (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate),
      ∀ ψ ∈ coreInputCode (configContext cfg),
        ‖Model.evalLG (j5AqftCore P ch (configContext cfg) hw) ψ - Model.evalG cfg.idealGate ψ‖ ≤
          ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖

/-- **Statement (`thm:peak`).** From every `MulSpace` live set the J5 driver core returns to it and peaks no higher
than the J5 core (forward walk, ForShor's model; every role choice except `arithmeticCT` on `scratch`, as at `.grow`). -/
def J5AqftPeakStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (ch : Role → FourierChoice), (∀ t, ch .scratch ≠ .arithmeticCT t) →
      ∀ (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
        (L : Finset ℕ), MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L →
        (∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) →
        after (j5AqftCore P ch ctx hw) true L = L ∧
          peak (scratchFor P.negation) (j5AqftCore P ch ctx hw) true L ≤
            peak (scratchFor P.negation) (j5Core P ctx hw) true L

/-! ## The repaired driver core (the Step-3 scratch unit released) -/

/-- The release of the Step-3 scratch unit `allocBits ctx.scratch 1` (live after `CmpGeConst` / `CSubConst`, returned
clean by Step 3) in front of the first Step-4 site, when the scratch role is not exact. An exact QFT on the scratch
releases it itself (its workspace walk); the approximate circuits touch only `r.active`. -/
def scratchRelease (ctx : ArithmeticContext) (c : FourierChoice) (s : Site) (g : LowGate) : LowGate :=
  match s, c with
  | .step4ComputeEnter, .exact => g
  | .step4ComputeEnter, _ => .seq (.zeroDealloc ctx.scratch 1) g
  | _, _ => g

/-- `j5Lower` with the Step-3 scratch unit released (`scratchRelease`). -/
def j5LowerR (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (j5Erase ctx p) → LowGate
  | .atom g _, h => A.compiler.lowerGate (AF.fullBoardAF 1 g) h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s ((A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerR A ctx a h.1) (j5LowerR A ctx b h.2)
  | .adj a, h => .adj (j5LowerR A ctx a h)

/-- **The repaired J5 driver core** of `P` with roles `ch`. -/
def j5AqftCoreR (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerR ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx (corePlan ctx)
    (j5Erase_wsOK _ rfl ctx (corePlan ctx) hw)

/-- **Statement (`thm:peak` for the repaired core; package P-AF21p).** `J5AqftPeakStmt` with `j5AqftCoreR`. -/
def J5AqftPeakRStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (ch : Role → FourierChoice), (∀ t, ch .scratch ≠ .arithmeticCT t) →
      ∀ (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
        (L : Finset ℕ), MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L →
        (∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) →
        after (j5AqftCoreR P ch ctx hw) true L = L ∧
          peak (scratchFor P.negation) (j5AqftCoreR P ch ctx hw) true L ≤
            peak (scratchFor P.negation) (j5Core P ctx hw) true L

/-- **Statement (`thm:peakA`; proved by hand, `j5AqftR_peakA`).** `J5AqftPeakRStmt` for every role choice: `arithmeticCT` on the
scratch included (forshor_aqft's `tableCT` on the scratch's reserve pools, as at `.grow`'s `aqftCore_factAll`). -/
def J5AqftPeakRAStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (ch : Role → FourierChoice) (ctx : ArithmeticContext)
      (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
      (L : Finset ℕ), MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L →
      (∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) →
      after (j5AqftCoreR P ch ctx hw) true L = L ∧
        peak (scratchFor P.negation) (j5AqftCoreR P ch ctx hw) true L ≤
          peak (scratchFor P.negation) (j5Core P ctx hw) true L

/-- **Statement (`thm:measured`).** The measured loop of J5 driver cores (grow's `aqftMeasured_dist`). -/
def J5AqftMeasuredStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop),
      1 < N → N ≤ ASize data → Nat.Coprime a N → c ∉ data.qubits →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x)) →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat data v x)) →
      ∀ (ψ₀ : Model.qs.State), InRangeOn c data N Pb ψ₀ → ‖ψ₀‖ = 1 →
      ∀ {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (ch : Role → FourierChoice),
        (∀ j, FullControlIsolated (configContext (cfgOf j))) →
        (∀ j s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (configContext (cfgOf j)) s)) →
        ∀ (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf j)).coreGate),
        (∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
          (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c) →
        (∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) →
        ∑ w : List.Vector Bool m,
            |recordProb ((lowRounds (fun j => j5AqftCore P ch (configContext (cfgOf j)) (hw j)) c m).eval
                (MState.init ψ₀)) w.1
              - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
          ≤ 2 * ∑ j ∈ Finset.range m,
              ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext (cfgOf j)) : ℝ) +
                stepErr 1600 η)

/-- **Statement (`thm:coherent`).** The coherent chain of J5 driver cores (grow's `aqftCoherent_dist`). -/
def J5AqftCoherentStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ {η : ℝ} (S : Submodule ℂ Model.State) (cfgOf : ℕ → ℕ → ModMulConfig η) (ch : Role → FourierChoice),
      (∀ e c, FullControlIsolated (configContext (cfgOf e c))) →
      (∀ e c s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
        (siteRegister (configContext (cfgOf e c)) s)) →
      ∀ (hw : ∀ e c, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf e c)).coreGate)
        (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i)) →
      (∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i)))) →
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) →
      ∀ ψ ∈ S,
        ‖evalLowCLM (lowSteps (fun e c => j5AqftCore P ch (configContext (cfgOf e c)) (hw e c)) e ctrls) ψ
            - evalHighCLM (highSteps I e ctrls) ψ‖
          ≤ (∑ i ∈ Finset.range ctrls.length,
              ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩
                (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ) + stepErr 1600 η)) * ‖ψ‖

end J5Aqft
end Hybrid
