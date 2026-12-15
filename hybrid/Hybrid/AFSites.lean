import Hybrid.BalancedMiddle
import Hybrid.PolicyMiddle
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFL

/-!
# The hybrid's phase-product sites, ancilla-free (J5 restatement points, P-AF7)

The hybrid restates ForShor's `PhaseProdUsing` / `CPhaseProdUsing` macro (`policyMacro`) and the
balanced padding in its own theorems (HG7-4). This file puts an ancilla-free statement **beside**
each restatement point; no existing hybrid definition or theorem changes.

| Existing (hybrid) | Ancilla-free parallel (here) |
|---|---|
| `policyMacro` (`PolicyRoot.lean`), `policyMacro_eq` (`BalancedMiddle.lean`) | `afMacro`, `afMacro_eq` (proved, `rfl`) |
| `balance_policyMacro` (`BalancedMiddle.lean`) | `UnextendPolicyMacroStmt`, `StripPolicyMacroStmt` |
| `defaultPlan_step1_2048` (`BalancedMiddle.lean`: Step 1 is padded, `2348 × 2348`) | `stripShape_step1_2048` (proved by `decide`: Step 1 at `2348 × 2049`, ρ = 1, is 26 leaf products, the first `2049 × 2049`, no padding) |
| `foot_PhaseProdUsing` (`PolicyMiddle.lean`: operands and both reserves) | `FootAFStmt` (operands and control only) |
| `eval_PhaseProdUsing_ket` uses (`PolicyMiddle`, `PolicyRoot`, `Retained`, `SiteProvider`: on `ws.Clean` kets) | `MacroKetAFStmt` (every ket) |
| `PolicyPeak` (`2 + pp(|x|+1, |z|+1)` above the live set) | `MacroPeakAFStmt` (`+ 0`) |
| `ScaledQFT` (`lowerGateRec (phaseProdUsingPlan …) = lowerGate (PhaseProdUsing …)`) | `LowerAFMacroStmt` (`lowerGate (afMacro …) = AF.lowerOps …`) |
| `SiteProvider` roots `H_reg z ;; CPhaseProdUsing … ;; IQFT …` | `SiteRootAFStmt` (the root with the AF site) |
-/

namespace Hybrid
namespace AFSites

open Shor Shor.QubitCount

/-- The ancilla-free parallel of `policyMacro`: `PhaseProdUsingAF`, controlled iff `ctrl = some c`. -/
def afMacro (ctrl : Option ℕ) (φ : Angle) (x z : Reg) : Gate :=
  match ctrl with
  | some c => Gate.CPhaseProdUsingAF c φ x z
  | none => Gate.PhaseProdUsingAF φ x z

/-- The square+strip parallel (the full board's J5 site). -/
def afStripMacro (rho : ℚ) (ctrl : Option ℕ) (φ : Angle) (x z : Reg) : Gate :=
  match ctrl with
  | some c => AF.cStripUsingGate rho c φ x z
  | none => AF.stripUsingGate rho φ x z

/-- The AF macro is its kind's child call on the unextended registers (parallel of `policyMacro_eq`). -/
theorem afMacro_eq (ctrl : Option ℕ) (φ : Angle) (x z : Reg) :
    afMacro ctrl φ x z = AF.opsGate (AF.callChild 0 ctrl φ x z false false) := by
  cases ctrl <;> rfl

/-- **Statement.** Unextension turns the policy macro into the AF macro (parallel of
`balance_policyMacro`). -/
def UnextendPolicyMacroStmt : Prop :=
  ∀ (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z),
    AF.unextend (policyMacro ctrl φ x z ws) = afMacro ctrl φ x z

/-- **Statement.** The full-board pass turns the policy macro into its square+strip site. -/
def StripPolicyMacroStmt : Prop :=
  ∀ (rho : ℚ) (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z),
    AF.fullBoardAF rho (policyMacro ctrl φ x z ws) = afStripMacro rho ctrl φ x z

/-- **Evaluated numeral** (parallel of `defaultPlan_step1_2048`): at `n = 2048` the Step-1 site,
`2348`-bit work against `2049`-bit data, is not padded under square+strip at ρ = 1: 26 leaf
products, the first `2049 × 2049` (the rest are the `299`-bit strips and their Euclid tail). -/
theorem stripShape_step1_2048 :
    (AF.stripShape 1 2348 2049 false false).length = 26 ∧
      (AF.stripShape 1 2348 2049 false false).head? = some (2049, 2049, false, false) := by
  decide +kernel

/-- **Statement.** The AF macro names only its operands and its control (parallel of
`foot_PhaseProdUsing`, which also names both reserves). -/
def FootAFStmt : Prop :=
  ∀ (ctrl : Option ℕ) (φ : Angle) (x z : Reg),
    ∀ p ∈ PolicyFootprint.gateFoot (afMacro ctrl φ x z), p ∈ x.qubits ∨ p ∈ z.qubits ∨ ctrl = some p

/-- **Statement.** On disjoint operands (control outside both) the AF macro puts the macro's
diagonal phase on **every** basis ket; the upstream macro needs `ws.Clean b`. -/
def MacroKetAFStmt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : Prop :=
  ∀ (ctrl : Option ℕ) (φ : Angle) (x z : Reg), Disjoint x z →
    (∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits) → ∀ b : qs.Basis,
      qs.eval (afMacro ctrl φ x z) (qs.ket b) =
        (if (match ctrl with | some c => RegEncoding.bit c b | none => true) then
          Complex.exp (((Angle.toReal φ : ℝ) : ℂ) * Complex.I *
            ((RegEncoding.toNat x b : ℂ) * (RegEncoding.toNat z b : ℂ)))
        else 1) • qs.ket b

/-- **Statement.** With every product walked at `0`, the AF macro returns to its live set and peaks
`0` above it (the upstream macro: `2 + pp(|x|+1, |z|+1)`). -/
def MacroPeakAFStmt (Lw : PhaseProductLowerer) : Prop :=
  ∀ (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (L : Finset ℕ), Disjoint x z →
    x.qubits.toFinset ⊆ L → z.qubits.toFinset ⊆ L → (∀ c, ctrl = some c → c ∈ L) →
    SFactL Lw AF.zeroWalk (fun _ _ _ _ => 0) (afMacro ctrl φ x z) true L L (L.card + 0)

/-- **Statement.** The compiler lowers the AF macro to its op list through `Lw` (parallel of the
`ScaledQFT` lowering equation). -/
def LowerAFMacroStmt (Lw : PhaseProductLowerer) : Prop :=
  ∀ (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (h : Lw.GateWorkspaceOK (afMacro ctrl φ x z)),
    Lw.lowerGate (afMacro ctrl φ x z) h = AF.lowerOps Lw (AF.callChild 0 ctrl φ x z false false)

/-- **Statement.** The `SiteProvider` root with the AF site: unextension leaves the `H_reg` and the
inverse QFT and replaces only the controlled macro. -/
def SiteRootAFStmt : Prop :=
  ∀ (c : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z),
    AF.unextend (H_reg z ;; Gate.CPhaseProdUsing c φ x z ws ;; IQFT ws.zExt) =
      (H_reg z ;; Gate.CPhaseProdUsingAF c φ x z ;; IQFT ws.zExt)

end AFSites
end Hybrid
