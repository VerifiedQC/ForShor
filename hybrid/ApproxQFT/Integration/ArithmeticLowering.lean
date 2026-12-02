import ApproxQFT.Integration.ArithmeticPlan
import ApproxQFT.Construction.Exact
import ApproxQFT.Construction.TableCT
import ForShor.ShorVerification.Implementation.Compiler.Main

namespace ArithmeticAQFT
open Shor

/-- Parameters shared by every occurrence with the same role. -/
inductive FourierChoice where
  | exact
  | classic (cutoff : ℕ)
  | directCT (retained : ℕ)
  | arithmeticCT (retained : ℕ)
  deriving DecidableEq, Repr

structure ArithmeticPolicy where
  compiler : ShorLoweringPolicy
  choice : Role → FourierChoice

namespace FourierChoice

/-- Additional static capacity for the selected implementation. The pinned compiler's
own workspace witness is separately required for the exact comparison circuit. -/
def ReserveFits (P : ShorLoweringPolicy) (r : ExtReg) : FourierChoice → Prop
  | .arithmeticCT t => TableReserveOK P t r
  | _ => True

/-- The raw resource model needs only reserve capacity. Certified admission also
requires a positive approximation parameter wherever the choice has one. -/
def ParameterOK : FourierChoice → Prop
  | .exact => True
  | .classic n | .directCT n | .arithmeticCT n => PositiveParameter n

def Fits (P : ShorLoweringPolicy) (r : ExtReg) (c : FourierChoice) : Prop :=
  c.ParameterOK ∧ c.ReserveFits P r

def circuit (P : ShorLoweringPolicy) (r : ExtReg) (hw : Policy.QFTReserveOK P r) :
    FourierChoice → LowGate
  | .exact => Policy.lowerQFT P r hw
  | .classic m => lowerPlan (truncPlan r.active m)
  | .directCT t => lowerPlan (leadingPlan r.active t)
  | .arithmeticCT t => tableCT P t r.active (qftXWorkOf (tableWorkspaceNeed P t) r)
      (qftZWorkOf (tableWorkspaceNeed P t) r)

def bound (width : ℕ) : FourierChoice → ℚ
  | .exact => 0
  | .classic m => truncBound width m
  | .directCT t | .arithmeticCT t => ctBound width t

noncomputable def code (P : ShorLoweringPolicy) (r : ExtReg) : FourierChoice → Submodule ℂ Model.State
  | .exact => cleanReserveCode Model.qs (exactReserve P r)
  | .arithmeticCT t => cleanReserveCode Model.qs (tableReserve P t r)
  | .classic _ | .directCT _ => ⊤

noncomputable def declared (P : ShorLoweringPolicy) (hP : P.Admissible) (r : ExtReg)
    (hw : Policy.QFTReserveOK P r) : (c : FourierChoice) → c.Fits P r → DeclaredQFT Model.qs r (c.code P r)
  | .exact, _ => exactProvider P hP r hw
  | .classic m, _ => truncProvider r m
  | .directCT t, _ => ctProvider r t
  | .arithmeticCT t, h => tableCTProvider P hP t r h.2

theorem declared_circuit (P : ShorLoweringPolicy) (hP : P.Admissible) (r : ExtReg)
    (hw : Policy.QFTReserveOK P r) (c : FourierChoice) (hf : c.Fits P r) :
    (c.declared P hP r hw hf).provider.circuit = c.circuit P r hw := by cases c <;> rfl

theorem declared_bound (P : ShorLoweringPolicy) (hP : P.Admissible) (r : ExtReg)
    (hw : Policy.QFTReserveOK P r) (c : FourierChoice) (hf : c.Fits P r) :
    (c.declared P hP r hw hf).provider.bound = c.bound r.width := by cases c <;> rfl

end FourierChoice

def ArithmeticPolicy.baseline (P : ShorLoweringPolicy) : ArithmeticPolicy := ⟨P, fun _ => .exact⟩

def ArithmeticPolicy.roleBound (A : ArithmeticPolicy) (ctx : ArithmeticContext) (role : Role) :=
  (A.choice role).bound (roleWidth ctx role)

/-- Equal-role occurrences share their physical Fourier view, including the reserve. -/
theorem siteRegister_eq_of_role (ctx : ArithmeticContext) (s t : Site)
    (h : siteRole s = siteRole t) : siteRegister ctx s = siteRegister ctx t := by
  cases s <;> cases t <;> simp [siteRole] at h <;> rfl

namespace ArithmeticPlan

/-- Recursion on the ledger syntax preserves the enclosing sequence and adjoint operations. -/
def lower (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → Policy.GateWorkspaceOK A.compiler (p.erase ctx) → LowGate
  | .atom g _, h => Policy.lowerGate A.compiler g h
  | .qft s, h => (A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) h
  | .seq a b, h => .seq (a.lower A ctx h.1) (b.lower A ctx h.2)
  | .adj a, h => .adj (a.lower A ctx h)

/-- The exact policy produces the upstream compiler's syntax on every tagged tree. -/
theorem lower_baseline (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (p : ArithmeticPlan) (hw : Policy.GateWorkspaceOK P (p.erase ctx)) :
    p.lower (.baseline P) ctx hw = Policy.lowerGate P (p.erase ctx) hw := by
  induction p with
  | atom | qft => rfl
  | seq a b ia ib => exact congrArg₂ LowGate.seq (ia hw.1) (ib hw.2)
  | adj a ia => exact congrArg LowGate.adj (ia hw)

def budget (ε : Role → ℚ) : ArithmeticPlan → ℚ
  | .atom .. => 0
  | .qft s => ε (siteRole s)
  | .seq a b => a.budget ε + b.budget ε
  | .adj a => a.budget ε

theorem budget_eq_calls (ε : Role → ℚ) (p : ArithmeticPlan) :
    p.budget ε = (p.calls.map (fun call => ε (siteRole call.1))).sum := by
  induction p with
  | atom => rfl
  | qft s => simp [budget, calls]
  | seq a b ia ib => simp [budget, calls, ia, ib]
  | adj a ia => simpa [budget, calls, List.map_reverse, List.map_map, Function.comp_def] using ia

/-- Readiness at ideal prefixes. Replaying an adjoint's body starts at the ideal inverse image. -/
noncomputable def ProviderReady (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    ArithmeticPlan → Model.State → Prop
  | .atom .., _ => True
  | .qft s, ψ => ψ ∈ (A.choice (siteRole s)).code A.compiler (siteRegister ctx s)
  | .seq a b, ψ => a.ProviderReady A ctx ψ ∧ b.ProviderReady A ctx (Model.evalG (a.erase ctx) ψ)
  | .adj a, ψ => a.ProviderReady A ctx ((Model.evalG (a.erase ctx)).symm ψ)

/-- Homogeneous error under the compiler's dynamic precondition and the chosen providers'
explicit ideal-prefix code conditions. No premise is imposed on approximate intermediate states. -/
theorem lower_error (A : ArithmeticPolicy) (ctx : ArithmeticContext) (hP : A.compiler.Admissible)
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister ctx s))
    (p : ArithmeticPlan) (hw : Policy.GateWorkspaceOK A.compiler (p.erase ctx)) (ψ : Model.State)
    (compilerReady : Policy.GateWorkspaceCleanState Model.qs A.compiler (p.erase ctx) hw ψ)
    (providerReady : p.ProviderReady A ctx ψ) :
    ‖Model.evalLG (p.lower A ctx hw) ψ - Model.evalG (p.erase ctx) ψ‖ ≤
      (p.budget (A.roleBound ctx) : ℝ) * ‖ψ‖ := by
  induction p generalizing ψ with
  | atom g _ =>
    have he := Policy.lowerGate_correct Model.qs A.compiler hP g hw ψ compilerReady
    change ‖LowerGateClass.evalL (qs := Model.qs) (Policy.lowerGate A.compiler g hw) ψ - Model.qs.eval g ψ‖ ≤ (0 : ℚ) * ‖ψ‖
    simp [he]
  | qft s =>
    let c := A.choice (siteRole s)
    let r := siteRegister ctx s
    let d := c.declared A.compiler hP r hw (fits s)
    have hm : ψ ∈ d.provider.ready := d.ready_eq.symm ▸ providerReady
    have he := d.provider.error ψ hm
    rw [show d.provider.circuit = _ from c.declared_circuit _ hP _ hw (fits s),
      show d.provider.bound = _ from c.declared_bound _ hP _ hw (fits s)] at he
    change ‖LowerGateClass.evalL (qs := Model.qs) (c.circuit A.compiler r hw) ψ -
      Model.qs.eval (.QFT r) ψ‖ ≤ (c.bound (roleWidth ctx (siteRole s)) : ℝ) * ‖ψ‖
    simpa only [r, siteRegister_width] using he
  | seq a b ia ib =>
    let U := Model.evalLG (b.lower A ctx hw.2)
    let x := Model.evalG (a.erase ctx) ψ
    have he := Policy.lowerGate_correct Model.qs A.compiler hP (a.erase ctx) hw.1 ψ compilerReady.1
    have hc : Policy.GateWorkspaceCleanState Model.qs A.compiler (b.erase ctx) hw.2 x :=
      by
        change Policy.GateWorkspaceCleanState Model.qs A.compiler (b.erase ctx) hw.2
          (Model.qs.eval (a.erase ctx) ψ)
        rw [← he]
        exact compilerReady.2
    have h₁ := ia hw.1 ψ compilerReady.1 providerReady.1
    have h₂ := ib hw.2 x hc providerReady.2
    change ‖U (Model.evalLG (a.lower A ctx hw.1) ψ) - Model.evalG (b.erase ctx) x‖ ≤
      ((a.budget _ + b.budget _ : ℚ) : ℝ) * ‖ψ‖
    rw [Rat.cast_add, add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub, U.norm_map]
      exact h₁
    · simpa only [x, LinearIsometryEquiv.norm_map] using h₂
  | adj a ia =>
    let U := Model.evalLG (a.lower A ctx hw)
    let F := Model.evalG (a.erase ctx)
    have he := ia hw (F.symm ψ) compilerReady providerReady
    change ‖U (F.symm ψ) - F (F.symm ψ)‖ ≤ _ * ‖F.symm ψ‖ at he
    rw [F.apply_symm_apply, F.symm.norm_map, norm_sub_rev] at he
    change ‖U.symm ψ - F.symm ψ‖ ≤ _
    rwa [← U.norm_map (U.symm ψ - F.symm ψ), map_sub, U.apply_symm_apply]

end ArithmeticPlan

def buildCore (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) : LowGate :=
  (corePlan ctx).lower A ctx (corePlan_erase ctx ▸ hw)

/-- Lower the Euclidean plan. Equality transports only the erased workspace witness. -/
def buildCoreFast (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hN : 1 < ctx.N) (hc : ctx.c.Coprime ctx.N)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) : LowGate :=
  (corePlanFast ctx).lower A ctx (by
    rw [corePlanFast_eq ctx hN hc, corePlan_erase]
    exact hw)

theorem buildCoreFast_eq (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hN : 1 < ctx.N) (hc : ctx.c.Coprime ctx.N)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) :
    buildCoreFast A ctx hN hc hw = buildCore A ctx hw := by
  simp only [buildCoreFast, buildCore, corePlanFast_eq ctx hN hc]

theorem buildCore_baseline (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (hw : Policy.GateWorkspaceOK P ctx.coreGate) :
    buildCore (.baseline P) ctx hw = Policy.lowerGate P ctx.coreGate hw :=
  (corePlan ctx).lower_baseline P ctx hw

theorem buildCore_baseline_correct (P : ShorLoweringPolicy) (hP : P.Admissible)
    (ctx : ArithmeticContext) (hw : Policy.GateWorkspaceOK P ctx.coreGate) (ψ : Model.State)
    (hc : Policy.GateWorkspaceCleanState Model.qs P ctx.coreGate hw ψ) :
    Model.evalLG (buildCore (.baseline P) ctx hw) ψ = Model.evalG ctx.coreGate ψ := by
  rw [buildCore_baseline]
  exact Policy.lowerGate_correct Model.qs P hP _ hw ψ hc

theorem corePlan_budget (ctx : ArithmeticContext) (ε : Role → ℚ) :
    (corePlan ctx).budget ε = 2 * ε .work + 2 * ε .dataCarry + 4 * ε .scratch := by
  rw [ArithmeticPlan.budget_eq_calls, corePlan_calls]
  simp only [coreSites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, siteRole]
  ring

set_option maxRecDepth 8192 in
theorem buildCore_substitution_bound (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hP : A.compiler.Admissible)
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister ctx s))
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) (ψ : Model.State)
    (compilerReady : Policy.GateWorkspaceCleanState Model.qs A.compiler ctx.coreGate hw ψ)
    (providerReady : (corePlan ctx).ProviderReady A ctx ψ) :
    ‖Model.evalLG (buildCore A ctx hw) ψ - Model.evalG ctx.coreGate ψ‖ ≤
      ((2 * A.roleBound ctx .work + 2 * A.roleBound ctx .dataCarry +
        4 * A.roleBound ctx .scratch : ℚ) : ℝ) * ‖ψ‖ :=
  ((corePlan ctx).lower_error A ctx hP fits hw ψ compilerReady providerReady).trans_eq
    (congrArg (fun b : ℚ => (b : ℝ) * ‖ψ‖) (corePlan_budget ctx (A.roleBound ctx)))

/-- Whole emitted core, charging pinned policy macros and upstream abstract radix permutations.
The cleanAnc component is the peak transient macro scratch, separate from allocated registers. -/
def coreResources (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) : GateResources :=
  LowGate.resources (upstreamAbstractModel A.compiler) (buildCore A ctx hw)

/-- Every literal signed phase in the complete emitted core, including inverse occurrences. -/
def coreHistogram (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) : Multiset Angle :=
  phaseHistogram (buildCore A ctx hw)

theorem coreHistogram_card (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hw : Policy.GateWorkspaceOK A.compiler ctx.coreGate) :
    (coreHistogram A ctx hw).card = (coreResources A ctx hw).rz :=
  phaseOccurrences_upstream A.compiler (buildCore A ctx hw)

end ArithmeticAQFT
