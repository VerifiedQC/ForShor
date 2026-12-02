import ApproxQFT.Examples.DropIn

/-! One admitted mixed-policy core, from the fixture configuration to circuit and report. -/

namespace ArithmeticAQFT.Examples.CompleteCore
open Shor Submission Lean

/-- Use the fixture's precision proof at the real cast of the rational report parameter. -/
private theorem precision :
    Algorithm1Precision (Fixtures.mixedTemplate.eta : ℝ)
      ValidCoreChecks.cfg.env.data.active ValidCoreChecks.cfg.env.work.active := by
  have h := Fixtures.mixedAdmission.cfg.env.precision
  change Algorithm1Precision _ (configContext Fixtures.mixedAdmission.cfg).data.active
    (configContext Fixtures.mixedAdmission.cfg).work.active at h
  rw [Fixtures.mixedAdmission.sameContext] at h
  exact h

/-- Take the executable layout from the fixture and change only the precision proof's index. -/
def configuration : ModMulConfig (Fixtures.mixedTemplate.eta : ℝ) :=
  { ValidCoreChecks.cfg with env := { ValidCoreChecks.cfg.env with precision := precision } }

private def policy : ArithmeticPolicy := ValidCoreChecks.mixed

private def template : Template :=
  let fixture := Fixtures.mixedTemplate
  Template.ofConfig configuration policy fixture.qftAllowance fixture.arithmeticAllowance
    fixture.coreAllowance fixture.compilerId

/-- The fixture discharges compiler admissibility, isolation, fit, capacity, and budget. -/
def admission : Admission template :=
  let fixture := Fixtures.mixedTemplate
  admitCore configuration policy fixture.qftAllowance fixture.arithmeticAllowance
    fixture.coreAllowance fixture.compilerId ValidCoreChecks.hP ValidCoreChecks.iso.2.2.1
    ValidCoreChecks.fits ValidCoreChecks.capacity Fixtures.mixedAdmission.budget

def registration : Registered := registerCore admission

/-- Both registration paths name the same executable template, including its physical layout. -/
theorem registration_eq_fixture : registration = Fixtures.mixedFixture := rfl

/-- Pass this fast-constructed gate to a ForShor consumer of lowered operations. -/
def circuit : LowGate := registration.circuit

set_option maxRecDepth 8192 in
/-- The same gate satisfies the per-core bound on the declared input code. -/
theorem onCode {ψ : Model.State} (hψ : ψ ∈ coreInputCode registration.template.ctx) :
    ‖Model.evalLG circuit ψ - Model.evalG configuration.idealGate ψ‖ ≤
      ((29 + 517/896 : ℚ) : ℝ) * ‖ψ‖ :=
  registeredCore_onCode admission hψ

set_option maxRecDepth 8192 in
/-- Apply the guarantee to one legal residue with clean workspace and control enabled. -/
example :
    let ψ := Model.ket (initializedBasis registration.template.ctx 1 true)
    ‖Model.evalLG circuit ψ - Model.evalG configuration.idealGate ψ‖ ≤
      ((29 + 517/896 : ℚ) : ℝ) * ‖ψ‖ :=
  onCode (initialized_mem configuration admission.isolated (by decide) true)

/-- Use the same admission for summary and full IR. -/
def report (includeIR : Bool := false) : Json := reportCore admission includeIR

theorem report_eq_fixture_base (includeIR : Bool) :
    report includeIR = Emit.registeredReport Fixtures.mixedFixture includeIR :=
  congrArg (fun r => Emit.registeredReport r includeIR) registration_eq_fixture

/-- Supply the named fixture attachments used by the independent IR validator. -/
def diagnosticReport (includeIR : Bool) : Except String Json := do
  let fixture := Emit.Fixture.mixed
  let base := (report includeIR).setObjVal! "fixture" (toJson fixture.name)
  if !includeIR then return base
  let checked := base.setObjVal! "coreReferenceInstructions" (toJson circuit.referenceInstructions)
  let named := Emit.report fixture true
  ["workForwardIR", "dataCarryForwardIR", "scratchForwardIR"].foldlM (fun doc key => do
    let value ← named.getObjVal? key
    return doc.setObjVal! key value) checked

example :
    template.ctx.N = 3 ∧ template.ctx.c = 2 ∧ template.ctx.data.width = 2 ∧
    template.eta = 1/4 ∧
    roleWidth template.ctx .work = 6 ∧ roleWidth template.ctx .dataCarry = 3 ∧
    roleWidth template.ctx .scratch = 11 ∧
    policy.choice .work = .classic 5 ∧ policy.choice .dataCarry = .directCT 2 ∧
    policy.choice .scratch = .arithmeticCT 5 ∧
    (coreSites.filter (fun s => siteRole s == .work)).length = 2 ∧
    (coreSites.filter (fun s => siteRole s == .dataCarry)).length = 2 ∧
    (coreSites.filter (fun s => siteRole s == .scratch)).length = 4 ∧
    policy.roleBound template.ctx .work = 11/112 ∧ policy.roleBound template.ctx .dataCarry = 0 ∧
    policy.roleBound template.ctx .scratch = 341/3584 ∧
    coreQFTBudget policy template.ctx = 517/896 ∧ template.qftAllowance = 517/896 ∧
    template.arithmeticAllowance = 29 ∧ template.coreAllowance = 29 + 517/896 := by
  decide +kernel

#guard Id.run do
  let t := registration.template
  let selected := CoreSummary.total t.policy t.ctx
  let baseline := CoreSummary.total (.baseline t.policy.compiler) t.ctx
  return selected.resources.totalGates == 6017 && selected.frequency.support.length == 82 &&
    baseline.resources.totalGates == 6427 && baseline.frequency.support.length == 84 &&
    coreAllocated t.ctx == 28 && selected.resources.cleanAnc == 1 && baseline.resources.cleanAnc == 1

end ArithmeticAQFT.Examples.CompleteCore

#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.configuration
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.admission
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.registration
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.registration_eq_fixture
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.circuit
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.onCode
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.report
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.report_eq_fixture_base
#assert_axioms _root_.ArithmeticAQFT.Examples.CompleteCore.diagnosticReport
