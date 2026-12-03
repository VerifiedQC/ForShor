import ApproxQFT.Emit.Report
import ForShor.ShorVerification.Submission.Audit

/-! Parameterized call sites for the existing Fourier and modular-multiplication adapters. -/

namespace ArithmeticAQFT.Examples
open Shor Submission

/-- Use the executable forward circuit and its adjoint on the choice's declared input code. -/
theorem fourierChoice_onCode (L : PhaseProductLowerer) (hP : L.policy.Admissible) (r : ExtReg)
    (hw : L.QFTReserveOK r) (choice : FourierChoice) (fits : choice.Fits L r)
    {ψ : Model.State} (hψ : ψ ∈ choice.code L r) :
    let eval := LowerGateClass.evalL (qs := Model.qs)
    let forward := choice.circuit L r hw
    let ε := (choice.bound r.width : ℝ)
    ‖eval forward ψ - Model.qs.eval (.QFT r) ψ‖ ≤ ε * ‖ψ‖ ∧
    ‖eval forward.adj ψ - Model.qs.eval (.adj (.QFT r)) ψ‖ ≤ ε * ‖ψ‖ ∧
    eval forward ψ ∈ choice.code L r ∧
    eval forward.adj ψ ∈ choice.code L r := by
  let cert := choice.declared L hP r hw fits
  have ready : ψ ∈ cert.provider.ready := cert.ready_eq.symm ▸ hψ
  have circuit : cert.provider.circuit = choice.circuit L r hw :=
    choice.declared_circuit L hP r hw fits
  have bound : cert.provider.bound = choice.bound r.width :=
    choice.declared_bound L hP r hw fits
  simpa only [circuit, bound, cert.ready_eq] using
    And.intro (cert.provider.error ψ ready)
      (And.intro (cert.provider.inverse_error ψ ready)
        (And.intro (cert.provider.preserves_ready ψ ready)
          (cert.provider.inverse_preserves_ready ψ ready)))

/-- Supply the proof obligations on the caller's actual configuration and role choices. -/
def admitCore {η : ℚ} (cfg : ModMulConfig (η : ℝ)) (policy : ArithmeticPolicy)
    (qft arithmetic total : ℚ) (compilerId : String)
    (admissible : policy.compiler.policy.Admissible)
    (controlOutsideScratch : cfg.ctrl ∉ cfg.env.scratch.ownedQubits)
    (fits : ∀ s, (policy.choice (siteRole s)).Fits policy.compiler
      (siteRegister (configContext cfg) s))
    (capacity : policy.compiler.GateWorkspaceOK (configContext cfg).coreGate)
    (budget : (Template.ofConfig cfg policy qft arithmetic total compilerId).budgetOK = true) :
    Admission (Template.ofConfig cfg policy qft arithmetic total compilerId) where
  cfg := cfg
  sameContext := rfl
  admissible := admissible
  isolated := fullControl_of_config cfg controlOutsideScratch
  fits := fits
  capacity := capacity
  budget := budget

/-- A single registration feeds both the circuit consumer and the resource reporter. -/
def registerCore {t : Template} (a : Admission t) : Registered where
  template := t
  capacity := a.capacity
  certificate := ⟨a⟩

theorem registeredCore_onCode {t : Template} (a : Admission t)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode t.ctx) :
    ‖Model.evalLG (registerCore a).circuit ψ - Model.evalG a.cfg.idealGate ψ‖ ≤
      (t.coreAllowance : ℝ) * ‖ψ‖ :=
  Registered.circuit_sound (r := registerCore a) a hψ

def reportCore {t : Template} (a : Admission t) (includeIR : Bool := false) : Lean.Json :=
  Emit.registeredReport (registerCore a) includeIR

end ArithmeticAQFT.Examples

#assert_axioms _root_.ArithmeticAQFT.Examples.fourierChoice_onCode
#assert_axioms _root_.ArithmeticAQFT.Examples.admitCore
#assert_axioms _root_.ArithmeticAQFT.Examples.registerCore
#assert_axioms _root_.ArithmeticAQFT.Examples.registeredCore_onCode
#assert_axioms _root_.ArithmeticAQFT.Examples.reportCore
