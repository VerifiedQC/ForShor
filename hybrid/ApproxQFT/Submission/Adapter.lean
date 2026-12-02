import ApproxQFT.Submission.Template

namespace ArithmeticAQFT.Submission
open Shor

/-- Reuse the caller's physical ForShor configuration. In particular there is
    no independent modulus, width or register-layout input to this adapter. -/
def Template.ofConfig {η : ℚ} (cfg : ModMulConfig (η : ℝ)) (policy : ArithmeticPolicy)
    (qft arithmetic total : ℚ) (compilerId : String) : Template where
  ctx := configContext cfg
  policy := policy
  eta := η
  qftAllowance := qft
  arithmeticAllowance := arithmetic
  coreAllowance := total
  compilerId := compilerId

private theorem Registered.arithmetic (r : Registered) :
    1 < r.template.ctx.N ∧ r.template.ctx.c.Coprime r.template.ctx.N := by
  obtain ⟨a⟩ := r.certificate
  rw [← a.sameContext]
  exact ⟨a.cfg.env.modulus_gt_one, a.cfg.coprime⟩

/-- The same LowGate type consumed by ForShor, with the chosen Fourier calls. -/
def Registered.circuit (r : Registered) : LowGate :=
  buildCoreFast r.template.policy r.template.ctx r.arithmetic.1 r.arithmetic.2 r.capacity

theorem Registered.circuit_eq_buildCore (r : Registered) :
    r.circuit = buildCore r.template.policy r.template.ctx r.capacity :=
  buildCoreFast_eq _ _ r.arithmetic.1 r.arithmetic.2 _

set_option maxRecDepth 8192 in
theorem Registered.circuit_sound {r : Registered} (a : Admission r.template)
    {ψ} (h : ψ ∈ coreInputCode r.template.ctx) :
    ‖Model.evalLG r.circuit ψ - Model.evalG a.cfg.idealGate ψ‖ ≤
      (r.template.coreAllowance : ℝ) * ‖ψ‖ :=
  by rw [Registered.circuit_eq_buildCore]; exact a.sound h

end ArithmeticAQFT.Submission
