import ApproxQFT.Submission.Error

namespace ArithmeticAQFT.Submission
open Shor

/-- One swappable multiplier core, with its caller-provided upstream context and relative norm budgets. -/
structure Template where
  ctx : ArithmeticContext
  policy : ArithmeticPolicy
  eta : ℚ
  qftAllowance : ℚ
  arithmeticAllowance : ℚ
  coreAllowance : ℚ
  compilerId : String

def upstreamRevision := "a4628e560f4082df75491b9490b0585013bf99ac"
def resourceModelName := "ForShor.upstreamAbstractModel"
def permutationConvention := "3*floor(m/2) CNOT per RadixReverse"

def Template.budgetOK (t : Template) : Bool :=
  decide (coreQFTBudget t.policy t.ctx ≤ t.qftAllowance ∧ 0 ≤ t.arithmeticAllowance ∧
    3200 * t.eta ≤ t.arithmeticAllowance ^ 2 ∧
    t.qftAllowance + t.arithmeticAllowance ≤ t.coreAllowance)

/-- The precision relation, physical layout and coprimality belong to the upstream
    configuration. The equality prevents certifying a different operational context. -/
structure Admission (t : Template) where
  cfg : ModMulConfig (t.eta : ℝ)
  sameContext : configContext cfg = t.ctx
  admissible : t.policy.compiler.Admissible
  isolated : FullControlIsolated t.ctx
  fits : ∀ s, (t.policy.choice (siteRole s)).Fits t.policy.compiler (siteRegister t.ctx s)
  capacity : Policy.GateWorkspaceOK t.policy.compiler t.ctx.coreGate
  budget : t.budgetOK = true

theorem Admission.sound {t : Template} (a : Admission t) {ψ}
    (h : ψ ∈ coreInputCode t.ctx) :
    ‖Model.evalLG (buildCore t.policy t.ctx a.capacity) ψ - Model.evalG a.cfg.idealGate ψ‖ ≤
      (t.coreAllowance : ℝ) * ‖ψ‖ := by
  obtain ⟨hq, ha, hs, ht⟩ := of_decide_eq_true a.budget
  have herr := (stepErr1600_le_iff ha).2 hs
  have hbound : (coreQFTBudget t.policy t.ctx : ℝ) + stepErr 1600 (t.eta : ℝ) ≤
      (t.coreAllowance : ℝ) :=
    (add_le_add (show (coreQFTBudget t.policy t.ctx : ℝ) ≤ (t.qftAllowance : ℝ) by
      exact_mod_cast hq) herr).trans (by exact_mod_cast ht)
  have hc := core_total_error_1600 a.cfg t.policy a.admissible
  rw [a.sameContext] at hc
  exact (hc a.isolated a.fits a.capacity h).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- A runtime registration carries proofs but its data contain only executable fields. -/
structure Registered where
  template : Template
  capacity : Policy.GateWorkspaceOK template.policy.compiler template.ctx.coreGate
  certificate : Nonempty (Admission template)

/-- A submitted site list can claim a separate inverse choice; check every tagged occurrence. -/
def pairsMatch (A : ArithmeticPolicy) (claims : Site → FourierChoice) : Bool :=
  coreSites.all fun s => decide (claims s = A.choice (siteRole s))

end ArithmeticAQFT.Submission
