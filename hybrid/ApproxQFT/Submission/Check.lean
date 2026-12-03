import ApproxQFT.Submission.Fixtures
import ApproxQFT.Submission.Adapter
import ApproxQFT.Submission.Precision
import ForShor.ShorVerification.Submission.Audit

namespace ArithmeticAQFT.Submission
open Shor Fixtures

theorem falseQftBudget : ({ mixedTemplate with qftAllowance := 0 }).budgetOK = false := by decide +kernel
theorem falseArithmeticBudget :
    ({ mixedTemplate with arithmeticAllowance := 28 }).budgetOK = false := by decide +kernel
theorem falseTotalBudget : ({ mixedTemplate with coreAllowance := 29 }).budgetOK = false := by decide +kernel
theorem negativeArithmeticBudget :
    ({ exactTemplate with arithmeticAllowance := -29 }).budgetOK = false := by decide +kernel

/-- The three choices use the admitted N=3 layout. Even the maximal per-call
norm bound 2 fits the Fourier allowance across all eight calls. -/
private def boundaryTemplate (m t u : ℕ) : Template :=
  { exactTemplate with
    policy := ⟨ValidCoreChecks.lowerer, fun
      | .work => .classic m
      | .dataCarry => .directCT t
      | .scratch => .arithmeticCT u⟩
    qftAllowance := 16
    coreAllowance := 45 }

private theorem cannotRegister (t : Template) (s : Site)
    (h : ¬ (t.policy.choice (siteRole s)).ParameterOK) :
    ¬ ∃ r : Registered, r.template = t := by
  rintro ⟨r, rfl⟩
  obtain ⟨a⟩ := r.certificate
  exact h (a.fits s).1

/-- Change just one parameter from one to zero. The budgets and reserve still fit. -/
theorem zeroParametersRejected :
    (boundaryTemplate 0 1 1).budgetOK = true ∧
    (boundaryTemplate 1 0 1).budgetOK = true ∧
    (boundaryTemplate 1 1 0).budgetOK = true ∧
    (∀ s, ((boundaryTemplate 1 1 0).policy.choice (siteRole s)).ReserveFits
      ValidCoreChecks.lowerer (siteRegister ValidCoreChecks.ctx s)) ∧
    (¬ ∃ r : Registered, r.template = boundaryTemplate 0 1 1) ∧
    (¬ ∃ r : Registered, r.template = boundaryTemplate 1 0 1) ∧
    (¬ ∃ r : Registered, r.template = boundaryTemplate 1 1 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    cannotRegister _ .step1 (Nat.not_succ_le_zero 0),
    cannotRegister _ .step2Enter (Nat.not_succ_le_zero 0),
    cannotRegister _ .step4ComputeEnter (Nat.not_succ_le_zero 0)⟩
  intro s
  cases s <;> first | trivial | exact ⟨by decide +kernel⟩

private theorem boundaryRegistered (m t u : ℕ)
    (fits : ∀ s, ((boundaryTemplate m t u).policy.choice (siteRole s)).Fits
      ValidCoreChecks.lowerer (siteRegister ValidCoreChecks.ctx s))
    (budget : (boundaryTemplate m t u).budgetOK = true) :
    ∃ r : Registered, r.template = boundaryTemplate m t u := by
  let a : Admission (boundaryTemplate m t u) :=
    { cfg := exactAdmission.cfg
      sameContext := exactAdmission.sameContext
      admissible := exactAdmission.admissible
      isolated := exactAdmission.isolated
      capacity := exactAdmission.capacity
      fits := fits
      budget := budget }
  exact ⟨⟨_, a.capacity, ⟨a⟩⟩, rfl⟩

/-- Register parameter one on every role, then retain all orders or split bits
for the actual work (6), data/carry (3), and scratch (11) widths. -/
theorem positiveParametersRegistered :
    (∃ r : Registered, r.template = boundaryTemplate 1 1 1) ∧
    (∃ r : Registered, r.template = boundaryTemplate 6 2 6) := by
  constructor <;> apply boundaryRegistered
  all_goals first | decide +kernel | (intro s; cases s <;> constructor <;>
    first | exact Nat.succ_le_succ (Nat.zero_le _) | exact True.intro | exact ⟨by decide +kernel⟩)

/-- Replacing one inverse claim leaves the other occurrence for its role unchanged. -/
theorem inverseMismatch :
    pairsMatch mixedTemplate.policy (fun s => if s = .step1 then .exact else
      mixedTemplate.policy.choice (siteRole s)) = false := by decide +kernel

theorem controlAliasRejected :
    ¬ FullControlIsolated { ValidCoreChecks.ctx with ctrl := ValidCoreChecks.ctx.flag } :=
  fun h => h.2.2.2 rfl

/-- Adding one zero-angle occurrence changes the literal signed multiset. -/
theorem wrongHistogram (h : Multiset Angle) : h + {0} ≠ h := by
  intro e
  have := congrArg Multiset.card e
  simp at this

end ArithmeticAQFT.Submission

#assert_axioms _root_.ArithmeticAQFT.Submission.zeroParametersRejected
#assert_axioms _root_.ArithmeticAQFT.Submission.positiveParametersRegistered
#assert_axioms _root_.ArithmeticAQFT.FourierChoice.declared
#assert_axioms _root_.ArithmeticAQFT.FourierChoice.declared_circuit
#assert_axioms _root_.ArithmeticAQFT.FourierChoice.declared_bound
#assert_axioms _root_.ArithmeticAQFT.core_qft_error
#assert_axioms _root_.ArithmeticAQFT.core_total_error
#assert_axioms _root_.ArithmeticAQFT.coreHistogram_card
#assert_axioms _root_.ArithmeticAQFT.coreResources
#assert_axioms _root_.ArithmeticAQFT.corePeak
#assert_axioms _root_.ArithmeticAQFT.Submission.precisionEta_extra
#assert_axioms _root_.ArithmeticAQFT.Submission.precisionEta_certifies
#assert_axioms _root_.ArithmeticAQFT.Submission.core_total_error_1600
#assert_axioms _root_.ArithmeticAQFT.Submission.stepErr1600_le_iff
#assert_axioms _root_.ArithmeticAQFT.Submission.Template.ofConfig
#assert_axioms _root_.ArithmeticAQFT.Submission.Registered.circuit_eq_buildCore
#assert_axioms _root_.ArithmeticAQFT.Submission.Registered.circuit_sound
#assert_axioms _root_.ArithmeticAQFT.Submission.Admission.sound
#assert_axioms _root_.ArithmeticAQFT.Submission.Fixtures.mixedAdmission
#assert_axioms _root_.ArithmeticAQFT.Submission.Fixtures.exactAdmission
#assert_axioms _root_.ArithmeticAQFT.Submission.Fixtures.mixedFixture
#assert_axioms _root_.ArithmeticAQFT.Submission.Fixtures.exactFixture

/--
error: 'Shor.Audit.Test.sorry_bad' is not kernel-checked. Axioms outside the allowlist (propext, Classical.choice, Quot.sound):
  sorryAx  -- `sorry`, or a tactic that failed and was admitted
-/
#guard_msgs in
#assert_axioms _root_.Shor.Audit.Test.sorry_bad
