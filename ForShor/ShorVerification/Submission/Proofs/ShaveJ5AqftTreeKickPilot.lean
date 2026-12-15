import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickEligible
import ForShor.ShorVerification.Submission.TreePolicyTemplate

/-! # Tree J5 kick driver: the B20 tree and its legal unbanded pilot role choices -/

namespace Hybrid.J5Aqft.KickCert.TreePilot

open Shor Shor.AF.KickLower ArithmeticAQFT

def uniformScopes := KScopes.ofDecl false .rossSelinger .uniform .reference
def scratch40 := AFSym.Driver.roleChoice { scratch := .directCT 40 }
def carry45 := AFSym.Driver.roleChoice { dataCarry := .arithmeticCT 45 }
def work45 := AFSym.Driver.roleChoice { work := .directCT 45 }

theorem uniform_active : uniformScopes .product = some .b2u := rfl

theorem scratch40_ok (r : Role) : (scratch40 r).ParameterOK := by
  cases r <;> first | trivial | exact (by decide : 0 < 40)

theorem carry45_ok (r : Role) : (carry45 r).ParameterOK := by
  cases r <;> first | trivial | exact (by decide : 0 < 45)

theorem work45_ok (r : Role) : (work45 r).ParameterOK := by
  cases r <;> first | trivial | exact (by decide : 0 < 45)

variable (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N)

/-- T-20jk: the shipped tree, uniform leaf, scratch direct CT, semiclassical readout. -/
theorem t20jk (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    (scBoard TreePolicySubmission.policy.policy TreePolicySubmission.policy.tree
      TreePolicySubmission.policy.policy_admissible inst Reference.m2048 (size2048 inst h)).Measured
        uniformScopes p scratch40 :=
  Board.measured _ _ _ _ TreePolicySubmission.policy.policy_admissible hw scratch40_ok

/-- T-20j's coherent layout and arithmetic driver at every control, for the kicked-core API.
This does not identify a scopes-off kicked circuit with a different lowering. -/
theorem coherentCarry45 (σ : KScopes) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    (coBoard TreePolicySubmission.policy.policy TreePolicySubmission.policy.tree
      TreePolicySubmission.policy.policy_admissible inst Reference.m2048 (size2048 inst h)).Coherent
        σ p carry45 :=
  Board.coherent _ _ _ _ TreePolicySubmission.policy.policy_admissible hw carry45_ok

/-- T-20jm's measured layout and direct driver at every round, for the kicked-core API. -/
theorem measuredWork45 (σ : KScopes) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    (scBoard TreePolicySubmission.policy.policy TreePolicySubmission.policy.tree
      TreePolicySubmission.policy.policy_admissible inst Reference.m2048 (size2048 inst h)).Measured
        σ p work45 :=
  Board.measured _ _ _ _ TreePolicySubmission.policy.policy_admissible hw work45_ok

end Hybrid.J5Aqft.KickCert.TreePilot
