import ForShor.ShorVerification.Implementation.AF.Proofs.Lowerer
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Main
import ForShor.ShorVerification.Implementation.Lowerer.QFT

/-!
# The closed ancilla-free policy lowerer and its consumer corollaries (T3 promotion, T5)

`PhaseProductLowerer.ofPolicyShaved P` is `ofPolicyShavedOf P` (`Lowerer/AF.lean`) applied to the readiness proofs of
package P-AF3 (`AF.signedPlan_ready`, `AF.cSignedPlan_ready`, `Implementation/AF/Proofs/Lowerer.lean`). Readiness
carries `P.Admissible` inside its statement, so the lowerer is defined for every policy and every consumer theorem
asks for admissibility as usual. `ofPolicyShavedFacts P` is its `Facts` (footprint; both walks at need `0`).

The corollaries are one-line instances of the existing over-any-lowerer theorems (B_LEAN_PLAN §2 T5):
order finding (`LoweredShorReady.evalL_lowerGate_circuit`), the QFT (`lowerQFT_correct`), and the reference
certificate (`Reference.referenceSuccessAt`). `Shor_correct_approx_lowered` is already stated for every lowerer
(`ShorCorrectApproxLowered` quantifies over `L`), so it needs no instance here.
-/

namespace Shor

namespace PhaseProductLowerer

/-- **The ancilla-free policy lowerer** (need `(0, 0)`). -/
def ofPolicyShaved (P : ShorLoweringPolicy) : PhaseProductLowerer :=
  ofPolicyShavedOf P (AF.signedPlan_ready P) (AF.cSignedPlan_ready P)

@[simp] theorem ofPolicyShaved_policy (P : ShorLoweringPolicy) : (ofPolicyShaved P).policy = P := rfl

@[simp] theorem ofPolicyShaved_need (P : ShorLoweringPolicy) : (ofPolicyShaved P).need = AF.zeroNeed := rfl

/-- The ancilla-free lowerer's facts: footprint and both walks at need `0`. -/
def ofPolicyShavedFacts (P : ShorLoweringPolicy) : Facts (ofPolicyShaved P) where
  footprint := AF.ofPolicyShavedOf_footprint P _ _
  peak := ⟨fun _ _ => 0, (AF.ofPolicyShavedOf_walk P _ _).1, (AF.ofPolicyShavedOf_walk P _ _).2⟩

theorem ofPolicyShaved_angleFree (P : ShorLoweringPolicy) : AngleFree (ofPolicyShaved P) :=
  AF.ofPolicyShavedOf_angleFree P _ _

/-- The 2n count of the closed lowerer. -/
theorem ofPolicyShaved_signedPhaseProductQubits (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg)
    (hxz : ExtReg.OwnedDisjoint x z) :
    ((ofPolicyShaved P).lowerSignedPhaseProd phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width :=
  AF.signedPhaseProductQubits P _ _ phi x z hxz

theorem ofPolicyShaved_cSignedPhaseProductQubits (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ((ofPolicyShaved P).lowerCSignedPhaseProd ctrl phi x z).peakQubitsFor P.negation
        (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active)) = x.width + z.width + 1 :=
  AF.cSignedPhaseProductQubits P _ _ ctrl phi x z hxz hctrl

section consumers

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **Order finding** through the ancilla-free lowerer: the lowered circuit is the order-finding circuit on the
input ket of a readiness package. -/
theorem ofPolicyShaved_evalL_lowerGate_circuit (P : ShorLoweringPolicy) (hP : P.Admissible)
    {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (h : LoweredShorReady qs (ofPolicyShaved P) η a N x y work scratch flag b0)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate h.circuit hws) (qs.ket b0)
      = qs.eval h.circuit (qs.ket b0) :=
  LoweredShorReady.evalL_lowerGate_circuit hP h hws

end consumers

/-- **The QFT** lowered through the ancilla-free lowerer is correct. -/
theorem ofPolicyShaved_lowerQFT_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (r : ExtReg) :
    (ofPolicyShaved P).LowerQFTCorrect qs r :=
  lowerQFT_correct qs (ofPolicyShaved P) r

/-- **The reference certificate** at the ancilla-free lowerer, at every precision level. -/
theorem ofPolicyShaved_referenceSuccessAt (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (m : ℕ) :
    Reference.ReferenceSuccessAt qs (ofPolicyShaved P) m :=
  Reference.referenceSuccessAt qs (ofPolicyShaved P) hP m

end PhaseProductLowerer

end Shor
