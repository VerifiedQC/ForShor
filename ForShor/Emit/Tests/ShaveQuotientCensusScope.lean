import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusScope
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Submission.Policies.RefPp2048
import ForShor.ShorVerification.Submission.TreePolicyTemplate

/-!
# Cells: the corrected `CensusStmt` covers every printed quotient instance (lane Q, P-Q3)

The boards ForShor prints and prices the quotient labels on are AfPp2048, RefPp2048 (policy) and the tree template.
Each has a 2,347-qubit work register at n = 2048, so `2 ≤ work.length`. The five labels share W1: every quotient
circuit, plain or kick form, policy or tree, is `qSurgery (w1Ref L inst m F)` of its J5 circuit (`rfl` below), for any
scopes and gradient. The one-qubit case (78 against 86) is pinned, and no board produces it.
-/

namespace Shor.Emit.Tests.ShaveQuotientCensusScope

open Shor AF.Quotient PhaseProductLowerer

def AfP : ShorLoweringPolicy := PolicySubmission.Policies.AfPp2048.policy.policy
def RefP : ShorLoweringPolicy := PolicySubmission.Policies.RefPp2048.policy.policy
def TP : ShorLoweringPolicy := TreePolicySubmission.policy.bands.policy
def Tt : ShorLoweringTree := TreePolicySubmission.policy.tree

-- the three boards' work registers at n = 2048
example (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved AfP) inst _root_.Shor.Reference.m2048).work.active.qubits.length = 2347 :=
  layout_work_2048 _ inst h
example (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved RefP) inst _root_.Shor.Reference.m2048).work.active.qubits.length = 2347 :=
  layout_work_2048 _ inst h
example (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved TP Tt) inst _root_.Shor.Reference.m2048).work.active.qubits.length = 2347 :=
  layout_work_2048 _ inst h

-- and on every instance and every m, the amendment's hypothesis
example (inst : ShorOrderFindingInstance) (m : ℕ) :
    2 ≤ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved AfP) inst m).work.active.qubits.length := layout_work_two _ _ _
example (inst : ShorOrderFindingInstance) (m : ℕ) :
    2 ≤ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved RefP) inst m).work.active.qubits.length := layout_work_two _ _ _
example (inst : ShorOrderFindingInstance) (m : ℕ) :
    2 ≤ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved TP Tt) inst m).work.active.qubits.length := layout_work_two _ _ _

-- the five labels: quotient-exact (plain) and the four kick profiles (any scopes, any gradient) share w1Ref
example (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    quotientSemiclassical P inst m F = qSurgery (w1Ref (ofPolicyShaved P) inst m F) (ReferenceAF.j5Semiclassical P inst m) := rfl
example (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    quotientTreeSemiclassical P t inst m F =
      qSurgery (w1Ref (ofTreeShaved P t) inst m F) (ReferenceAF.j5TreeSemiclassical P t inst m) := rfl
example (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m F : ℕ) (p : AF.KickLower.KParams) :
    ∀ d ∈ kickProfiles, quotientSemiclassicalK P (profileScopes d) p inst m F =
      qSurgery (w1Ref (ofPolicyShaved P) inst m F) (AF.KickBoards.j5SemiclassicalK P (profileScopes d) p inst m) :=
  fun _ _ => rfl
example (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m F : ℕ) (p : AF.KickLower.KParams) :
    ∀ d ∈ kickProfiles, quotientTreeSemiclassicalK P t (profileScopes d) p inst m F =
      qSurgery (w1Ref (ofTreeShaved P t) inst m F) (AF.KickBoards.j5TreeSemiclassicalK P t (profileScopes d) p inst m) :=
  fun _ _ => rfl
#guard kickProfiles.length == 4

-- the one-qubit case: 78, not 86; no layout has one work qubit
example : (AF.Quotient.step3 63 [1, 2, 3, 4, 5, 6] [7] 0).countP QOp.isTof = 78 := census_one_work_qubit.1
example : Census.step3 63 6 = 86 := census_one_work_qubit.2
example (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits.length ≠ 1 := layout_work_ne_one L inst m

end Shor.Emit.Tests.ShaveQuotientCensusScope
