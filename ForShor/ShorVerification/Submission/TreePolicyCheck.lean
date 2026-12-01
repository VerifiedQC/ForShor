import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.TreeDocument
import ForShor.ShorVerification.Implementation.PhaseProduct.Tree
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled
import ForShor.ShorVerification.Submission.TreeCorrect

/-!
# The acceptance check for a tree submission

Building this file is the check. Nothing in it is edited by a submitter;
everything it touches comes from [`TreePolicyTemplate.lean`](TreePolicyTemplate.lean).

## Kernel-checked, and audited

`TreePolicySubmission.policy` carries, per band, proofs of C1–C4 for that
band's table; one proof that the thresholds strictly decrease; and one proof
that the tree is well-formed over those bands. `#assert_axioms` fails the
build unless the finished term depends only on `propext`,
`Classical.choice`, `Quot.sound`.

That is all a submission owes. `Shor.Tree.submission_correct` is generic in
the submission: for every angle, every pair of operand registers and every
state whose reserves are large enough and clean, the circuit the tree lowers
to is the signed phase product. It is proved once in
`Implementation/PhaseProduct/Tree.lean`, with no bound on the operand width
and no hypothesis on the tree. `correct` below is that theorem at this
submission, as a name the submissions repository can cite.

`Shor.Tree.csubmission_correct` (`Implementation/PhaseProduct/TreeControlled.lean`)
is the same statement for the controlled signed phase product, with the
control qubit outside both operands; `ccorrect` is it at this submission.

## The order-finding certificate

`Shor.tree_submission_correct` (`TreeCorrect.lean`) is the tree counterpart
of `Shor.policy_submission_correct`: the reference order-finding program,
with every phase product (the ones inside the QFT included) lowered through
the submission's tree, meets the declared single-run success bound
`referenceSuccessProbabilityAt submissionPrecision N` from the all-zero state,
for every order-finding instance and every complete continued-fraction
search. It is generic in the submission: the correctness chain is proved once
for an arbitrary `Shor.PhaseProductLowerer` whose policy is admissible
(`Implementation/Lowerer/`), and the tree is the instance
`PhaseProductLowerer.ofTree`. `orderFinding_correct` below is that theorem at
this submission. At the policy instance the generic reference program is
upstream's (`Shor.referenceProgramAt_ofPolicy`), so the generic theorem there
is `Shor.policy_submission_correct`.

The reference layout sizes each phase-product site with the larger of the
tree's own reserve need and the balanced-split need of the palette; the bound
and the precision are the ones every policy submission is scored at.

## What this does not establish

- **Gate count.** The `O(n^(2 + ε))` gate-count theorems
  (`Shor.Policy.shorGateCountBound`, `…AtShorPrecision`) are about
  `Policy.lowerGate`, the width-keyed dispatcher. There is no gate-count
  theorem for a circuit lowered through a tree.
- **Qubit count of order finding.** The order-finding qubit-count theorems
  are policy-only. The tree's reference layout is defined and proved large
  enough, but no bound on its size is proved. The live peak of one lowered
  phase product *is* proved for every tree
  (`Shor.Tree.signedPhaseProductQubitsF`, `QubitCount/Proofs/TreeQubitsFast.lean`);
  a checker instantiates it at the submission and the board width in a
  generated module, since the number depends on the width.
- **The price.** The price printed by `TreePolicyMain.lean` is evaluation,
  never proof; no theorem relates it to the circuit `orderFinding_correct` is
  about.
- **Scoring.** `Shor.policy_submissionSuccessBound_le_success` (the scored
  form in `Score.lean`) has no tree counterpart here.

So a tree submission is a certified order-finding circuit with a proved
success bound, at an uncertified cost.
-/

namespace TreePolicySubmission

open Shor Shor.Audit

#assert_axioms _root_.TreePolicySubmission.policy

/-- The palette is admissible: exactly its bands being submissions. -/
example : policy.policy.Admissible := policy.policy_admissible

/-- The tree names existing bands and has one child per checkpoint. -/
example : policy.tree.wellFormed policy.policy = true := policy.wellFormed

/-- The certificate at this tree submission. -/
theorem correct {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.WorkspaceStateOK qs policy.policy policy.tree x z ψ) :
    LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerSignedPhaseProd policy.policy policy.tree phi x z) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  _root_.Shor.Tree.submission_correct qs policy phi x z ψ hws

/-- The reserves are left clean, so the circuit composes. -/
theorem preserves_clean {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.WorkspaceStateOK qs policy.policy policy.tree x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerSignedPhaseProd policy.policy policy.tree phi x z) ψ) :=
  _root_.Shor.Tree.lowerSignedPhaseProduct_preserves_clean qs policy.policy policy.policy_admissible
    policy.tree phi x z ψ hws

/-- The controlled certificate at this tree submission. -/
theorem ccorrect {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.CWorkspaceStateOK qs policy.policy policy.tree ctrl x z ψ) :
    LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerCSignedPhaseProd policy.policy policy.tree ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  _root_.Shor.Tree.csubmission_correct qs policy ctrl phi x z ψ hws

/-- The controlled circuit also leaves the reserves clean. -/
theorem cpreserves_clean {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : _root_.Shor.Tree.CWorkspaceStateOK qs policy.policy policy.tree ctrl x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs)
        (_root_.Shor.Tree.lowerCSignedPhaseProd policy.policy policy.tree ctrl phi x z) ψ) :=
  _root_.Shor.Tree.lowerCSignedPhaseProduct_preserves_clean qs policy.policy policy.policy_admissible
    policy.tree ctrl phi x z ψ hws

/-- The order-finding certificate at this tree submission: the reference
program with every phase product lowered through the tree meets the declared
success bound. There is nothing to prove: `Shor.tree_submission_correct` is
generic in the submission. -/
theorem orderFinding_correct {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] :
    type_of% (_root_.Shor.tree_submission_correct (qs := qs) policy) :=
  _root_.Shor.tree_submission_correct (qs := qs) policy

end TreePolicySubmission

/-! ## The generic theorems this check relies on -/

#assert_axioms _root_.Shor.Tree.lowerSignedPhaseProduct_correct
#assert_axioms _root_.Shor.Tree.lowerSignedPhaseProduct_preserves_clean
#assert_axioms _root_.Shor.Tree.submission_correct
#assert_axioms _root_.Shor.Tree.stepLayout_spec
#assert_axioms _root_.TreePolicySubmission.correct
#assert_axioms _root_.TreePolicySubmission.preserves_clean
#assert_axioms _root_.Shor.Tree.lowerCSignedPhaseProduct_correct
#assert_axioms _root_.Shor.Tree.lowerCSignedPhaseProduct_preserves_clean
#assert_axioms _root_.Shor.Tree.csubmission_correct
#assert_axioms _root_.TreePolicySubmission.ccorrect
#assert_axioms _root_.TreePolicySubmission.cpreserves_clean
#assert_axioms _root_.Shor.tree_submission_correct
#assert_axioms _root_.Shor.referenceProgramAt_ofPolicy
#assert_axioms _root_.TreePolicySubmission.orderFinding_correct

#print axioms Shor.Tree.lowerSignedPhaseProduct_correct
#print axioms Shor.Tree.submission_correct
#print axioms TreePolicySubmission.policy
#print axioms TreePolicySubmission.correct
#print axioms TreePolicySubmission.preserves_clean
#print axioms Shor.Tree.lowerCSignedPhaseProduct_correct
#print axioms Shor.Tree.lowerCSignedPhaseProduct_preserves_clean
#print axioms Shor.Tree.csubmission_correct
#print axioms TreePolicySubmission.ccorrect
#print axioms TreePolicySubmission.cpreserves_clean
#print axioms Shor.tree_submission_correct
#print axioms Shor.referenceProgramAt_ofPolicy
#print axioms TreePolicySubmission.orderFinding_correct
