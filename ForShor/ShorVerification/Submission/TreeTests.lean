import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Submission.TreeCorrect
import ForShor.ShorVerification.Submission.TreePolicyCheck

/-!
# Worked examples on the shipped tree

Statements about the tree that `TreePolicyTemplate.lean` ships with, and about small trees over
its two bands (band 0: Toom-3, `k = 3`, five checkpoints; band 1: Karatsuba, `k = 2`, three
checkpoints). They live in `lean_lib TreeTests`, not in `TreePolicyCheck.lean`, for the reason
`PolicyTests.lean` gives: the check must accept every admissible tree, so nothing in its root may
name the shipped one.

The point they pin down is that **siblings are independent**: a node's children are trees in
their own right, and `wellFormed` checks each node only against its own band's `2k - 1`. Two
children of one node may name bands of different arity, stop, or defer to the thresholds.
-/

namespace TreePolicySubmission

open Shor

/-! ## The shipped tree mixes arities among siblings

The root is a Toom-3 node. Its checkpoint 1 is a Karatsuba node with three children and its
checkpoint 4 a Toom-3 node with five; checkpoints 0 and 2 defer to the thresholds and 3 stops. -/

example : tree = .node 0 5 ![.bands, .node 1 3 ![.bands, .leaf, .bands], .bands, .leaf,
    .node 0 5 ![.bands, .bands, .bands, .bands, .bands]] := rfl

example : tree.wellFormed policy.policy = true := by decide +kernel
example : tree.nodes = 3 := by decide +kernel
example : tree.depth = 2 := by decide +kernel

/-! ## Each node is checked against its own band

A Karatsuba parent with a Toom-3 child and a Karatsuba child is well formed. Giving a child the
arity of its parent's band instead of its own is refused. -/

example : (ShorLoweringTree.node 1 3 ![.node 0 5 ![.leaf, .leaf, .leaf, .leaf, .leaf],
    .node 1 3 ![.leaf, .bands, .leaf], .bands]).wellFormed policy.policy = true := by decide +kernel

example : (ShorLoweringTree.node 0 5 ![.bands, .node 1 5 ![.bands, .leaf, .bands, .bands, .bands],
    .bands, .leaf, .bands]).wellFormed policy.policy = false := by decide +kernel

/-- A band that does not exist is refused. -/
example : (ShorLoweringTree.node 2 5 ![.leaf, .leaf, .leaf, .leaf, .leaf]).wellFormed
    policy.policy = false := by decide +kernel

/-! ## Policies are trees

A policy submission is the tree `bands`; at that tree the lowerer is the policy's. -/

example : (ShorTreeSubmission.ofPolicy bands).tree = .bands := rfl
example : (ShorTreeSubmission.ofPolicy bands).policy = bands.policy := rfl
example : PhaseProductLowerer.ofTree policy.policy .bands = PhaseProductLowerer.ofPolicy policy.policy :=
  rfl

/-! ## The readiness bridge

Every plan ready in the width-keyed sense is ready in the per-call sense, so the policy route's
readiness results carry over to the tree route unchanged. -/

example {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    {P : ShorLoweringPolicy} {n : ℕ} {U : Gate} (plan : PhaseLoweringPlan P n U) (ψ : qs.State)
    (h : PhaseLoweringReady qs plan ψ) : PhaseLoweringOffersReady qs plan ψ :=
  PhaseLoweringReady.offers qs plan ψ h

end TreePolicySubmission

/-! The shipped tree template declares no PhaseProduct leaf. -/
#guard TreePolicySubmission.resolvedPhaseLeaf.isDefault
