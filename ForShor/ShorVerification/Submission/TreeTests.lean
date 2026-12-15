import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Submission.TreeCorrect
import ForShor.ShorVerification.Submission.TreePolicyCheck
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubitsFast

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

/-! ## The rows the kernel reads from a table (`TreeQubitsFast`)

`Tree.TableRows.ofTable` lists the start state's rows and the one row each executed operation
writes: `k` plus the number of operations that write a register, not `k` times the number of
visited states. Band 0 is `k = 3` with 21 operations of which 5 are `phaseProduct` (3 + 16 rows),
band 1 is `k = 2` with 9 operations of which 3 are (2 + 6 rows). The listed rows are, as a set, the rows
of every visited state, and the widths read from them are the exact widths (`widthL_ofTable`,
`demandL_ofTable`: proved for every table, so not evaluated again here). The row count is not a theorem, so
it is pinned here: a list that repeated rows would keep every theorem true and fail only the first example
(checked by mutation). The second example is the member-set statement at the shipped bands. -/

example : (policy.policy.bands.map fun b =>
    (Shor.Tree.TableRows.ofTableF b.table).rows.length) = [19, 8] := by
  decide +kernel

example : policy.policy.bands.all (fun b =>
    let old := (Shor.exactReachRows b.table.ops).map Shor.Tree.rowList
    let new := (Shor.Tree.TableRows.ofTable b.table).rows
    old.all (fun r => new.contains r) && new.all (fun r => old.contains r)) = true := by
  decide +kernel

/-! ## The box bounds, once per widths (`TreeQubitsFast`)

`demandL` and `cpsL` read the limb box of each operand from a list computed once per pair of
widths, not once per entry of every row. Same numbers as the per-entry bounds, widths 0 and 7
included (`rowDemandL_boxL` proves it for all widths; the edge cases are kept because they cost nothing).
The `demandL` and `cpsL` equalities are `demandL_ofTable` and `cpsL_ofTable`, proved for every table. -/

example : policy.policy.bands.all (fun b =>
    (Shor.Tree.TableRows.ofTableF b.table).rows.all fun r =>
      [(64, 3), (2048, 682), (0, 0), (7, 1)].all fun p =>
        Shor.Tree.rowDemandL (Shor.Tree.boxL b.table.k p.1 p.2) r
          == Shor.exactRowDemand p.1 p.2 (Shor.Tree.rowFn b.table.k r)) = true := by
  decide +kernel

/-! ## One step per `(band, wx, wz)` (`TreeQubitsFast`)

`peakNeedF` threads a memo of the steps through one traversal. That it equals `peakNeedU` (the traversal
without the memo) and `peakNeed` is `peakNeedF_eq`, proved for every tree and widths, so it is not evaluated
again here. What a theorem cannot show is that the memo is *hit*: a memo that never matches keeps every
theorem true. `peakNeedK`'s final memo length is the number of distinct `(band, wx, wz)` keys a traversal
met. The tree `dup` has a Toom-3 root whose checkpoints 1 to 4 are Toom-3 nodes; at `(2048, 2048)` the
checkpoint widths are `[683, 685, 685, 687, 687]`, so checkpoints 1 and 2, and 3 and 4, are two visits of one
key each: the memo holds 3 steps for 5 visits (a memo that is never hit holds 5; checked by mutation). -/

example : (let P := policy.policy
    let a : ShorLoweringTree := .node 0 5 ![.bands, .bands, .bands, .bands, .bands]
    let dup : ShorLoweringTree := .node 0 5 ![.leaf, a, a, a, a]
    Shor.Tree.forceTables (Shor.Tree.litsOfF P) fun L =>
      Shor.Tree.peakNeedK P L dup 2048 2048 [] fun _ m => m.length) = 3 := by
  decide +kernel

end TreePolicySubmission

/-! The shipped tree template declares no PhaseProduct leaf. -/
#guard TreePolicySubmission.resolvedPhaseLeaf.isDefault

/-! The shipped tree template declares no overflow mode: `.grow`, the existing certificate. -/
example : TreePolicySubmission.resolvedOverflow = .grow := rfl
#guard TreePolicySubmission.certificateName == "TreePolicySubmission.orderFinding_correct_balanced"
