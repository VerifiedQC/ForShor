import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedUL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubitsFast
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# Qubit count: the full order-finding board of a tree, at 2048 bits

`treeReferencePeakBalanced` gives the peak of a tree's balanced reference circuit as the width-only
`Rec.orderFindingPeakUL (ofTree P t) (Tree.peakNeed P t)`. This file puts that budget in a form the
kernel evaluates once per piece, and states the board's claim:

* `Tree.fullPeakF`: the budget with the tree's peak recurrence in its forced form `Tree.peakNeedF` and
  each QFT walked down its halving tree (`qftPeakF`, two widths per depth);
  `orderFindingPeakUL_tree_eq` proves it equal to `Rec.orderFindingPeakUL`.
* `TreeReferenceBalancedPeakIs P t N`: the balanced 2048-bit reference circuit of the tree `t`
  (`PhaseProductLowerer.Reference.balancedShorCircuit`, the default rule) peaks at `xW + 8795 + N`
  qubits from its base set, and never above `4096 + 8795 + N` from an empty start, `xW` the
  exponent width (4095 or 4096), as `ReferenceBalancedPeakIs` states for a band policy.
* `treeReferenceBalancedPeakIs_of`: from the two kernel-evaluated budgets (one per exponent width).
-/

namespace Shor

namespace Tree

open QubitCount _root_.Shor.Balanced

/-- The width-only balanced order-finding budget of the tree `t` over the forced tables `Ls`. -/
def fullPeakF (P : ShorLoweringPolicy) (Ls : List TableRows) (t : ShorLoweringTree)
    (xW dW wW sW : ℕ) : ℕ :=
  _root_.Shor.orderFindingPeakWith P.negation
    (fun wx _ wz _ => _root_.Shor.sitePeakU (peakNeedF P Ls t) defaultRule wx wz)
    (fun n => qftPeakF (peakNeedF P Ls t) (n + 1) n n) xW dW 0 wW 0 sW 0

/-- `fullPeakF` over the tables forced once is the budget the qubit theorem states. -/
theorem orderFindingPeakUL_tree_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (xW dW wW sW : ℕ) :
    Rec.orderFindingPeakUL (PhaseProductLowerer.ofTree P t) (peakNeed P t) xW dW wW sW
      = forceTables (litsOfF P) (fun Ls => fullPeakF P Ls t xW dW wW sW) := by
  rw [forceTables_eq, litsOfF_eq]
  have hn : peakNeedF P (litsOf P) t = peakNeed P t := funext fun wx => funext (peakNeedF_eq P t wx)
  have hq : (fun n => qftPeakF (peakNeed P t) (n + 1) n n) = Rec.qftPeakOf (peakNeed P t) := by
    funext n
    rw [qftPeakF_eq _ _ _ _ (Nat.lt_succ_self n) le_rfl (Nat.le_succ n), max_self]
  unfold fullPeakF Rec.orderFindingPeakUL
  rw [hn, hq]
  rfl

end Tree

namespace QubitCount

open _root_.Shor.Balanced

/-- **The balanced 2048-bit reference circuit of the tree `t` peaks at `xW + 8795 + N` qubits**, `xW`
the exponent register's width (4095 or 4096), counted with `P.negation`: from the base set it is
exactly that, and from an empty start it never exceeds `4096 + 8795 + N`. -/
def TreeReferenceBalancedPeakIs (P : ShorLoweringPolicy) (t : ShorLoweringTree) (N : ℕ) : Prop :=
  ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    let layout := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t)
      inst Reference.m2048
    let L0 := orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag
    let g := PhaseProductLowerer.Reference.balancedShorCircuit (PhaseProductLowerer.ofTree P t)
      defaultRule inst Reference.m2048
    (Reference.referenceXWidth inst = 4095 ∨ Reference.referenceXWidth inst = 4096) ∧
    g.peakQubitsFor P.negation L0 = Reference.referenceXWidth inst + 8795 + N ∧
    g.peakQubitsFor P.negation ∅ ≤ 4096 + 8795 + N

/-- From the two kernel-evaluated budgets (4096 and 4095 exponent qubits). -/
theorem treeReferenceBalancedPeakIs_of (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hP : P.Admissible) {N : ℕ}
    (h6 : Tree.forceTables (Tree.litsOfF P) (fun Ls => Tree.fullPeakF P Ls t 4096 2048 2347 4398) = N)
    (h5 : Tree.forceTables (Tree.litsOfF P) (fun Ls => Tree.fullPeakF P Ls t 4095 2048 2347 4398) = N) :
    TreeReferenceBalancedPeakIs P t N := by
  intro inst hN
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  have hp := treeReferencePeakBalanced P t hP inst Reference.m2048
  rw [hd, hw, hs, Tree.orderFindingPeakUL_tree_eq] at hp
  have hmono := (mono (scratchFor P.negation)
    (PhaseProductLowerer.Reference.balancedShorCircuit (PhaseProductLowerer.ofTree P t) defaultRule inst
      Reference.m2048)
    true (Finset.empty_subset (orderFindingBaseSet
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst
        Reference.m2048).x
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst
        Reference.m2048).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst
        Reference.m2048).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst
        Reference.m2048).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTree P t) inst
        Reference.m2048).flag))).2
  dsimp only at hp ⊢
  simp only [LowGate.peakQubitsFor] at hp hmono ⊢
  refine ⟨hx, ?_, ?_⟩
  · rcases hx with hx | hx <;> rw [hx] at hp ⊢ <;> [rw [h5] at hp; rw [h6] at hp] <;> omega
  · rcases hx with hx | hx <;> rw [hx] at hp <;> [rw [h5] at hp; rw [h6] at hp] <;> omega

end QubitCount

end Shor

#print axioms Shor.Tree.orderFindingPeakUL_tree_eq
#print axioms Shor.QubitCount.treeReferenceBalancedPeakIs_of
