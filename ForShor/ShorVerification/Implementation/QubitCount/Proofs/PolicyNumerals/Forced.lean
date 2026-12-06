import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeFullQubits
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BandBridges

/-!
# Qubit count: the policy numerals' budgets in the forced form

The kernel-evaluated peaks of the `*Exact` policy numerals (`PolicyNumerals/*Exact.lean`,
`PolicyNumeralsBoard/*Exact.lean`) are stated on `Policy.orderFindingPeak` and
`Policy.orderFindingPeakU`, which read each level's exact width from the table's operations
(`TableData.levelWidth`), run on states that are closures, once per visit. A policy is the tree
`bands`, and `Tree.fullPeakF` already evaluates a tree's balanced budget with every table's rows
listed once (`TreeFullQubits.lean`). This file adds

* `Tree.fullPeakPlainF`, the same for the plain circuit (phase products lowered directly), and
* the two equations `Tree.orderFindingPeak_forced`, `Tree.orderFindingPeakU_forced` that rewrite the
  policy budgets into the forced forms,

so that a numeral keeps its statement and changes only the term the kernel evaluates
(`simp only [..]; decide +kernel`). Nothing here is a claim about a circuit.
-/

namespace Shor
namespace Tree

open QubitCount _root_.Shor.Balanced

/-- The width-only plain order-finding budget of the policy `P` (the tree `bands`) over the forced
tables `Ls`: `Policy.orderFindingPeak`'s shape with `peakNeedF` and `qftPeakF`. -/
def fullPeakPlainF (P : ShorLoweringPolicy) (Ls : List TableRows) (xW dW wW sW : ℕ) : ℕ :=
  _root_.Shor.orderFindingPeakWith P.negation
    (fun wx _ wz _ => peakNeedF P Ls .bands wx wz)
    (fun n => qftPeakF (peakNeedF P Ls .bands) (n + 1) n n) xW dW 0 wW 0 sW 0

/-- The plain budget, read through the tables listed once. -/
theorem orderFindingPeak_forced (P : ShorLoweringPolicy) (xW dW wW sW : ℕ) :
    Policy.orderFindingPeak P xW dW wW sW
      = forceTables (litsOfF P) (fun Ls => fullPeakPlainF P Ls xW dW wW sW) := by
  rw [forceTables_eq, litsOfF_eq]
  have hn : peakNeedF P (litsOf P) .bands = Rec.peakReserve P :=
    funext fun wx => funext fun wz => peakNeedF_eq P .bands wx wz
  have hq : (fun n => qftPeakF (Rec.peakReserve P) (n + 1) n n) = Rec.qftPeak P := by
    funext n
    rw [qftPeakF_eq _ _ _ _ (Nat.lt_succ_self n) le_rfl (Nat.le_succ n), max_self, Rec.qftPeak]
  unfold fullPeakPlainF Policy.orderFindingPeak orderFindingPeakD
  rw [hn, hq, peakReserveD_eq, qftPeakD_eq]

/-- The balanced width-only budget with every site split, read through the tables listed once. -/
theorem orderFindingPeakU_forced (P : ShorLoweringPolicy) (xW dW wW sW : ℕ) :
    Policy.orderFindingPeakU P defaultRule xW dW wW sW
      = forceTables (litsOfF P) (fun Ls => fullPeakF P Ls .bands xW dW wW sW) :=
  (Rec.orderFindingPeakUL_ofPolicy P xW dW wW sW).symm.trans
    (orderFindingPeakUL_tree_eq P .bands xW dW wW sW)

end Tree
end Shor

#print axioms Shor.Tree.orderFindingPeak_forced
#print axioms Shor.Tree.orderFindingPeakU_forced
