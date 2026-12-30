import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.PTPLeafUniform
import ForShor.ShorVerification.Submission.PTPLeafRule

/-!
# Concrete witnesses for the PhaseTripleProduct `uniform` leaf

* the width window at `n = 128`, `n = 2048`, `n = 16384`;
* the leaf census and the peak law evaluate, in general and at a small concrete
  width;
* the leaf-form rule the statement takes as a parameter is inhabited by a real
  rule that admits `uniform` (and still refuses `signedProduct`), so the
  hypothesis is satisfiable; today's `Shor.OptIn.ptpLeafForm` refuses `uniform`,
  which is the widening the node consumes;
* the shapes `MatchesReceipt` and `TreeNodeReady` are jointly inhabited.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

theorem nv_uniform_width_min : inRange 128 := by decide
theorem nv_uniform_width_mid : inRange 2048 := by decide
theorem nv_uniform_width_max : inRange 16384 := by decide

/-- The library's sandwich census, as a closed form in the shell width. -/
theorem nv_leafCensus_toffoli (w : ℕ) :
    (Shor.PTP.leafCensus w).toffoli = 2 * (w * w + w * w * w) := rfl

theorem nv_leafCensus_rz (w : ℕ) : (Shor.PTP.leafCensus w).rz = w * w * w := rfl

/-- The census and the peak law at a small shell width. -/
theorem nv_leafCensus_small : (Shor.PTP.leafCensus 4).toffoli = 160 := by decide

theorem nv_uniform_peak_small : 3 * 4 + 2 = 14 := by decide

/-- The peak law at the board width. -/
theorem nv_uniform_peak_2048 : 3 * 2048 + 2 = 6146 := by decide

/-- A leaf-form rule that admits `uniform`: the hypothesis of the statement is
satisfiable. The signed-product form stays refused, as on the current rule. -/
def leafFormWithUniform : LeafFormRule := fun l =>
  Shor.OptIn.ptpLeafForm l || l.isUniform

theorem nv_leafFormWithUniform_admits :
    leafFormWithUniform Shor.PhaseLeaf.uniform = true := by decide

theorem nv_leafFormWithUniform_refuses_signed :
    leafFormWithUniform Shor.PhaseLeaf.signedProduct = false := by decide

/-- Today's rule refuses the form, which is what the node's hypothesis widens. -/
theorem nv_current_rule_refuses_uniform :
    Shor.OptIn.ptpLeafForm Shor.PhaseLeaf.uniform = false := by decide

/-! ## The receipt shapes are jointly inhabited -/

/-- The receipt of a node that costs nothing but its live set. -/
def zeroReceipt (L : Finset ℕ) : Receipt := { peakQubits := L.card }

theorem nv_matches_idC (L : Finset ℕ) : MatchesReceipt (idC L) (zeroReceipt L) :=
  { tExact_eq := rfl, toffoli_eq := rfl, and_eq := rfl, peak_eq := rfl, err_eq := rfl }

theorem nv_treeReady_idC (L : Finset ℕ) : TreeNodeReady NV.E0 (idC L) :=
  { honours := honours_idC NV.E0 L, clean := rfl, returns := rfl }

end ForShor.Lowering.Tree.NonVacuity
