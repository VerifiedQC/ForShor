import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.PPShaveTree
import ForShor.Lowering.Tree.PTPTree
import ForShor.Lowering.Tree.PTPSignedLeaf
import ForShor.Lowering.Tree.PTPCmaLeaf
import ForShor.Lowering.Tree.SlicedScratchPeak

/-!
# Concrete witnesses for the remaining node statements

One witness family per statement: the parameter structures named after
the Rust functions are inhabited by real functions (so no statement is vacuous
through an empty parameter type), the tree's well-formedness decides at a
concrete tree, the shave-child narrowing invariant holds at `n = 128, 2048, 16384`,
and the joint peak law evaluates.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-! ## Shave-tree narrowing at `n = 128, 2048, 16384` -/

theorem nv_shave_narrows_128 : 1 ≤ (128 + 3 - 1) / 3 ∧ (128 + 3 - 1) / 3 < 128 :=
  shave_child_narrows 128 3 (by decide) (by decide)

theorem nv_shave_narrows_2048 : 1 ≤ (2048 + 3 - 1) / 3 ∧ (2048 + 3 - 1) / 3 < 2048 :=
  shave_child_narrows 2048 3 (by decide) (by decide)

theorem nv_shave_narrows_16384 : 1 ≤ (16384 + 4 - 1) / 4 ∧ (16384 + 4 - 1) / 4 < 16384 :=
  shave_child_narrows 16384 4 (by decide) (by decide)

/-! ## The PhaseTripleProduct tree -/

/-- A one-node tree whose arity is the `3k - 2` of a `k = 2` table. -/
def ptpT2 : PTPLoweringTree :=
  .node 0 4 (fun _ => .leaf)

theorem nv_pointCount_two : Shor.PTP.pointCount 2 = 4 := by decide

theorem nv_ptpTree_leaf_wf (P : Shor.PTP.PTPPolicy) :
    PTPLoweringTree.wellFormed P .leaf = true := rfl

/-- A tree whose node names a band the policy does not have is refused. -/
theorem nv_ptpTree_no_band :
    PTPLoweringTree.wellFormed ⟨[], .oneQubit⟩ ptpT2 = false := by decide

/-! ## The signed triple shell -/

/-- The parameter type is inhabited: the shell's workspace as the product
register plus the row and its carries, in the shape the existing
`triple_need` law has. -/
def signedTripleNeedWitness : SignedTripleNeed where
  signedTripleNeed := fun x y z => (x + y) + (x + y + z + 2 * max (x + y) z) + 1
  nonneg := by intro x y z; exact Nat.zero_le _
  mono := by
    intro x y z x' y' z' hx hy hz
    have hm : max (x + y) z ≤ max (x' + y') z' :=
      max_le_max (Nat.add_le_add hx hy) hz
    omega

/-! ## The three-operand catalytic leaf -/

/-- The parameter type is inhabited: one row per bit of the widest operand, and
peak `7330` at `n = 2048`. -/
def cmaRowsWitness : CmaRows where
  cmaRows := fun x y z => x + y + z
  cmaLeafNeed := fun x y z => 3 * max x (max y z) + 1186
  mono := by intro x y z x' y' z' hx hy hz; omega

theorem nv_ptp_cma_q_2048 : cmaRowsWitness.cmaLeafNeed 2048 2048 2048 = 7330 := by decide

/-! ## The sliced add with a scratch negation -/

/-- The parameter type is inhabited: the sliced add's carries are the effective
width's, one per bit above the slice. -/
def slicedCarryWitness : SlicedCarryPeak where
  slicedCarryPeak := fun w s => w - s
  mono := by intro w s w' s' hw hs; omega

/-- The joint law is the max when the two workspaces are not live together, and
the sum when they are: at `w = 128`, `s = 0`, the scratch negation's own charge is
`129`. -/
theorem nv_negationScratch_128 : Shor.negationScratch .scratch 128 = 129 := by decide

theorem nv_sliced_peak_max :
    slicedScratchPeak slicedCarryWitness 128 0 false = 129 := by decide

theorem nv_sliced_peak_sum :
    slicedScratchPeak slicedCarryWitness 128 0 true = 257 := by decide

/-- The two forms differ, so the `live_together` flag is not idle. -/
theorem nv_sliced_peak_differs :
    slicedScratchPeak slicedCarryWitness 128 0 true ≠
      slicedScratchPeak slicedCarryWitness 128 0 false := by decide

end ForShor.Lowering.Tree.NonVacuity
