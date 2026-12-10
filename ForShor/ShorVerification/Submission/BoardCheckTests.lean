import ForShor.ShorVerification.Submission.BoardCheck
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Asymptotic
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Values.Semantics
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Table.PolicyPoints

/-!
# Worked instances of the board's check on non-dyadic points

`lean_lib BoardCheckTests`, outside `PolicySubmission`. The tables are a generated PhaseProduct band policy
from the phase-product tree search: k = 6 on `0, 1, -1, 3, -3, 2, ∞, 1/2, -1/2, 1/3, -1/3` from width 2048,
k = 5 (one point `-1/3`) from 352, k = 3 on dyadic points from 78. Each program writes `dst += c · src` as one
`addScaled` per non-zero digit of the non-adjacent form of `c`, so the language is the board's own. The
kernel decides the general check, the ladder, and three refusals: a repeated point, two points consumed in
the wrong order, and a threshold below the width at which its band still shrinks.
-/

namespace Shor.Board.Tests

open Operations

def t0 : ToomCookTable where
  k := 6
  hk := by decide
  pts := [Point.int 0, Point.int 1, Point.int (-1), Point.int 3, Point.int (-3), Point.int 2, Point.frac 0, Point.frac 2, Point.frac (-2), Point.frac 3, Point.frac (-3)]
  hpts := rfl
  ops :=
    [ valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 2 false 0
    , valid_ops.addScaled 0 3 false 0
    , valid_ops.addScaled 0 4 false 0
    , valid_ops.addScaled 0 5 false 0
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 3 true 1
    , valid_ops.addScaled 0 5 true 1
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 2
    , valid_ops.addScaled 0 2 false 3
    , valid_ops.addScaled 0 3 true 2
    , valid_ops.addScaled 0 3 false 5
    , valid_ops.addScaled 0 4 false 4
    , valid_ops.addScaled 0 4 false 6
    , valid_ops.addScaled 0 5 false 2
    , valid_ops.addScaled 0 5 true 4
    , valid_ops.addScaled 0 5 false 8
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 1
    , valid_ops.addScaled 0 1 true 3
    , valid_ops.addScaled 0 3 false 1
    , valid_ops.addScaled 0 3 false 3
    , valid_ops.addScaled 0 3 true 6
    , valid_ops.addScaled 0 5 false 1
    , valid_ops.addScaled 0 5 true 3
    , valid_ops.addScaled 0 5 false 5
    , valid_ops.addScaled 0 5 true 9
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 1 false 2
    , valid_ops.addScaled 0 2 true 0
    , valid_ops.addScaled 0 2 true 2
    , valid_ops.addScaled 0 3 true 0
    , valid_ops.addScaled 0 3 false 2
    , valid_ops.addScaled 0 3 false 5
    , valid_ops.addScaled 0 4 true 0
    , valid_ops.addScaled 0 4 true 6
    , valid_ops.addScaled 0 5 true 0
    , valid_ops.addScaled 0 5 false 2
    , valid_ops.addScaled 0 5 false 4
    , valid_ops.addScaled 0 5 false 8
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 2 true 2
    , valid_ops.addScaled 0 3 true 3
    , valid_ops.addScaled 0 4 true 4
    , valid_ops.addScaled 0 5 true 5
    , valid_ops.phaseProduct 5
    , valid_ops.addScaled 5 0 false 5
    , valid_ops.addScaled 5 1 false 4
    , valid_ops.addScaled 5 2 false 3
    , valid_ops.addScaled 5 3 false 2
    , valid_ops.addScaled 5 4 false 1
    , valid_ops.phaseProduct 5
    , valid_ops.addScaled 5 0 true 6
    , valid_ops.addScaled 5 2 true 4
    , valid_ops.addScaled 5 4 true 2
    , valid_ops.phaseProduct 5
    , valid_ops.addScaled 5 0 true 0
    , valid_ops.addScaled 5 0 false 2
    , valid_ops.addScaled 5 0 false 4
    , valid_ops.addScaled 5 0 false 8
    , valid_ops.addScaled 5 1 false 0
    , valid_ops.addScaled 5 1 false 6
    , valid_ops.addScaled 5 2 true 0
    , valid_ops.addScaled 5 2 false 2
    , valid_ops.addScaled 5 2 false 5
    , valid_ops.addScaled 5 3 false 0
    , valid_ops.addScaled 5 3 false 2
    , valid_ops.addScaled 5 4 false 0
    , valid_ops.addScaled 5 4 false 2
    , valid_ops.phaseProduct 5
    , valid_ops.addScaled 5 0 false 1
    , valid_ops.addScaled 5 0 true 3
    , valid_ops.addScaled 5 0 false 5
    , valid_ops.addScaled 5 0 true 9
    , valid_ops.addScaled 5 2 false 1
    , valid_ops.addScaled 5 2 false 3
    , valid_ops.addScaled 5 2 true 6
    , valid_ops.addScaled 5 4 false 1
    , valid_ops.addScaled 5 4 true 3
    , valid_ops.phaseProduct 5
    , valid_ops.addScaled 5 0 true 0
    , valid_ops.addScaled 5 0 false 2
    , valid_ops.addScaled 5 0 true 4
    , valid_ops.addScaled 5 0 false 8
    , valid_ops.addScaled 5 1 true 0
    , valid_ops.addScaled 5 1 true 4
    , valid_ops.addScaled 5 1 true 6
    , valid_ops.addScaled 5 2 true 0
    , valid_ops.addScaled 5 2 true 2
    , valid_ops.addScaled 5 2 false 5
    , valid_ops.addScaled 5 3 true 0
    , valid_ops.addScaled 5 3 true 3
    , valid_ops.addScaled 5 4 true 0
    , valid_ops.addScaled 5 4 false 2
    ]

def t1 : ToomCookTable where
  k := 5
  hk := by decide
  pts := [Point.int 0, Point.int 1, Point.int (-1), Point.int (-2), Point.int 2, Point.frac 0, Point.frac 2, Point.frac (-2), Point.frac (-3)]
  hpts := rfl
  ops :=
    [ valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 2 false 0
    , valid_ops.addScaled 0 3 false 0
    , valid_ops.addScaled 0 4 false 0
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 3 true 1
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 0
    , valid_ops.addScaled 0 2 true 0
    , valid_ops.addScaled 0 2 false 2
    , valid_ops.addScaled 0 3 false 0
    , valid_ops.addScaled 0 3 true 3
    , valid_ops.addScaled 0 4 true 0
    , valid_ops.addScaled 0 4 false 4
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 2
    , valid_ops.addScaled 0 3 false 4
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 2 true 2
    , valid_ops.addScaled 0 3 true 3
    , valid_ops.addScaled 0 4 true 4
    , valid_ops.phaseProduct 4
    , valid_ops.addScaled 4 0 false 4
    , valid_ops.addScaled 4 1 false 3
    , valid_ops.addScaled 4 2 false 2
    , valid_ops.addScaled 4 3 false 1
    , valid_ops.phaseProduct 4
    , valid_ops.addScaled 4 1 true 4
    , valid_ops.addScaled 4 3 true 2
    , valid_ops.phaseProduct 4
    , valid_ops.addScaled 4 0 false 0
    , valid_ops.addScaled 4 0 false 6
    , valid_ops.addScaled 4 1 false 0
    , valid_ops.addScaled 4 1 true 2
    , valid_ops.addScaled 4 1 true 4
    , valid_ops.addScaled 4 2 false 0
    , valid_ops.addScaled 4 2 false 2
    , valid_ops.addScaled 4 3 true 0
    , valid_ops.phaseProduct 4
    , valid_ops.addScaled 4 0 true 0
    , valid_ops.addScaled 4 0 true 4
    , valid_ops.addScaled 4 0 true 6
    , valid_ops.addScaled 4 1 true 0
    , valid_ops.addScaled 4 1 true 2
    , valid_ops.addScaled 4 1 false 5
    , valid_ops.addScaled 4 2 true 0
    , valid_ops.addScaled 4 2 true 3
    , valid_ops.addScaled 4 3 true 0
    , valid_ops.addScaled 4 3 false 2
    ]

def t2 : ToomCookTable where
  k := 3
  hk := by decide
  pts := [Point.int 0, Point.int 1, Point.int (-1), Point.int (-2), Point.frac 0]
  hpts := rfl
  ops :=
    [ valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 2 false 0
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 0
    , valid_ops.addScaled 0 2 true 0
    , valid_ops.addScaled 0 2 false 2
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 false 1
    , valid_ops.addScaled 0 2 true 2
    , valid_ops.phaseProduct 2
    ]

/-- The generated policy, on the exact width rule the boards price. -/
def generated : ShorLoweringPolicy where
  bands := [⟨2048, t0⟩, ⟨352, t1⟩, ⟨78, t2⟩]
  sorted := by decide
  widthRule := .exact

example : allDyadic generated = false := by decide +kernel
example : tableDyadic t2 = true := by decide +kernel
example : generalCheck generated boardWidth = true := by decide +kernel
example : obligation generated = true := by decide +kernel
example : tableObligation generated = true := by decide +kernel
example : ladder generated boardWidth = [(2048, some 6), (352, some 5), (78, some 3), (29, none)] := by decide +kernel

/-- Band 0 with its fifth point replaced by its fourth (`3` twice). -/
def t0Repeated : ToomCookTable := { t0 with pts := [Point.int 0, Point.int 1, Point.int (-1), Point.int 3, Point.int 3, Point.int 2, Point.frac 0, Point.frac 2, Point.frac (-2), Point.frac 3, Point.frac (-3)], hpts := rfl }

/-- Band 0 with `3` and `-3` consumed in the wrong order. -/
def t0Swapped : ToomCookTable := { t0 with pts := [Point.int 0, Point.int 1, Point.int (-1), Point.int (-3), Point.int 3, Point.int 2, Point.frac 0, Point.frac 2, Point.frac (-2), Point.frac 3, Point.frac (-3)], hpts := rfl }

example : tableCheckGeneral t0Repeated = false := by decide +kernel
example : tableCheckGeneral t0Swapped = false := by decide +kernel

/-- A palette with the repeated-point table: the per-table obligation fails. -/
def repeatedPalette : ShorLoweringPolicy where
  bands := [⟨2048, t0Repeated⟩, ⟨352, t1⟩, ⟨78, t2⟩]
  sorted := by decide

example : tableObligation repeatedPalette = false := by decide +kernel

/-- A palette on dyadic points whose low band no longer shrinks: the band ladder's threshold rule refuses it,
and a tree drawing on it owes only the per-table contract, which its tables pass. -/
def dyadicLow : ShorLoweringPolicy where
  bands := [⟨2048, t2⟩, ⟨3, t2⟩]
  sorted := by decide
  widthRule := .exact

example : allDyadic dyadicLow = true := by decide +kernel
example : tableCheckGeneral t2 = true := by decide +kernel
example : tableObligation dyadicLow = true := by decide +kernel
example : chainContractsTight dyadicLow boardWidth = false := by decide +kernel

/-- The k = 3 band applied down to width 3, where it no longer shrinks. -/
def lowThreshold : ShorLoweringPolicy where
  bands := [⟨2048, t0⟩, ⟨352, t1⟩, ⟨3, t2⟩]
  sorted := by decide
  widthRule := .exact

example : chainContractsTight lowThreshold boardWidth = false := by decide +kernel
example : obligation lowThreshold = false := by decide +kernel

/-! ## The PhaseTripleProduct contract on a non-dyadic point

`PTP.PTPTable.contract` names no point (`Proofs/Table/Contract.lean`), so `PTPPolicySubmission.check` admits a
table on any `3 k - 2` pairwise distinct points that its program consumes in order. The table below is `k = 2` on
`0, ∞, 1, 3`: each point's row is built in one register, consumed by `phaseProduct` and undone. -/

def ptpK2 : PTP.PTPTable where
  k := 2
  pts := [Point.int 0, Point.frac 0, Point.int 1, Point.int 3]
  ops :=
    [ valid_ops.phaseProduct 0
    , valid_ops.phaseProduct 1
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 0
    , valid_ops.addScaled 0 1 false 0
    , valid_ops.addScaled 0 1 false 1
    , valid_ops.phaseProduct 0
    , valid_ops.addScaled 0 1 true 1
    , valid_ops.addScaled 0 1 true 0
    ]

def ptpNonDyadic : PTP.PTPPolicy where
  bands := [⟨80, ptpK2⟩]

example : ptpK2.pts.all PTP.validPoint? = false := by decide +kernel
example : ptpK2.contract = true := by decide +kernel
example : PTP.PTPTable.stoContract ptpK2 = false := by decide +kernel
example : ptpNonDyadic.allDyadic = false := by decide +kernel
example : ptpNonDyadic.check = true := by decide +kernel
example : ptpNonDyadic.chainContractsTight 2048 = true := by decide +kernel
example : ptpNonDyadic.ladderX 2048 =
    [(2048, some 2), (1027, some 2), (516, some 2), (261, some 2), (133, some 2), (69, none)] := by decide +kernel

/-- Two of the four points equal: the contract still refuses it. -/
def ptpK2Repeated : PTP.PTPTable := { ptpK2 with pts := [Point.int 0, Point.frac 0, Point.int 1, Point.int 1] }

/-- `3` and `1` consumed in the wrong order. -/
def ptpK2Swapped : PTP.PTPTable := { ptpK2 with pts := [Point.int 0, Point.frac 0, Point.int 3, Point.int 1] }

example : ptpK2Repeated.contract = false := by decide +kernel
example : ptpK2Swapped.contract = false := by decide +kernel

/-- The weakening is strict: `ptpK2` passes `PTPTable.contract` and not `PTPTable.stoContract`. -/
theorem contract_strictly_weaker_than_stoContract :
    ∃ T : PTP.PTPTable, T.contract = true ∧ PTP.PTPTable.stoContract T = false :=
  ⟨ptpK2, by decide +kernel, by decide +kernel⟩

/-- The checkpoint count of the table on a non-dyadic point is `3 k - 2`. -/
theorem ptpK2_cpCount : PTP.cpCount ptpK2.ops = 3 * ptpK2.k - 2 :=
  PTP.cpCount_eq_pointCount ptpK2 (by decide +kernel)

/-- The node identity holds for the table on a non-dyadic point: the weighted sum over its `3 k - 2` points of the
products of the three operands' point values is `φ · x₀ · x₁ · x₂`. -/
theorem ptpK2_node_identity (n : Nat) (φ : ℚ) (x : Fin 3 → ℤ) :
    ∑ t : Fin ptpK2.pts.length, φ * ptpK2.coeff n t *
        ∏ s, ((PTP.regVal (expectedRow (ptpK2.pts.get t))
          (PTP.limbsAt ptpK2.k (PTP.limbWidth n ptpK2.k) (x s)) : ℤ) : ℚ)
      = φ * x 0 * x 1 * x 2 :=
  PTP.node_identity ptpK2 (by decide +kernel) n φ x

#assert_axioms _root_.Shor.Board.Tests.contract_strictly_weaker_than_stoContract
#assert_axioms _root_.Shor.Board.Tests.ptpK2_cpCount
#assert_axioms _root_.Shor.Board.Tests.ptpK2_node_identity

end Shor.Board.Tests
