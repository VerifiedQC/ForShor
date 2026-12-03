import ForShor.ShorVerification.Submission.BoardCheck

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

end Shor.Board.Tests
