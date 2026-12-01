import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide

/-!
# The file a tree submitter copies

A **tree** submission is a policy submission plus a tree. The bands are
written exactly as in [`PolicyTemplate.lean`](PolicyTemplate.lean): one
Toom-Cook table each, with C1–C4 proved. The tree then says, call by call,
which band's table the recursion uses, so two calls at the same operand
width may use different tables.

One recursive step of a table of arity `k` makes `2k - 1` calls, one at each
`phaseProduct` operation of the table. These are its *checkpoints*, numbered
from `0` in the order they appear in `ops`. A node has one child per
checkpoint.

| | what to write |
|---|---|
| `band…` | each band's `k`, `pts`, `ops` and its `ShorLoweringSetup`, as for a policy |
| `bands` | the `(threshold, setup)` pairs, widest first, `sorted := by decide`, and the options (`widthRule := .exact` is what the boards score) |
| `tree` | `.leaf`, `.bands`, or `.node band (2k - 1) ![child₀, …]` |
| `policy` | the two together, `wellFormed := by decide +kernel` |

Reading a tree:

* `.node b m ![c₀, …]` uses band `b`'s table at this call (bands are numbered
  from `0`, widest first; `m` must be that table's number of checkpoints,
  `2k - 1`: five for `k = 3`, three for `k = 2`) and `cₗ` for the call at
  checkpoint `l`.
* `.bands` hands the call and everything below it to the thresholds, as a
  policy would.
* `.leaf` stops with the schoolbook grid.

`wellFormed` is the one obligation a tree adds: every node names a band that
exists and gives it one child per checkpoint.

## The tree shipped here

Band 0 (`k = 3`, five checkpoints) at the root regardless of width. Its five
calls then go five different ways:

| checkpoint | continuation |
|---|---|
| 0 | the thresholds |
| 1 | a `k = 2` level (three checkpoints): thresholds, schoolbook grid, thresholds |
| 2 | the thresholds |
| 3 | the schoolbook grid |
| 4 | one more `k = 3` level, then the thresholds at each of its five checkpoints |

No width-keyed policy can express this: all five calls have the same operand
width, and in this table all five act on the same register slot.
-/

namespace TreePolicySubmission

open Shor Operations

/-! =========================================================
    EDIT HERE — band 0
========================================================= -/

abbrev band0K : ℕ := 3

def band0Pts : List Point :=
  [Point.int 0, Point.int (-1), Point.int 1, Point.int (-2), Point.int 2]

def band0Ops : Prog band0K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 0 1 true 1
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 2
  , valid_ops.addScaled 0 1 false 1
  , valid_ops.addScaled 0 1 false 1
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 2
  , valid_ops.addScaled 0 1 true 1
  ]

theorem band0Hpts : band0Pts.length = q band0K := rfl

def band0 : ShorLoweringSetup where
  k := band0K
  hk := by decide
  pts := band0Pts
  hpts := band0Hpts
  good := goodToomCookPoints_of_distinct band0Hpts (by decide +kernel)
  ops := band0Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! =========================================================
    EDIT HERE — band 1
========================================================= -/

abbrev band1K : ℕ := 2

def band1Pts : List Point :=
  [Point.int 0, Point.int (-1), Point.int 1]

def band1Ops : Prog band1K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.negate 1
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.negate 1
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  ]

theorem band1Hpts : band1Pts.length = q band1K := rfl

def band1 : ShorLoweringSetup where
  k := band1K
  hk := by decide
  pts := band1Pts
  hpts := band1Hpts
  good := goodToomCookPoints_of_distinct band1Hpts (by decide +kernel)
  ops := band1Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! =========================================================
    EDIT HERE — the bands and the tree
========================================================= -/

def bands : ShorPolicySubmission where
  bands := [(40, band0), (14, band1)]
  sorted := by decide
  widthRule := .exact
  negation := .oneQubit

def tree : ShorLoweringTree :=
  .node 0 5 ![.bands, .node 1 3 ![.bands, .leaf, .bands], .bands, .leaf, .node 0 5 ![.bands, .bands, .bands, .bands, .bands]]

def policy : ShorTreeSubmission where
  bands := bands
  tree := tree
  wellFormed := by decide +kernel

end TreePolicySubmission
