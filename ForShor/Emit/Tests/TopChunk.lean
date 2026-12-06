import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: the top-chunk reserve regression

Anchors for the top chunk's reserve capacity (`TopChunkReserve`).

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

/-! =========================================================
    Regression: the top chunk's reserve capacity
========================================================= -/

-- `fillSlack` gives the *top* chunk (`i = k - 1`) of a phase product's
-- reserve split everything left over after each child's
-- `requiredChildReserve` is paid, so a `phaseProduct` checkpoint on register
-- `k - 1` hands its recursive call a child carrying `reserveNeed + slack`,
-- not `reserveNeed`. If `translateAnnotatedOpsGo` emitted the latter for
-- every chunk, the callee would split *its* reserve among grandchildren from
-- a capacity one or more qubits too small, and every grandchild-level gate
-- that prints a reserve list would differ from the real circuit.
--
-- Three things have to coincide for that to show: a checkpoint on register
-- `k - 1`, non-zero slack in the parent's reserve, and a width at which the
-- child still recurses. Neither table below is exotic — both are admissible
-- (C1-C4 by `decide`/`native_decide`) — but the extraction sections above miss all
-- three: their checkpoints sit on register 0.
--
-- These are *anchors*: each width/slack pair listed here is one that
-- disagreed before the fix and agrees after. The `slack = 0` rows are kept
-- deliberately — they passed before the fix too, and a change that made them
-- fail would mean the capacity went wrong in the other direction.
section TopChunkReserve

/-! A `k = 2` table whose last checkpoint sits on register 1, at the
canonical points. Each checkpoint sees register 1 holding the row of its
point: `[1, 0]`, `[1, -1]`, `[1, 1]`. -/
section TopChunkReg1

abbrev t11a_k : Nat := 2

def t11a_pts : List Operations.Point :=
  [Operations.Point.int 0, Operations.Point.int (-1), Operations.Point.int 1]

def t11a_ops : Prog t11a_k :=
  [ Operations.valid_ops.addScaled 0 1 false 0   -- r0 = [1, 1]
  , Operations.valid_ops.addScaled 1 0 true 0    -- r1 = [-1, 0]
  , Operations.valid_ops.negate 1                -- r1 = [1, 0]   = row of 0
  , Operations.valid_ops.phaseProduct 1
  , Operations.valid_ops.addScaled 0 1 true 0    -- r0 = [0, 1]
  , Operations.valid_ops.addScaled 1 0 true 0    -- r1 = [1, -1]  = row of -1
  , Operations.valid_ops.phaseProduct 1
  , Operations.valid_ops.addScaled 1 0 false 0   -- r1 = [1, 0]
  , Operations.valid_ops.addScaled 1 0 false 0   -- r1 = [1, 1]   = row of 1
  , Operations.valid_ops.phaseProduct 1
  , Operations.valid_ops.addScaled 1 0 true 0    -- r1 = [1, 0]
  , Operations.valid_ops.addScaled 0 1 false 0   -- r0 = [1, 1]
  , Operations.valid_ops.addScaled 1 0 true 0    -- r1 = [0, -1]
  , Operations.valid_ops.addScaled 0 1 false 0   -- r0 = [1, 0], back to start
  , Operations.valid_ops.negate 1 ]              -- r1 = [0, 1], back to start

def t11a_setup : ShorLoweringSetup :=
  { k := t11a_k
    hk := by decide
    pts := t11a_pts
    hpts := rfl
    good := goodToomCookPoints_of_distinct rfl (by native_decide)
    ops := t11a_ops
    consumes := by native_decide
    returns := by native_decide }

set_option maxHeartbeats 4000000 in
extract_ir_doc t11a_doc t11a_setup

example : IR.Doc.wellFormed t11a_doc = true := by native_decide

-- `n = 8` and `n = 16` agree either way: at `n = 16` the child is a base
-- case (`nextWidth 16 16 = 15`), so no grandchild exists to misreserve.
-- `n = 32` with slack is where the old emission diverged, at gate 91 935.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (Reflect.okB (Reflect.checkPhaseProductAt t11a_setup 8 t11a_doc 1)
      && Reflect.okB (Reflect.checkPhaseProductAt t11a_setup 16 t11a_doc 1)
      && Reflect.okB (Reflect.checkPhaseProductAt t11a_setup 32 t11a_doc 0)
      && Reflect.okB (Reflect.checkPhaseProductAt t11a_setup 32 t11a_doc 1)
      && Reflect.okB (Reflect.checkCPhaseProductAt t11a_setup 32 t11a_doc 1)) = true := by
  native_decide

end TopChunkReg1

/-! A `k = 2` table at the points `0, -1, frac 0` — the point at infinity,
whose row `[0, 1]` is register 1's start value and so cannot be built in
register 0. Its last checkpoint therefore *has* to sit on register 1, which
is exactly the condition this regression is about: `frac` points are not
special, a checkpoint on the top register is. -/
section TopChunkFracInfinity

abbrev t11b_k : Nat := 2

def t11b_pts : List Operations.Point :=
  [Operations.Point.int 0, Operations.Point.int (-1), Operations.Point.frac 0]

def t11b_ops : Prog t11b_k :=
  [ Operations.valid_ops.phaseProduct 0          -- r0 = [1, 0]  = row of 0
  , Operations.valid_ops.negate 1                -- r1 = [0, -1]
  , Operations.valid_ops.addScaled 0 1 false 0   -- r0 = [1, -1] = row of -1
  , Operations.valid_ops.phaseProduct 0
  , Operations.valid_ops.negate 1                -- r1 = [0, 1], back to start
  , Operations.valid_ops.addScaled 0 1 false 0   -- r0 = [1, 0], back to start
  , Operations.valid_ops.phaseProduct 1 ]        -- r1 = [0, 1]  = row of 1/0

def t11b_setup : ShorLoweringSetup :=
  { k := t11b_k
    hk := by decide
    pts := t11b_pts
    hpts := rfl
    good := goodToomCookPoints_of_distinct rfl (by native_decide)
    ops := t11b_ops
    consumes := by native_decide
    returns := by native_decide }

set_option maxHeartbeats 4000000 in
extract_ir_doc t11b_doc t11b_setup

example : IR.Doc.wellFormed t11b_doc = true := by native_decide

-- Shorter table, so the recursion bottoms out later: `n = 16` already has a
-- recursing top-chunk child. Both slack regimes are anchored, the generous
-- one because at `slack = 84` a wrong child capacity shows up *only* in
-- unused reserve width (erasing the reserve lists would make every
-- differing gate agree).
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (Reflect.okB (Reflect.checkPhaseProductAt t11b_setup 8 t11b_doc 1)
      && Reflect.okB (Reflect.checkPhaseProductAt t11b_setup 16 t11b_doc 0)
      && Reflect.okB (Reflect.checkPhaseProductAt t11b_setup 16 t11b_doc 1)
      && Reflect.okB (Reflect.checkPhaseProductAt t11b_setup 16 t11b_doc 84)
      && Reflect.okB (Reflect.checkCPhaseProductAt t11b_setup 16 t11b_doc 1)
      && Reflect.okB (Reflect.checkCPhaseProductAt t11b_setup 16 t11b_doc 84)) = true := by
  native_decide

end TopChunkFracInfinity

end TopChunkReserve

end Shor.Emit.Tests
