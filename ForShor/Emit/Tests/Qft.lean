import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: the QFT and the consumer table oracle

`qft` against `lowerQFT` at `w = 4` and `w = 8`, and the `TableOracle` check (instantiating the extracted `qft`
from the published value tables alone; it reads `r2_5_doc`, so it lives with the QFT).

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

-- 20. `qft`
-- (`Shor.standardQFTLoweringPlan` + `Shor.lowerQFTPlan`), checked against
-- `IR.instantiate` at `w = 4` (two levels of `qft`'s own recursion: 4
-- splits into two width-2 halves, each of which splits again into two
-- width-1 singletons) and `w = 8` (three levels). `qftWorkspaceNeed ops _ =
-- (1, 1)` for every width in this table, so 2 qubits of reserve is always
-- enough. `qft`'s own `Node.call`s to `phase_product` at each split are
-- exactly why `buildDoc` bundles `phase_product`/`naive_leaf` into the same
-- `Doc` as `qft`.
section Qft

abbrev r2_5_k : Nat := 2
theorem r2_5_hk : 1 < r2_5_k := by decide
def r2_5_ops := (standardTableInstance r2_5_k r2_5_hk).ops

set_option maxHeartbeats 1000000 in
extract_ir_doc r2_5_doc smallLowering

def r2_5_env (ops : Prog r2_5_k) (r xWork zWork : ExtReg) : IR.Env :=
  { w := fun n =>
      if n == "w" then some r.width
      else if n == "xWorkW" then some xWork.width
      else if n == "zWorkW" then some zWork.width
      else none
    a := fun _ => none
    r := fun n =>
      if n == "r" then some r
      else if n == "xWork" then some xWork
      else if n == "zWork" then some zWork
      else none
    opaqueW := fun name args =>
      match name, args with
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).2
      | "qftXWork", [w] => some (qftWorkspaceNeed ops w).1
      | "qftZWork", [w] => some (qftWorkspaceNeed ops w).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q r2_5_k then
        some (cramerCoeffFromPtsWidth r2_5_k mv (standardLoweringSetup r2_5_k r2_5_hk).pts
          (standardLoweringSetup r2_5_k r2_5_hk).hpts ⟨l, h⟩)
      else none }

partial def r2_5_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_5_flatten a ++ r2_5_flatten b
  | g => [g]

section Qft_W4

def r2_5w4_r : ExtReg := ExtReg.withReserve (Reg.interval 0 4) (Reg.interval 4 2) (by decide)
theorem r2_5w4_hworkspace : QFTReserveOK r2_5_ops r2_5w4_r := ⟨by native_decide⟩
def r2_5w4_xWork : ExtReg := ExtReg.ofReg (qftXWork r2_5_ops r2_5w4_r)
def r2_5w4_zWork : ExtReg := ExtReg.ofReg (qftZWork r2_5_ops r2_5w4_r)
def r2_5w4_real : LowGate :=
  lowerQFT r2_5_k r2_5_hk r2_5_ops (standardLoweringSetup r2_5_k r2_5_hk).pts
    (standardLoweringSetup r2_5_k r2_5_hk).hpts r2_5w4_r r2_5w4_hworkspace

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_5_doc "qft" (r2_5_env r2_5_ops r2_5w4_r r2_5w4_xWork r2_5w4_zWork)
        100 with
      | .ok g => Reflect.lowGateAgrees g r2_5w4_real
      | .error _ => false) = true := by
  native_decide

end Qft_W4

section Qft_W8

def r2_5w8_r : ExtReg := ExtReg.withReserve (Reg.interval 0 8) (Reg.interval 8 2) (by decide)
theorem r2_5w8_hworkspace : QFTReserveOK r2_5_ops r2_5w8_r := ⟨by native_decide⟩
def r2_5w8_xWork : ExtReg := ExtReg.ofReg (qftXWork r2_5_ops r2_5w8_r)
def r2_5w8_zWork : ExtReg := ExtReg.ofReg (qftZWork r2_5_ops r2_5w8_r)
def r2_5w8_real : LowGate :=
  lowerQFT r2_5_k r2_5_hk r2_5_ops (standardLoweringSetup r2_5_k r2_5_hk).pts
    (standardLoweringSetup r2_5_k r2_5_hk).hpts r2_5w8_r r2_5w8_hworkspace

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_5_doc "qft" (r2_5_env r2_5_ops r2_5w8_r r2_5w8_xWork r2_5w8_zWork)
        200 with
      | .ok g => Reflect.lowGateAgrees g r2_5w8_real
      | .error _ => false) = true := by
  native_decide

end Qft_W8

end Qft

/-! =========================================================
    The bundle's tables are enough to instantiate `qft`
========================================================= -/

-- The Lean-side checks resolve every opaque width by calling the real
-- function. An external consumer cannot: all it has is the published value
-- tables. `width` alone is the *diagonal* (`nextWidth w w`), and `qft`
-- splits its register at `regSize r / 2`, handing
-- `phase_product` the pair `(w / 2, w - w / 2)` — unequal at every odd `w`.
-- So the one `nextWidth` value an odd-width QFT needs was the one value the
-- bundle did not publish. `Symbolic/Width.lean`'s `splitWidthTable` is that
-- row set, and `tableOpaqueW` is the oracle a consumer builds from the
-- tables alone, by lookup, with no call into `nextWidth`/`reserveNeed`/
-- `qftWorkspaceNeed`.
--
-- This is the exit criterion for that, spelled as the consumer would meet
-- it: `instantiate` of the extracted `qft` at odd widths, with the *table*
-- oracle in place of `opaqueDispatch`, agreeing with the real circuit.
section TableOracle

abbrev t41_wMax : Nat := 40

/-- The oracle a consumer builds from the published `width`, `split_width`
and `qft_plan` rows — nothing else. -/
def t41_oracle : String → List Nat → Option Nat :=
  tableOpaqueW (widthTable smallLowering.ops t41_wMax)
    (splitWidthTable smallLowering.ops t41_wMax)
    (qftPlanTable smallLowering.ops t41_wMax)

-- `9` is odd with a base-case phase product; `25` is odd *and* reaches a
-- recursive one (`Reflect.qftWidthLadder` derives both).
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (Reflect.okB (Reflect.checkQftAt smallLowering 8 r2_5_doc t41_oracle)
      && Reflect.okB (Reflect.checkQftAt smallLowering 9 r2_5_doc t41_oracle)
      && Reflect.okB (Reflect.checkQftAt smallLowering 13 r2_5_doc t41_oracle)
      && Reflect.okB (Reflect.checkQftAt smallLowering 25 r2_5_doc t41_oracle)) = true := by
  native_decide

-- …and the oracle really is partial: a width past the published range has
-- no row, so `instantiate` fails rather than inventing a value.
example : t41_oracle "nextWidth" [t41_wMax + 1, t41_wMax + 1] = none := by native_decide

end TableOracle

end Shor.Emit.Tests
