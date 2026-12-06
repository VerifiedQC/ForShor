import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: genericity in `k` and in the table

The `phase_product` and `qft` checks at `k = 3` standard and at a hand-built `k = 2` table.

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

-- Genericity: `Extract.lean`/`Targets.lean` are keyed by Lean construct
-- name only, never by `k` or table source — so the `phase_product` and `qft`
-- checks above should carry over to `k = 3` (standard) and to `k = 2` with
-- the `generate` table source with **no code change** to either file. This
-- section is exactly that recheck:
-- same `extractPhaseProductBody`/`extractQFTBody`, same `r2_2_env`/`r2_5_env`
-- shape, same `_flatten` idiom, just called at different `(k, src)` pairs.
section Genericity

section Genericity_PhaseProduct_K3Standard

abbrev r2_7pp3_k : Nat := 3
theorem r2_7pp3_hk : 1 < r2_7pp3_k := by decide
def r2_7pp3_ops := (standardTableInstance r2_7pp3_k r2_7pp3_hk).ops
def r2_7pp3_phi : Angle := (1 : ℚ) / 4

set_option maxHeartbeats 4000000 in
extract_ir_doc r2_7pp3_doc k3Lowering

example : IR.Doc.wellFormed r2_7pp3_doc = true := by native_decide

def r2_7pp3_env (ops : Prog r2_7pp3_k) (x z : ExtReg) : IR.Env :=
  { w := fun n =>
      if n == "xw" then some x.width
      else if n == "zw" then some z.width
      else if n == "xCap" then some x.capacity
      else if n == "zCap" then some z.capacity
      else none
    a := fun n => if n == "phi" then some r2_7pp3_phi else none
    r := fun n => if n == "x" then some x else if n == "z" then some z else none
    opaqueW := fun name args =>
      match name, args with
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q r2_7pp3_k then
        some (cramerCoeffFromPtsWidth r2_7pp3_k mv (standardLoweringSetup r2_7pp3_k r2_7pp3_hk).pts
          (standardLoweringSetup r2_7pp3_k r2_7pp3_hk).hpts ⟨l, h⟩)
      else none }

partial def r2_7pp3_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_7pp3_flatten a ++ r2_7pp3_flatten b
  | g => [g]

def r2_7pp3_x : ExtReg := ExtReg.ofReg (Reg.interval 0 8)
def r2_7pp3_z : ExtReg := ExtReg.ofReg (Reg.interval 100 8)

theorem r2_7pp3_hworkspace : SignedRecursiveWorkspaceOK r2_7pp3_ops r2_7pp3_x r2_7pp3_z :=
  ⟨by decide, by native_decide, by native_decide⟩

def r2_7pp3_real : LowGate :=
  lowerGateRec (standardSignedPhaseLoweringPlan r2_7pp3_k r2_7pp3_hk r2_7pp3_phi r2_7pp3_x r2_7pp3_z
    r2_7pp3_ops
    (standardLoweringSetup r2_7pp3_k r2_7pp3_hk).pts
    (standardLoweringSetup r2_7pp3_k r2_7pp3_hk).hpts)

set_option maxHeartbeats 1000000 in
example :
    (match IR.instantiate r2_7pp3_doc "phase_product" (r2_7pp3_env r2_7pp3_ops r2_7pp3_x r2_7pp3_z)
        50 with
      | .ok g => Reflect.lowGateAgrees g r2_7pp3_real
      | .error _ => false) = true := by
  native_decide

end Genericity_PhaseProduct_K3Standard

-- The table-genericity demonstration: a hand-built `ShorLoweringSetup` whose
-- `ops` genuinely differ from `standardLoweringSetup 2`'s (a redundant,
-- semantically-inert `shiftL`/`shiftR 0` pair appended) but still consume its
-- own `pts` in order and return to the start state — discharged by
-- `native_decide` using `Submission/Decide.lean`'s instances, not assumed.
-- The points here are still the canonical ones, but they are read off
-- `r2_7c_setup.pts` by both the `coeff` oracle and the real terms below, so
-- this section would follow a different choice if the setup made one.
section Genericity_PhaseProduct_CustomTable

abbrev r2_7c_k : Nat := 2
theorem r2_7c_hk : 1 < r2_7c_k := by decide

/-- The standard `k = 2` ops, plus one semantically-inert `shiftL i 0 ;;
shiftR i 0` pair (shifting by `0` is the identity on `State.shiftLReg`/
`.shiftRReg?`, and `shiftRReg?` never fails at `n = 0`, so this changes
`ops`'s *list structure* — hence what the extractor actually walks — without
changing what point sequence it consumes or what state it returns to). -/
def r2_7c_ops : Prog r2_7c_k :=
  (standardLoweringSetup r2_7c_k r2_7c_hk).ops ++
    [Operations.valid_ops.shiftL ⟨0, by decide⟩ 0, Operations.valid_ops.shiftR ⟨0, by decide⟩ 0]

def r2_7c_setup : ShorLoweringSetup :=
  { k := r2_7c_k
    hk := r2_7c_hk
    pts := genInterpolationPoints r2_7c_k
    hpts := generatedInterpolationPoints_length r2_7c_k
    good := genInterpolationPoints_good r2_7c_k
    ops := r2_7c_ops
    consumes := by native_decide
    returns := by native_decide }

def r2_7c_phi : Angle := (1 : ℚ) / 4

set_option maxHeartbeats 4000000 in
extract_ir_doc r2_7c_doc r2_7c_setup

example : IR.Doc.wellFormed r2_7c_doc = true := by native_decide

def r2_7c_env (ops : Prog r2_7c_k) (x z : ExtReg) : IR.Env :=
  { w := fun n =>
      if n == "xw" then some x.width
      else if n == "zw" then some z.width
      else if n == "xCap" then some x.capacity
      else if n == "zCap" then some z.capacity
      else none
    a := fun n => if n == "phi" then some r2_7c_phi else none
    r := fun n => if n == "x" then some x else if n == "z" then some z else none
    opaqueW := fun name args =>
      match name, args with
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q r2_7c_k then
        some (cramerCoeffFromPtsWidth r2_7c_k mv r2_7c_setup.pts r2_7c_setup.hpts ⟨l, h⟩)
      else none }

partial def r2_7c_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_7c_flatten a ++ r2_7c_flatten b
  | g => [g]

-- `n = 16` recurses (`phase_product`'s own recursive case, `nextWidth ops 16 16 < 16`)
-- — the two extra trailing ops don't change that, since `nextWidth`/
-- `reserveNeed` are computed from the same `addScaled`/adder-class ops
-- either way; the generous reserve margin absorbs whatever small change the
-- two extra ops make.
def r2_7c_x : ExtReg := ExtReg.withReserve (Reg.interval 0 16) (Reg.interval 16 100) (by decide)
def r2_7c_z : ExtReg := ExtReg.withReserve (Reg.interval 200 16) (Reg.interval 216 100) (by decide)

theorem r2_7c_hworkspace : SignedRecursiveWorkspaceOK r2_7c_ops r2_7c_x r2_7c_z :=
  ⟨by native_decide, by native_decide, by native_decide⟩

def r2_7c_real : LowGate :=
  lowerSignedPhaseProd r2_7c_k r2_7c_hk r2_7c_phi r2_7c_x r2_7c_z r2_7c_ops
    r2_7c_setup.pts r2_7c_setup.hpts

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_7c_doc "phase_product" (r2_7c_env r2_7c_ops r2_7c_x r2_7c_z) 50 with
      | .ok g => Reflect.lowGateAgrees g r2_7c_real
      | .error _ => false) = true := by
  native_decide

end Genericity_PhaseProduct_CustomTable

section Genericity_Qft_K3Standard

abbrev r2_7q3_k : Nat := 3
theorem r2_7q3_hk : 1 < r2_7q3_k := by decide
def r2_7q3_ops := (standardTableInstance r2_7q3_k r2_7q3_hk).ops

set_option maxHeartbeats 4000000 in
extract_ir_doc r2_7q3_doc k3Lowering

example : IR.Doc.wellFormed r2_7q3_doc = true := by native_decide

def r2_7q3_env (ops : Prog r2_7q3_k) (r xWork zWork : ExtReg) : IR.Env :=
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
      if h : l < q r2_7q3_k then
        some (cramerCoeffFromPtsWidth r2_7q3_k mv (standardLoweringSetup r2_7q3_k r2_7q3_hk).pts
          (standardLoweringSetup r2_7q3_k r2_7q3_hk).hpts ⟨l, h⟩)
      else none }

partial def r2_7q3_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_7q3_flatten a ++ r2_7q3_flatten b
  | g => [g]

def r2_7q3_r : ExtReg := ExtReg.withReserve (Reg.interval 0 4) (Reg.interval 4 2) (by decide)
theorem r2_7q3_hworkspace : QFTReserveOK r2_7q3_ops r2_7q3_r := ⟨by native_decide⟩
def r2_7q3_xWork : ExtReg := ExtReg.ofReg (qftXWork r2_7q3_ops r2_7q3_r)
def r2_7q3_zWork : ExtReg := ExtReg.ofReg (qftZWork r2_7q3_ops r2_7q3_r)
def r2_7q3_real : LowGate :=
  lowerQFT r2_7q3_k r2_7q3_hk r2_7q3_ops (standardLoweringSetup r2_7q3_k r2_7q3_hk).pts
    (standardLoweringSetup r2_7q3_k r2_7q3_hk).hpts r2_7q3_r r2_7q3_hworkspace

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_7q3_doc "qft" (r2_7q3_env r2_7q3_ops r2_7q3_r r2_7q3_xWork r2_7q3_zWork)
        100 with
      | .ok g => Reflect.lowGateAgrees g r2_7q3_real
      | .error _ => false) = true := by
  native_decide

end Genericity_Qft_K3Standard

-- Reuses `r2_7c_doc`/`r2_7c_setup` (`Genericity_PhaseProduct_CustomTable` above):
-- `buildDoc` extracts every template from one `setup` at once, so `qft`'s
-- own genericity is already checked by the same extraction — no second
-- `extract_ir_doc` needed.
section Genericity_Qft_CustomTable

def r2_7cq_env (ops : Prog r2_7c_k) (r xWork zWork : ExtReg) : IR.Env :=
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
      if h : l < q r2_7c_k then
        some (cramerCoeffFromPtsWidth r2_7c_k mv r2_7c_setup.pts r2_7c_setup.hpts ⟨l, h⟩)
      else none }

partial def r2_7cq_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_7cq_flatten a ++ r2_7cq_flatten b
  | g => [g]

def r2_7cq_r : ExtReg := ExtReg.withReserve (Reg.interval 0 4) (Reg.interval 4 2) (by decide)
theorem r2_7cq_hworkspace : QFTReserveOK r2_7c_ops r2_7cq_r := ⟨by native_decide⟩
def r2_7cq_xWork : ExtReg := ExtReg.ofReg (qftXWork r2_7c_ops r2_7cq_r)
def r2_7cq_zWork : ExtReg := ExtReg.ofReg (qftZWork r2_7c_ops r2_7cq_r)
def r2_7cq_real : LowGate := lowerQFT r2_7c_k r2_7c_hk r2_7c_ops
  r2_7c_setup.pts r2_7c_setup.hpts r2_7cq_r r2_7cq_hworkspace

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_7c_doc "qft" (r2_7cq_env r2_7c_ops r2_7cq_r r2_7cq_xWork r2_7cq_zWork)
        100 with
      | .ok g => Reflect.lowGateAgrees g r2_7cq_real
      | .error _ => false) = true := by
  native_decide

end Genericity_Qft_CustomTable

end Genericity

end Shor.Emit.Tests
