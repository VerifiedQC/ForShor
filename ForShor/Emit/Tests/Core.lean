import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: the JSON document, the extraction checks of the phase products

Header checks 1-15 (document round trip, negation anchors, `coeff_poly`, bundle, `phases`), then `pp_body`,
`naive_leaf`, `phase_product`, `naive_cleaf` and `cphase_product` against the real terms.

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

open Lean (Json)

def smallProgram : ShorOrderFindingProgram :=
  Reference.referenceProgramAt smallPolicy smallPolicy_admissible 0 smallInst

def smallJson : Json := emitProgram smallProgram (Json.mkObj [])

-- 1. The emitted document round-trips: the `gate_count` field extracted back
-- out of the JSON agrees with the value computed directly on the circuit.
example :
    ((smallJson.getObjVal? "gate_count").bind Json.getNat?).toOption
      =
    some (LowGate.gateCount shorGateCostModel smallProgram.circuit) := by
  native_decide

-- 1b. The document declares the expected schema.
example :
    ((smallJson.getObjVal? "schema").bind Json.getStr?).toOption = some "forshor.lowgate/v2" := by
  native_decide

/-- 2. Every `Angle` has a positive denominator (structural: `ℚ`'s invariant). -/
example (a : Angle) : 0 < a.den := a.pos

/-- 2b. Every register's physical qubit list is duplicate-free (structural:
`Reg`'s own `nodup` field, carried by construction). -/
example (r : Reg) : r.qubits.Nodup := r.nodup

/-- 3. The final submitted program is the reference program at the chosen
precision — documents that `standardLoweringSetup`/`referenceProgramAt` (what
the emitter calls) matches what `referenceShorImplementation` actually
submits. -/
example (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) :
    Reference.referenceSubmittedProgram P hP inst
      =
    Reference.referenceProgramAt P hP (Reference.referenceChosenPrecision inst.N) inst :=
  rfl

/-- The `k = 3` table as a one-band policy. -/
def k3Policy : ShorLoweringPolicy := standardPolicy 3 (by decide)

theorem k3Policy_admissible : k3Policy.Admissible :=
  standardPolicy_admissible 3 (by decide)

def k3Program : ShorOrderFindingProgram :=
  Reference.referenceProgramAt k3Policy k3Policy_admissible 0 smallInst

example : 0 < LowGate.gateCount shorGateCostModel k3Program.circuit := by native_decide

#eval LowGate.gateCount shorGateCostModel k3Program.circuit

-- 5. `emitProgram`'s new `resources`/`max_qubit_index` fields round-trip.
example :
    ((smallJson.getObjVal? "max_qubit_index").bind Json.getNat?).toOption
      = some (((LowGate.usedQubits smallProgram.circuit).sup id : ℕ)) := by
  native_decide

example : (smallJson.getObjVal? "resources").toOption.isSome := by native_decide

-- 5b. The negation method (swap 002): every document names the method its resource figures are priced
-- under, `oneQubit` unless asked, and the two methods charge a `Negate` differently. The closed forms are
-- the ones in `Framework/Gatecount/ResourceModel.lean`, checked by the kernel (no compiled evaluator).
example : negationMethodStr .oneQubit = "oneQubit" := rfl
example : negationMethodStr .scratch = "scratch" := rfl

-- `scratch` at width 8: x = 3w-4, cnot = 5w-7, toffoli = 2w-3, clean ancillas w+1 (the pre-swap charge).
example : negateChargeAt .scratch 8 = { x := 20, cnot := 33, toffoli := 13, cleanAnc := 9 } := by decide +kernel
-- `oneQubit` at width 8 (even): x = 5w-3, cnot = 17w-22, toffoli = 12w-28, one clean ancilla.
example : negateChargeAt .oneQubit 8 = { x := 37, cnot := 114, toffoli := 68, cleanAnc := 1 } := by decide +kernel
-- ... and at 9 (odd): x = 5w+1, cnot = 17w-5, toffoli = 10w-18.
example : negateChargeAt .oneQubit 9 = { x := 46, cnot := 148, toffoli := 72, cleanAnc := 1 } := by decide +kernel
example : negateChargeAt .scratch 9 = { x := 23, cnot := 38, toffoli := 15, cleanAnc := 10 } := by decide +kernel
-- the benchmark width
example : negateChargeAt .scratch 2048 =
    { x := 6140, cnot := 10233, toffoli := 4093, cleanAnc := 2049 } := by decide +kernel
example : negateChargeAt .oneQubit 2048 =
    { x := 10237, cnot := 34794, toffoli := 24548, cleanAnc := 1 } := by decide +kernel
example : negateChargeAt .scratch 2048 ≠ negateChargeAt .oneQubit 2048 := by decide +kernel

-- The two methods emit different `negate` charges, and the emitted `negation` field and `resources` carry them.
#eval show IO Unit from do
  let one := emitProgram smallProgram (Json.mkObj [])
  let scr := emitProgram smallProgram (Json.mkObj []) .scratch
  let field (j : Json) (k : String) : String :=
    match j.getObjVal? k with | .ok v => v.compress | .error _ => "<missing>"
  unless field one "negation" == "\"oneQubit\"" do throw (IO.userError "default document is not oneQubit")
  unless field scr "negation" == "\"scratch\"" do throw (IO.userError "scratch document is not scratch")
  unless field one "resources" != field scr "resources" do
    throw (IO.userError "the two methods emit the same resources")
  unless field one "circuit" == field scr "circuit" do
    throw (IO.userError "the method changed the circuit")
  -- `gate_count` is priced under the document's own method: it is the total of its `resources`
  let nat (j : Json) (k : String) : Nat := ((j.getObjVal? k).bind Json.getNat?).toOption.getD 0
  let total (j : Json) : Nat := match j.getObjVal? "resources" with
    | .ok r => ["h", "x", "cnot", "toffoli", "rz"].foldl (fun a k => a + nat r k) 0
    | .error _ => 0
  unless 0 < total one && nat one "gate_count" == total one do
    throw (IO.userError "oneQubit gate_count is not the total of its resources")
  unless 0 < total scr && nat scr "gate_count" == total scr do
    throw (IO.userError "scratch gate_count is not the total of its resources")
  -- the default document is priced exactly as `shorGateResourceModel` prices it
  unless field one "resources" ==
      (gateResourcesJson (LowGate.resources shorGateResourceModel smallProgram.circuit)).compress do
    throw (IO.userError "default resources differ from shorGateResourceModel")
  IO.println s!"negation anchors: oneQubit resources {field one "resources"}; scratch resources {field scr "resources"}"

#eval (negateChargeJson .scratch).compress
#eval (negateChargeJson .oneQubit).compress

-- 6 is gone: it checked a second kind of table source at run time, and a
-- table is now a `ShorLoweringSetup` whose own fields are those conditions.
-- `r2_7c_setup` below is what exercises a non-canonical table, and it
-- discharges them by `native_decide` into proof terms rather than a Boolean.

-- 7. `check1_inverseOf`/`check2_agreesWithCramer` succeed for `k = 2, 3` at a
-- small `mMax`, on the standard table (Gauss-Jordan `M⁻¹` agrees with the
-- compiler's own `cramerCoeffFromPtsWidth`).
def k2StdInst : TableInstance 2 := standardTableInstance 2 (by decide)
def k3StdInst : TableInstance 3 := standardTableInstance 3 (by decide)

example :
    (match coeffInverse 2 k2StdInst.points k2StdInst.hlen with
      | some inv => check1_inverseOf (coeffMatrix 2 k2StdInst.points k2StdInst.hlen) inv
      | none => false) = true := by
  native_decide

example :
    (match coeffInverse 3 k3StdInst.points k3StdInst.hlen with
      | some inv => check1_inverseOf (coeffMatrix 3 k3StdInst.points k3StdInst.hlen) inv
      | none => false) = true := by
  native_decide

example :
    (match coeffInverse 2 k2StdInst.points k2StdInst.hlen with
      | some inv => check2_agreesWithCramer inv 2 k2StdInst.points k2StdInst.hlen 6
      | none => false) = true := by
  native_decide

-- 7b. The compiler's Gauss-Jordan weights (`gjCoeffFromPts`, the compiled
-- form of `cramerCoeffFromPts`) on the `k = 2` canonical points at `b = 4`:
-- the weights solve `Mᵀ c = (1, 4, 16)` for the rows `[1,0,0]`, `[1,-1,1]`,
-- `[1,1,1]`, i.e. `c = (-15, 6, 10)`. Stated on `gjCoeffFromPts` directly so
-- the test is of the eliminator's output.
example :
    List.ofFn (gjCoeffFromPts 2 (ptsToFin 2 [Operations.Point.int 0, Operations.Point.int (-1), Operations.Point.int 1] rfl) 4)
      = [-15, 6, 10] := by
  native_decide

-- 7c. On the standard `k = 5` table the elimination succeeds and the
-- re-multiplication verifies, so the weights come from the verified inverse
-- and not from the Cramer fallback; and `check2`, which evaluates
-- `cramerCoeffFromPtsWidth` on every row at every `m`, agrees.
def k5StdInst : TableInstance 5 := standardTableInstance 5 (by decide)

example :
    (match gaussJordanInverseRows (q 5) (matrixToRows (coeffMatrix 5 k5StdInst.points k5StdInst.hlen)) with
      | some inv => isRightInverseRows (coeffMatrix 5 k5StdInst.points k5StdInst.hlen) inv
      | none => false) = true := by
  native_decide

example :
    (match coeffInverse 5 k5StdInst.points k5StdInst.hlen with
      | some inv => check2_agreesWithCramer inv 5 k5StdInst.points k5StdInst.hlen 4
      | none => false) = true := by
  native_decide

-- 8. The `bundle` document has `schema = "forshor.emit/v1"` and `n_free = true`.
-- `buildBundleCore` (the pure sections only — `template` needs `IO` and is
-- checked at run time via the `forshor_emit bundle`/`template` invocations
-- instead).
example :
    (match buildBundleCore 2 (by decide) 6 10 false with
      | .ok json =>
          decide (((json.getObjVal? "schema").bind Json.getStr?).toOption = some "forshor.emit/v1") &&
          decide (((json.getObjVal? "n_free").bind Json.getBool?).toOption = some true)
      | .error _ => false) = true := by
  native_decide

-- 9/10/11 are absent: the extraction sections below check the *extracted*
-- `Doc` directly against the real term, and `Reflect.Verify`'s run-time
-- `instantiate_eq_real` check covers `pp`/`cpp`/`qft` themselves.
-- `buildPP`/`buildCPP`/`buildQFT`/`buildBundle`/`buildTemplateDoc` all need
-- `IO` (the extractor's environment reload), so they are not
-- `native_decide`-testable; they are exercised by `lake exe forshor_emit`
-- instead.

-- 13. Every named section (`sectionNames`) is buildable standalone and
-- carries its own name as a top-level key, for `k = 2`.
example :
    sectionNames.all (fun s =>
      match buildSection s 2 (by decide) 6 10 false with
      | .ok json => (json.getObjVal? s).toOption.isSome
      | .error _ => false) = true := by
  native_decide

-- 14. `phases` prints exactly `q k` lines for `k = 2, 3`.
example : (buildPhases 2 8 1 8).toOption.map List.length = some (q 2) := by native_decide
example : (buildPhases 3 8 1 8).toOption.map List.length = some (q 3) := by native_decide

-- 15. `pp_body`, extracted
-- by reflection (`extract_ir_doc`, pinning a `Doc` at build time) and
-- `instantiateGate`'d at a concrete `k = 2`, standard table, `x`/`z` both
-- width 4 with enough reserve that `targetSignedLayoutState`'s growth to
-- `commonNeededWidth (scanNeededWidths x z ops) = 7` is not truncated,
-- agrees with `compileOpsToSignedGate` itself — flattened first (raw `Gate`
-- `BEq` compares tree shape, and `Gate.seq` bracketing differs harmlessly
-- between the two sides; same convention as `check1_annotatedEqFlat`).
section PpBody

-- `BEq Shor.Gate`/`BEq Shor.LowGate` are derived once in `Reflect/Verify.lean`
-- (imported transitively via `Symbolic.Bundle`), reused here and throughout.

set_option maxHeartbeats 1000000 in
extract_ir_doc_with_pp_body pp_body_doc_k2 smallLowering

abbrev r2_1_k : Nat := 2
theorem r2_1_hk : 1 < r2_1_k := by decide
def r2_1_ops := (standardTableInstance r2_1_k r2_1_hk).ops

def r2_1_x : ExtReg := ExtReg.withReserve (Reg.interval 0 4) (Reg.interval 4 12) (by decide)
def r2_1_z : ExtReg := ExtReg.withReserve (Reg.interval 16 4) (Reg.interval 20 12) (by decide)

def r2_1_xBudget : ReserveBudget r2_1_x r2_1_k :=
  ReserveBudget.ofRequirements (by decide) (fun _ => 5)

def r2_1_zBudget : ReserveBudget r2_1_z r2_1_k :=
  ReserveBudget.ofRequirements (by decide) (fun _ => 5)

def r2_1_xSplit : PhaseSplitLayout r2_1_x r2_1_k (phaseLimbWidth r2_1_x r2_1_z r2_1_k) :=
  PhaseSplitLayout.ofBudget r2_1_x r2_1_k (phaseLimbWidth r2_1_x r2_1_z r2_1_k) r2_1_xBudget

def r2_1_zSplit : PhaseSplitLayout r2_1_z r2_1_k (phaseLimbWidth r2_1_x r2_1_z r2_1_k) :=
  PhaseSplitLayout.ofBudget r2_1_z r2_1_k (phaseLimbWidth r2_1_x r2_1_z r2_1_k) r2_1_zBudget

def r2_1_layout : Gate.PhaseProductLayout r2_1_x r2_1_z r2_1_k :=
  { xSplit := r2_1_xSplit, zSplit := r2_1_zSplit }

def r2_1_m : Nat := phaseLimbWidth r2_1_x r2_1_z r2_1_k

def r2_1_coeffFn : Fin (q r2_1_k) → ℚ :=
  cramerCoeffFromPtsWidth r2_1_k r2_1_m (standardLoweringSetup r2_1_k r2_1_hk).pts
    (standardLoweringSetup r2_1_k r2_1_hk).hpts

def r2_1_phi : Angle := (1 : ℚ) / 4

def r2_1_real : Gate :=
  compileOpsToSignedGate r2_1_k r2_1_hk r2_1_phi r2_1_x r2_1_z r2_1_layout r2_1_coeffFn r2_1_ops

def r2_1_env : IR.Env :=
  { w := fun n =>
      if n == "xw" then some r2_1_x.width
      else if n == "zw" then some r2_1_z.width
      else none
    a := fun n => if n == "phi" then some r2_1_phi else none
    r := fun n =>
      if n == "x" then some r2_1_x
      else if n == "z" then some r2_1_z
      else if n == "x0R" then some (ExtReg.ofReg (r2_1_xBudget.childReserve 0))
      else if n == "x1R" then some (ExtReg.ofReg (r2_1_xBudget.childReserve 1))
      else if n == "z0R" then some (ExtReg.ofReg (r2_1_zBudget.childReserve 0))
      else if n == "z1R" then some (ExtReg.ofReg (r2_1_zBudget.childReserve 1))
      else none
    opaqueW := fun name args =>
      if name == "nextWidth" then
        match args with
        | [xw, zw] => some (RecursivePhaseWorkspace.nextWidth r2_1_ops xw zw)
        | _ => none
      else none
    coeff := fun l m =>
      if m == r2_1_m then
        if h : l < q r2_1_k then some (r2_1_coeffFn ⟨l, h⟩) else none
      else none }

/-- Flatten nested `Gate.seq`, dropping `Gate.id` — the `Gate` analogue of
`LowGate.flattenSeq`. -/
partial def r2_1_flatten : Gate → List Gate
  | .id => []
  | .seq a b => r2_1_flatten a ++ r2_1_flatten b
  | g => [g]

example :
    (match IR.instantiateGate pp_body_doc_k2 "pp_body" r2_1_env 10 with
      | .ok g => Reflect.gateAgrees g r2_1_real
      | .error _ => false) = true := by
  native_decide

end PpBody

-- 16. `naive_leaf`
-- (`LowGate.Naive_SignedPhaseProd`) needs no `k`/table and so no
-- `extract_ir_doc` pinning either — `Reflect/Targets.lean`'s
-- `naiveLeafTemplate` is already a plain `def`, hand-specified rather than
-- reflected (`naiveSignedPhaseGates`'s double loop is recursion over a
-- symbolic-length list, which no equation lemma turns into a visible loop
-- the way `.eq_1` does `WellFounded.fix`); what makes it trustworthy is
-- this check, not the hand-transcription. `instantiate` agrees with the
-- real term at six different `(xw, zw)` pairs covering widths 1..6 on both
-- sides.
section NaiveLeaf

open Shor.Reflect in
def r2_3_doc : IR.Doc :=
  { templates := [naiveLeafTemplate], opaqueFns := [], entry := "naive_leaf" }

def r2_3_check (xw zw : Nat) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 xw)
  let z := ExtReg.ofReg (Reg.interval xw zw)
  let phi : Angle := (3 : ℚ) / 7
  let real := LowGate.Naive_SignedPhaseProd phi x z
  let env : IR.Env :=
    { w := fun n => if n == "xw" then some xw else if n == "zw" then some zw else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n => if n == "x" then some x else if n == "z" then some z else none
      opaqueW := fun _ _ => none, coeff := fun _ _ => none }
  match IR.instantiate r2_3_doc "naive_leaf" env 10 with
  | .ok g => lowGateJson g == lowGateJson real
  | .error _ => false

example : IR.Doc.wellFormed r2_3_doc = true := by native_decide

example :
    [r2_3_check 1 4, r2_3_check 2 3, r2_3_check 3 2, r2_3_check 4 1, r2_3_check 5 6,
      r2_3_check 6 5] = [true, true, true, true, true, true] := by
  native_decide

end NaiveLeaf

-- 17. `phase_product`
-- (`Shor.standardSignedPhaseLoweringPlan` + `Shor.lowerGateRec`), checked
-- against `IR.instantiate` at `n = 8` (base — `nextWidth ops 8 8 = 9 ≥ 8`,
-- so the guard is false and the real term is
-- `LowGate.Naive_SignedPhaseProd`) and `n = 16` (recurses once —
-- `nextWidth ops 16 16 = 13 < 16`, `reserveNeed ops 16 16 = (72, 72)`, so
-- 100 qubits of reserve on each side is enough). `buildDoc` (`Driver.lean`)
-- now bundles `phase_product` and `naive_leaf` together with `pp_body` —
-- `phase_product`'s base case is a `Node.call` to `naive_leaf`, so a `Doc`
-- with one but not the other is never `wellFormed`.
section PhaseProduct

abbrev r2_2_k : Nat := 2
theorem r2_2_hk : 1 < r2_2_k := by decide
def r2_2_ops := (standardTableInstance r2_2_k r2_2_hk).ops
def r2_2_phi : Angle := (1 : ℚ) / 4

set_option maxHeartbeats 1000000 in
extract_ir_doc r2_2_doc smallLowering

example : IR.Doc.wellFormed r2_2_doc = true := by native_decide

-- `coeff` is *not* keyed to one fixed `m`: `Env.call` (`IR/Instantiate.lean`)
-- carries `opaqueW`/`coeff` unchanged into a recursive `call`'s own
-- environment, and the child level's own `m` (`phaseLimbWidth` at the
-- child's, smaller, widths) genuinely differs from the top level's — so
-- `coeff` recomputes `cramerCoeffFromPtsWidth` at whatever `m` it is asked
-- for, exactly like `loweringPhaseCoeff` itself does for any `x`/`z`,
-- rather than checking a single fixed `m` (which would only ever match the
-- outermost call and silently error every recursive one).
def r2_2_env (ops : Prog r2_2_k) (x z : ExtReg) : IR.Env :=
  { w := fun n =>
      if n == "xw" then some x.width
      else if n == "zw" then some z.width
      else if n == "xCap" then some x.capacity
      else if n == "zCap" then some z.capacity
      else none
    a := fun n => if n == "phi" then some r2_2_phi else none
    r := fun n => if n == "x" then some x else if n == "z" then some z else none
    opaqueW := fun name args =>
      match name, args with
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q r2_2_k then
        some (cramerCoeffFromPtsWidth r2_2_k mv (standardLoweringSetup r2_2_k r2_2_hk).pts
          (standardLoweringSetup r2_2_k r2_2_hk).hpts ⟨l, h⟩)
      else none }

partial def r2_2_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_2_flatten a ++ r2_2_flatten b
  | g => [g]

section PhaseProduct_Base

def r2_2b_x : ExtReg := ExtReg.ofReg (Reg.interval 0 8)
def r2_2b_z : ExtReg := ExtReg.ofReg (Reg.interval 100 8)

theorem r2_2b_hworkspace : SignedRecursiveWorkspaceOK r2_2_ops r2_2b_x r2_2b_z :=
  ⟨by decide, by native_decide, by native_decide⟩

def r2_2b_real : LowGate :=
  lowerGateRec (standardSignedPhaseLoweringPlan r2_2_k r2_2_hk r2_2_phi r2_2b_x r2_2b_z r2_2_ops
    (standardLoweringSetup r2_2_k r2_2_hk).pts (standardLoweringSetup r2_2_k r2_2_hk).hpts)

set_option maxHeartbeats 1000000 in
example :
    (match IR.instantiate r2_2_doc "phase_product" (r2_2_env r2_2_ops r2_2b_x r2_2b_z) 50 with
      | .ok g => Reflect.lowGateAgrees g r2_2b_real
      | .error _ => false) = true := by
  native_decide

end PhaseProduct_Base

section PhaseProduct_Rec

def r2_2r_x : ExtReg := ExtReg.withReserve (Reg.interval 0 16) (Reg.interval 16 100) (by decide)
def r2_2r_z : ExtReg := ExtReg.withReserve (Reg.interval 200 16) (Reg.interval 216 100) (by decide)

theorem r2_2r_hworkspace : SignedRecursiveWorkspaceOK r2_2_ops r2_2r_x r2_2r_z :=
  ⟨by native_decide, by native_decide, by native_decide⟩

def r2_2r_real : LowGate :=
  lowerGateRec (standardSignedPhaseLoweringPlan r2_2_k r2_2_hk r2_2_phi r2_2r_x r2_2r_z r2_2_ops
    (standardLoweringSetup r2_2_k r2_2_hk).pts (standardLoweringSetup r2_2_k r2_2_hk).hpts)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_2_doc "phase_product" (r2_2_env r2_2_ops r2_2r_x r2_2r_z) 50 with
      | .ok g => Reflect.lowGateAgrees g r2_2r_real
      | .error _ => false) = true := by
  native_decide

end PhaseProduct_Rec

end PhaseProduct

-- 18. `naive_cleaf` (controlled counterpart of `naive_leaf`):
-- `LowGate.Naive_CSignedPhaseProd`'s
-- own double loop, `CCPhase` instead of `CPhase`, `ctrl` a single-qubit
-- register parameter per `IR/Instantiate.lean`'s `buildLowGate` convention.
-- `instantiate` agrees with the real term at the same six `(xw, zw)` pairs
-- `naive_leaf` used, plus a fixed `ctrl` qubit disjoint from both `x`/`z`.
section NaiveCLeaf

open Shor.Reflect in
def r2_4nc_doc : IR.Doc :=
  { templates := [naiveCLeafTemplate], opaqueFns := [], entry := "naive_cleaf" }

def r2_4nc_check (xw zw : Nat) : Bool :=
  let ctrl := ExtReg.ofReg (Reg.interval 1000 1)
  let x := ExtReg.ofReg (Reg.interval 0 xw)
  let z := ExtReg.ofReg (Reg.interval xw zw)
  let phi : Angle := (3 : ℚ) / 7
  let real := LowGate.Naive_CSignedPhaseProd 1000 phi x z
  let env : IR.Env :=
    { w := fun n => if n == "xw" then some xw else if n == "zw" then some zw else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n =>
        if n == "ctrl" then some ctrl
        else if n == "x" then some x
        else if n == "z" then some z
        else none
      opaqueW := fun _ _ => none, coeff := fun _ _ => none }
  match IR.instantiate r2_4nc_doc "naive_cleaf" env 10 with
  | .ok g => lowGateJson g == lowGateJson real
  | .error _ => false

example : IR.Doc.wellFormed r2_4nc_doc = true := by native_decide

example :
    [r2_4nc_check 1 4, r2_4nc_check 2 3, r2_4nc_check 3 2, r2_4nc_check 4 1, r2_4nc_check 5 6,
      r2_4nc_check 6 5] = [true, true, true, true, true, true] := by
  native_decide

end NaiveCLeaf

-- 19. `cphase_product` (controlled counterpart of `phase_product`):
-- `standardCSignedPhaseLoweringPlan`
-- + `lowerGateRec`, checked at `n = 8` (base) and `n = 16` (recurses) —
-- same widths, same `reserveNeed`/`nextWidth` values as `phase_product`, since `ctrl`
-- plays no part in the layout/reserve bookkeeping, only in which qubit the
-- phase leaves are controlled by. `ctrl` is a fixed qubit disjoint from
-- both `x`/`z`'s complete ranges (`CtrlDisjoint`).
section CPhaseProduct

abbrev r2_4_k : Nat := 2
theorem r2_4_hk : 1 < r2_4_k := by decide
def r2_4_ops := (standardTableInstance r2_4_k r2_4_hk).ops
def r2_4_phi : Angle := (1 : ℚ) / 4
def r2_4_ctrlIdx : Nat := 1000

set_option maxHeartbeats 1000000 in
extract_ir_doc r2_4_doc smallLowering

def r2_4_env (ops : Prog r2_4_k) (ctrl x z : ExtReg) : IR.Env :=
  { w := fun n =>
      if n == "xw" then some x.width
      else if n == "zw" then some z.width
      else if n == "xCap" then some x.capacity
      else if n == "zCap" then some z.capacity
      else none
    a := fun n => if n == "phi" then some r2_4_phi else none
    r := fun n =>
      if n == "ctrl" then some ctrl
      else if n == "x" then some x
      else if n == "z" then some z
      else none
    opaqueW := fun name args =>
      match name, args with
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed ops xw zw).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q r2_4_k then
        some (cramerCoeffFromPtsWidth r2_4_k mv (standardLoweringSetup r2_4_k r2_4_hk).pts
          (standardLoweringSetup r2_4_k r2_4_hk).hpts ⟨l, h⟩)
      else none }

partial def r2_4_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_4_flatten a ++ r2_4_flatten b
  | g => [g]

def r2_4_ctrl : ExtReg := ExtReg.ofReg (Reg.interval r2_4_ctrlIdx 1)

section CPhaseProduct_Base

def r2_4b_x : ExtReg := ExtReg.ofReg (Reg.interval 0 8)
def r2_4b_z : ExtReg := ExtReg.ofReg (Reg.interval 100 8)

theorem r2_4b_hworkspace : CSignedRecursiveWorkspaceOK r2_4_ops r2_4_ctrlIdx r2_4b_x r2_4b_z :=
  { owned_disjoint := by decide
    x_reserve_sufficient := by native_decide
    z_reserve_sufficient := by native_decide
    control_disjoint := by decide }

def r2_4b_real : LowGate :=
  lowerGateRec (standardCSignedPhaseLoweringPlan r2_4_k r2_4_hk r2_4_ctrlIdx r2_4_phi r2_4b_x
    r2_4b_z r2_4_ops
    (standardLoweringSetup r2_4_k r2_4_hk).pts (standardLoweringSetup r2_4_k r2_4_hk).hpts)

set_option maxHeartbeats 1000000 in
example :
    (match IR.instantiate r2_4_doc "cphase_product" (r2_4_env r2_4_ops r2_4_ctrl r2_4b_x r2_4b_z)
        50 with
      | .ok g => Reflect.lowGateAgrees g r2_4b_real
      | .error _ => false) = true := by
  native_decide

end CPhaseProduct_Base

section CPhaseProduct_Rec

def r2_4r_x : ExtReg := ExtReg.withReserve (Reg.interval 0 16) (Reg.interval 16 100) (by decide)
def r2_4r_z : ExtReg := ExtReg.withReserve (Reg.interval 200 16) (Reg.interval 216 100) (by decide)

theorem r2_4r_hworkspace : CSignedRecursiveWorkspaceOK r2_4_ops r2_4_ctrlIdx r2_4r_x r2_4r_z :=
  { owned_disjoint := by native_decide
    x_reserve_sufficient := by native_decide
    z_reserve_sufficient := by native_decide
    control_disjoint := by native_decide }

def r2_4r_real : LowGate :=
  lowerGateRec (standardCSignedPhaseLoweringPlan r2_4_k r2_4_hk r2_4_ctrlIdx r2_4_phi r2_4r_x
    r2_4r_z r2_4_ops
    (standardLoweringSetup r2_4_k r2_4_hk).pts (standardLoweringSetup r2_4_k r2_4_hk).hpts)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_4_doc "cphase_product" (r2_4_env r2_4_ops r2_4_ctrl r2_4r_x r2_4r_z)
        50 with
      | .ok g => Reflect.lowGateAgrees g r2_4r_real
      | .error _ => false) = true := by
  native_decide

end CPhaseProduct_Rec

end CPhaseProduct

end Shor.Emit.Tests
