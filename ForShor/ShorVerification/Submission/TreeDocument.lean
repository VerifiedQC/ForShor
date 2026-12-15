import ForShor.ShorVerification.Implementation.PhaseProduct.Tree

/-!
# The printed document of a tree submission, and its price

Repo-owned; nothing here is edited by a submitter.

* `TreeDoc.raw` is the submission as plain data with decidable equality:
  thresholds, arities, points, operations, the two policy options, and the
  tree in preorder. The checker prints it and then has the kernel prove that
  what it printed *is* `raw` of the submitted object, so the published
  document is bound to the checked one by a theorem, not by trust in a printer.
* `TreeDoc.cost` prices a tree by a recurrence on operand widths, in the policy's own
  resource model, without building a circuit. See the Price section for what it
  assumes and how it is cross-checked. It is evaluated, never proved.
-/

namespace Shor.TreeDoc

open Operations

/-! ## Plain data -/

def rawOp {k : ℕ} : valid_ops k → List ℕ
  | .shiftL i n => [0, i.val, n]
  | .shiftR i n => [1, i.val, n]
  | .negate i => [2, i.val]
  | .addScaled dst src negSrc shift => [3, dst.val, src.val, if negSrc then 1 else 0, shift]
  | .phaseProduct i => [4, i.val]

def rawPoint : Point → Bool × ℤ
  | .int z => (false, z)
  | .frac m => (true, m)

/-- Preorder: `[0]` leaf, `[1]` bands, `2 :: band :: arity :: children…`. -/
def rawTree : ShorLoweringTree → List ℕ
  | .leaf => [0]
  | .bands => [1]
  | .node band arity children =>
      [2, band, arity] ++ (List.finRange arity).flatMap fun i => rawTree (children i)

structure RawBand where
  threshold : ℕ
  k : ℕ
  points : List (Bool × ℤ)
  ops : List (List ℕ)
  deriving DecidableEq

structure Raw where
  bands : List RawBand
  exactWidths : Bool
  scratchNegation : Bool
  tree : List ℕ
  deriving DecidableEq

def raw (s : ShorTreeSubmission) : Raw where
  bands := s.bands.bands.map fun b =>
    { threshold := b.1, k := b.2.k, points := b.2.pts.map rawPoint, ops := b.2.ops.map rawOp }
  exactWidths := s.bands.widthRule == .exact
  scratchNegation := s.bands.negation == .scratch
  tree := rawTree s.tree

/-! ## Price

Three evaluators of the same quantity, from cheapest to most literal.

1. `cost` is a recurrence on operand widths alone:
   `cost(node T children, w) = step(T, w) + Σₗ cost(childrenₗ, c_l)`,
   where `step` is the arithmetic of one level at the common width `W_T(w)`,
   `c_l = checkpointWidth … l` is the width checkpoint `l` hands its child
   (the exact signed width of the row held there, at most `W_T(w)`) and `l`
   runs over the `2k - 1` checkpoints of `T`, each counted once. This is the
   price. Below a `bands` tree every child still has the common width.
2. `planResources` walks the actual lowering plan on concrete registers.
3. `LowGate.resources` of the lowered gate counts the built circuit.

(2) departs from (3) only at the schoolbook leaf, where it uses the closed
form `2·wx·wz` CNOT and `3·wx·wz` rotations instead of enumerating `wx·wz`
controlled phases; that assumes the operands share no qubit. (1) departs from
(2) by assuming the policy's resource model reads registers only through
their widths. Neither assumption is proved here. The executable prints all
three where asked, so they can be compared at any width small enough to build.
-/

open RecursivePhaseWorkspace (nextWidthBy immediateXNeedBy immediateZNeedBy)

/-- The schoolbook leaf on operands of the given widths that share no qubit:
one controlled phase per bit pair, each two CNOTs and three rotations. -/
def leafAt (wx wz : ℕ) : GateResources :=
  { cnot := 2 * wx * wz, rz := 3 * wx * wz }

/-- `m` sequential copies. Peak ancillas do not add. -/
def scale (m : ℕ) (r : GateResources) : GateResources :=
  { h := m * r.h, x := m * r.x, cnot := m * r.cnot, toffoli := m * r.toffoli, rz := m * r.rz,
    cleanAnc := if m = 0 then 0 else r.cleanAnc }

/-- Resources of the circuit a plan lowers to, with the uncontrolled
schoolbook leaves priced by `leaf`. -/
def planResourcesWith (M : LowGateResourceModel) (leaf : ExtReg → ExtReg → GateResources)
    {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : GateResources :=
  match plan with
  | .id _ => {}
  | .seq left right =>
      GateResources.seq (planResourcesWith M leaf left) (planResourcesWith M leaf right)
  | .H _ _ => { h := 1 }
  | .X _ _ => { x := 1 }
  | .ShiftL _ r n => M.shiftL r n
  | .ShiftR _ r n => M.shiftR r n
  | .Negate _ r => M.negate r
  | .AddScaled _ dst src negSrc shift => M.addScaled dst src negSrc shift
  | .zeroExtend _ r n => M.zeroExtend r n
  | .signExtend _ r n => M.signExtend r n
  | .zeroDealloc _ r n => M.zeroDealloc r n
  | .signDealloc _ r n => M.signDealloc r n
  | .RadixReverse _ r m => M.radixReverse r m
  | .signedBase _ x z => leaf x z
  | .signedStep _ _ _ _T _layout child => planResourcesWith M leaf child
  | .cSignedBase ctrl phi x z => LowGate.resources M (LowGate.Naive_CSignedPhaseProd ctrl phi x z)
  | .cSignedStep _ _ _ _ _T _layout child => planResourcesWith M leaf child
  | .signedVia _ _ _ _ _ child => planResourcesWith M leaf child
  | .cSignedVia _ _ _ _ _ _ child => planResourcesWith M leaf child
  | .CNOT _ c t => LowGate.resources M (LowGate.CNOT c t)
  | .Toffoli _ c₁ c₂ t => LowGate.resources M (LowGate.Toffoli c₁ c₂ t)
  | .signedBy _ _ _ _ child => planResourcesWith M leaf child
  | .cSignedBy _ _ _ _ _ child => planResourcesWith M leaf child

/-- Evaluator (2): the plan walked on its real registers. -/
def planResources (M : LowGateResourceModel) {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : GateResources :=
  planResourcesWith M (fun x z => leafAt x.width z.width) plan

/-- Disjointness of two concrete registers is a finite check. Local, so that it cannot
collide with the instance of the same content in `Emit/Lower/Decide.lean`. -/
local instance (a b : Reg) : Decidable (Disjoint a b) := by
  unfold Disjoint List.Disjoint
  infer_instance

local instance (x z : ExtReg) : Decidable (ExtReg.OwnedDisjoint x z) := by
  unfold ExtReg.OwnedDisjoint List.Disjoint
  infer_instance

/-- Operands of widths `wx`, `wz` with reserves of the given sizes: `x` on
qubits `[0, wx)`, `z` on `[wx, wx + wz)`, then the two reserves. -/
def operandsOf (wx wz : ℕ) (need : ℕ × ℕ) : Except String (ExtReg × ExtReg) :=
  let xa := Reg.interval 0 wx
  let za := Reg.interval wx wz
  let xr := Reg.interval (wx + wz) need.1
  let zr := Reg.interval (wx + wz + need.1) need.2
  if hx : Disjoint xa xr then
    if hz : Disjoint za zr then
      .ok (ExtReg.withReserve xa xr hx, ExtReg.withReserve za zr hz)
    else .error "internal: z active/reserve overlap"
  else .error "internal: x active/reserve overlap"

/-- Number of checkpoints a table places on register slot `i`. Used by the
width-keyed recursion, where every checkpoint has the same continuation. -/
def checkpoints {k : ℕ} (ops : Prog k) (i : Fin k) : ℕ :=
  (ops.filter fun op => match op with
    | .phaseProduct j => j == i
    | _ => false).length

/-- The same layout state with every slot computed once. A `LayoutState` is a
pair of functions, and the slots of a step are derived from the split layout
on every call; the plan builders read a slot at every operation. -/
def tabulate {k : ℕ} (st : LayoutState k) : LayoutState k :=
  let xs := ((List.finRange k).map st.xslot).toArray
  let zs := ((List.finRange k).map st.zslot).toArray
  { xslot := fun i => match xs[i.val]? with
      | some r => r
      | none => st.xslot i
    zslot := fun i => match zs[i.val]? with
      | some r => r
      | none => st.zslot i }

/-- The arithmetic of one recursive step of `T` on operands of widths `wx`,
`wz` whose register slot `i` needs reserve `need i`: allocation, the table's
operations, deallocation. Its phase-product leaves are not counted.

These are the three pieces of `Policy.stepPlan`, built by the same builders on
tabulated copies of its source and target layout states (equal slot by slot),
so the walk reads each slot once instead of once per operation. -/
def stepArithmetic (P : ShorLoweringPolicy) (T : ToomCookTable) (wx wz : ℕ)
    (need : Fin T.k → ℕ × ℕ) : Except String GateResources := do
  let total : ℕ × ℕ :=
    (immediateXNeedBy P.widthRule T.ops wx wz + ((List.finRange T.k).map fun i => (need i).1).sum,
     immediateZNeedBy P.widthRule T.ops wx wz + ((List.finRange T.k).map fun i => (need i).2).sum)
  let (x, z) ← operandsOf wx wz total
  -- Evaluate each child's need once: the layout reads it many times.
  let needs := (List.finRange T.k).map need
  let layout := Tree.stepLayout P.widthRule T x z (fun i => needs.getD i.val (0, 0))
  let src0 : LayoutState T.k := initSignedLayoutState layout
  let src := tabulate src0
  let dst := tabulate (targetSignedLayoutState src0 (neededWidthsBy P.widthRule x z T.ops))
  let M := P.resourceModel
  let noLeaf : ExtReg → ExtReg → GateResources := fun _ _ => {}
  let alloc := planResourcesWith M noLeaf (planCompileSignedAllocations (P := P) 0 src dst)
  let body := planResourcesWith M noLeaf
    (planCompileAnnotatedOpsToSignedGateAux (P := P) (hk := T.hk) 0 (1 / 3 : ℚ) (fun _ => 0) dst
      (fun _ theta => PhaseLoweringPlan.signedBase theta _ _) (annotatePhaseTermsAux T.k 0 T.ops))
  let dealloc := planResourcesWith M noLeaf (planCompileSignedDeallocations (P := P) 0 src dst)
  pure (GateResources.seq alloc (GateResources.seq body dealloc))

/-- Resources and leaf count of the width-keyed recursion, on widths. `fuel`
bounds the depth; every level strictly shrinks the width, so `max wx wz + 1`
is always enough. -/
def bandsCost (P : ShorLoweringPolicy) : ℕ → ℕ → ℕ → Except String (GateResources × ℕ)
  | 0, wx, wz => pure (leafAt wx wz, 1)
  | fuel + 1, wx, wz =>
      match P.choose (max wx wz) with
      | none => pure (leafAt wx wz, 1)
      | some T =>
          let W := nextWidthBy P.widthRule T.ops wx wz
          if W < max wx wz then do
            let step ← stepArithmetic P T wx wz (fun _ => Policy.reserveNeed P W W)
            let child ← bandsCost P fuel W W
            let calls := ((List.finRange T.k).map fun i => checkpoints T.ops i).sum
            pure (GateResources.seq step (scale calls child.1), calls * child.2)
          else pure (leafAt wx wz, 1)

/-- Evaluator (1): resources, leaf count and reserve need of a tree's recursion,
on widths, in one pass. The need is `Tree.reserveNeed` computed bottom-up, so
that each subtree is visited once (`Tree.reserveNeed` itself revisits a child
several times per level, which is fine for proofs and slow to run). `price`
checks the two against each other wherever a cross-check is asked for. -/
def cost (P : ShorLoweringPolicy) :
    ShorLoweringTree → ℕ → ℕ → Except String (GateResources × ℕ × (ℕ × ℕ))
  | .leaf, wx, wz => pure (leafAt wx wz, 1, (0, 0))
  | .bands, wx, wz => do
      let r ← bandsCost P (max wx wz + 1) wx wz
      pure (r.1, r.2, Policy.reserveNeed P wx wz)
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => pure (leafAt wx wz, 1, (0, 0))
      | some T =>
          if arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz then do
            -- The width each checkpoint hands its child, evaluated once.
            let widths := (List.finRange arity).map fun l => checkpointWidth P.widthRule T wx wz l.val
            let cw : Fin arity → ℕ := fun l => widths.getD l.val 0
            -- One call per checkpoint, each with its own subtree, on its own width.
            let kids ← (List.finRange arity).mapM fun l => cost P (children l) (cw l) (cw l)
            -- Every register slot is laid out for the largest child (`Tree.nodeNeed`).
            let slotNeed : ℕ × ℕ :=
              ((kids.map fun c => c.2.2.1).foldr max 0, (kids.map fun c => c.2.2.2).foldr max 0)
            let step ← stepArithmetic P T wx wz (fun _ => slotNeed)
            let total := kids.foldl (fun acc c => (GateResources.seq acc.1 c.1, acc.2 + c.2.1)) (step, 0)
            pure (total.1, total.2,
              (immediateXNeedBy P.widthRule T.ops wx wz + T.k * slotNeed.1,
               immediateZNeedBy P.widthRule T.ops wx wz + T.k * slotNeed.2))
          else pure (leafAt wx wz, 1, (0, 0))

structure Price where
  n : ℕ
  /-- Evaluator (1). -/
  resources : GateResources
  leaves : ℕ
  xReserve : ℕ
  zReserve : ℕ
  /-- Operand and reserve qubits plus the peak clean ancillas of the arithmetic. -/
  qubits : ℕ
  /-- Evaluator (2), and `Tree.WorkspaceOK` decided on its registers, when asked for. -/
  plan : Option (GateResources × Bool)
  /-- Evaluator (3), when asked for. -/
  materialized : Option GateResources

/-- Price a tree submission on two `n`-bit operands. `level` 0 runs the
recurrence only, 1 also walks the plan, 2 also builds the circuit. -/
def price (s : ShorTreeSubmission) (n : ℕ) (level : ℕ) : Except String Price := do
  let P := s.policy
  let (res, leaves, need) ← cost P s.tree n n
  if level ≠ 0 ∧ need ≠ Tree.reserveNeed P s.tree n n then
    throw "internal: the one-pass reserve need differs from Tree.reserveNeed"
  -- The plan is large; it is only built when a cross-check asks for it.
  let checks : Option (GateResources × Bool) × Option GateResources ←
    if level = 0 then pure (none, none)
    else do
      let (x, z) ← operandsOf n n need
      let plan := Tree.signedPlan P s.tree (1 / 3 : ℚ) x z
      let workspaceOK := decide (ExtReg.OwnedDisjoint x z) &&
        decide ((Tree.reserveNeed P s.tree x.width z.width).1 ≤ x.capacity) &&
        decide ((Tree.reserveNeed P s.tree x.width z.width).2 ≤ z.capacity)
      let walked := planResources P.resourceModel plan
      if level = 1 then pure (some (walked, workspaceOK), none)
      else pure (some (walked, workspaceOK),
        some (LowGate.resources P.resourceModel (lowerGateRec plan)))
  pure
    { n := n
      resources := res
      leaves := leaves
      xReserve := need.1
      zReserve := need.2
      qubits := 2 * n + need.1 + need.2 + res.cleanAnc
      plan := checks.1
      materialized := checks.2 }

/-! ## JSON -/

def jList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def jObject (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun f => "\"" ++ f.1 ++ "\": " ++ f.2) ++ "}"

def jBool (b : Bool) : String := if b then "true" else "false"

def jString (s : String) : String := "\"" ++ s ++ "\""

def jResources (r : GateResources) : String :=
  jObject [("h", toString r.h), ("x", toString r.x), ("cnot", toString r.cnot),
    ("toffoli", toString r.toffoli), ("rz", toString r.rz), ("clean_anc", toString r.cleanAnc)]

def jRaw (r : Raw) : String :=
  jObject
    [("bands", jList (r.bands.map fun b =>
        jObject [("threshold", toString b.threshold), ("k", toString b.k),
          ("points", jList (b.points.map fun p => jList [jBool p.1, toString p.2])),
          ("ops", jList (b.ops.map fun op => jList (op.map toString)))])),
     ("exact_widths", jBool r.exactWidths),
     ("scratch_negation", jBool r.scratchNegation),
     ("tree", jList (r.tree.map toString))]

def jPrice (p : Price) : String :=
  jObject
    [("n", toString p.n), ("resources", jResources p.resources), ("leaves", toString p.leaves),
     ("x_reserve", toString p.xReserve), ("z_reserve", toString p.zReserve),
     ("qubits", toString p.qubits),
     ("plan", match p.plan with | some r => jResources r.1 | none => "null"),
     ("workspace_ok", match p.plan with | some r => jBool r.2 | none => "null"),
     ("materialized", match p.materialized with | some r => jResources r | none => "null")]

def document (s : ShorTreeSubmission) (prices : List Price) : String :=
  jObject
    [("schema", jString "forshor.tree-policy-submission/v1"),
     ("raw", jRaw (raw s)),
     ("well_formed", jBool (s.tree.wellFormed s.policy)),
     ("nodes", toString s.tree.nodes),
     ("depth", toString s.tree.depth),
     ("prices", jList (prices.map jPrice))]

/-! ## Per-checkpoint child widths, printed for cross-checking a mirror

For a table on two `w`-bit operands under the exact width rule:
`(the width each of the 2k - 1 checkpoints hands its child, the common width)`.
The two tables are copies of the ones shipped in `TreePolicyTemplate.lean`
(band 0 is Toom-3, band 1 is Karatsuba); this file cannot import the template,
which a submission replaces. -/

def checkpointWidths (T : ToomCookTable) (w : ℕ) : List ℕ × ℕ :=
  ((List.range (2 * T.k - 1)).map (checkpointWidth .exact T w w), nextWidthBy .exact T.ops w w)

namespace WidthCheck

def toom3 : ToomCookTable where
  k := 3
  hk := by decide
  pts := [Point.int 0, Point.int (-1), Point.int 1, Point.int (-2), Point.int 2]
  hpts := rfl
  ops :=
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

def karatsuba : ToomCookTable where
  k := 2
  hk := by decide
  pts := [Point.int 0, Point.int (-1), Point.int 1]
  hpts := rfl
  ops :=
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

#eval ("toom3", [2048, 687, 100, 40].map fun w => (w, checkpointWidths toom3 w))
#eval ("karatsuba", [2048, 687, 100, 40].map fun w => (w, checkpointWidths karatsuba w))

end WidthCheck

end Shor.TreeDoc
