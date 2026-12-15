import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanReadiness.RecursiveReadiness
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanReadiness.BodyReadinessL
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.PolicyWorkspace
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeBuilders
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeWidths

/-!
# Lowering a phase product through a tree

`Framework/Policy.lean` defines `ShorLoweringTree`: a table chosen per call of
the recursion instead of per operand width. This file is its implementation
and its proof.

A recursive step of a table of arity `k` makes `q k = 2k - 1` calls, one at
each phase-product *checkpoint* of the table. A `node` has one child per
checkpoint, and `children l` is the tree used for the call at checkpoint `l`.
A checkpoint acts on a register slot `i : Fin k`; several checkpoints may
share a slot (in the shipped tables they all act on slot 0), so the children
are indexed by checkpoint, never by slot.

* `Tree.reserveNeed` is the reserve recurrence. Any register slot may host
  any checkpoint, so each of the `k` slots is given the componentwise maximum
  of the children's needs (`Tree.maxNeed`): the recurrence is
  `immediate + k * max`, the shape of the policy's `k * childNeed`.
* `Tree.stepLayout` is the layout of one recursive step whose slots have the
  given individual reserve needs. `Policy.canonicalStep` is the case where
  they are all equal, and so is the layout a tree node uses.
* `Tree.signedPlanOf` builds the lowering plan by structural recursion on the
  tree. One step is `Tree.stepPlanL` (`TreeBuilders.lean`): the allocation,
  body and deallocation of `Policy.stepPlan`, with the plan at checkpoint `l`
  taken from `children l`.
* The level works at the common width `W`, but the call at checkpoint `l` is
  made on the low `checkpointWidth … l` bits of its slot (`ExtReg.narrow`,
  `TreeWidths.lean`): the exact signed width of the row held there. The plan
  node `PhaseLoweringPlan.signedVia` records the change of operands, and
  `checkpoint_fits` is the range proof that makes it sound.
* `Tree.lowerSignedPhaseProduct_correct`: for every admissible policy, every
  tree, every angle and every pair of operand registers with enough clean
  reserve, the lowered circuit is the signed phase product. One theorem, no
  hypothesis on the tree, no bound on the width.

The plan type, the low-level evaluator and the correctness of one compiled
step are the existing ones. Readiness is `PhaseLoweringOffersReady`
(`Proofs/Spec/OffersReadiness.lean`): a recursive step asks for a table the
policy *offers* (`ShorLoweringPolicy.Offers`), where the width-keyed
`PhaseLoweringReady` asks for the table it chooses at that width. Every plan
ready in the width-keyed sense is ready in this one (`PhaseLoweringReady.offers`),
which is how a `bands` subtree reuses the policy's readiness proofs; nothing
upstream is restated.

The controlled phase product is in `TreeControlled.lean`.
-/

namespace Shor

open Gate Operations
open RecursivePhaseWorkspace
  (limbWidth nextWidth PhaseSide
   immediateNeed immediateXNeed immediateZNeed
   nextWidthBy immediateNeedBy immediateXNeedBy immediateZNeedBy)

namespace Tree

/-! =========================================================
    The reserve recurrence
========================================================= -/

/-- Componentwise maximum of `arity` reserve needs: what a register slot must
hold to be able to host any one of them. -/
def maxNeed (arity : ℕ) (f : Fin arity → ℕ × ℕ) : ℕ × ℕ :=
  (((List.finRange arity).map fun l => (f l).1).foldr max 0,
   ((List.finRange arity).map fun l => (f l).2).foldr max 0)

theorem le_foldr_max {L : List ℕ} {a : ℕ} (h : a ∈ L) : a ≤ L.foldr max 0 := by
  induction L with
  | nil => cases h
  | cons b L ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

theorem le_maxNeed_fst {arity : ℕ} (f : Fin arity → ℕ × ℕ) (l : Fin arity) :
    (f l).1 ≤ (maxNeed arity f).1 :=
  le_foldr_max (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)

theorem le_maxNeed_snd {arity : ℕ} (f : Fin arity → ℕ × ℕ) (l : Fin arity) :
    (f l).2 ≤ (maxNeed arity f).2 :=
  le_foldr_max (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)

/-- Reserve of one `node`, given each child's reserve as a function of its
operand width: this level's growth, plus, for each of the table's `k`
register slots, the largest reserve any checkpoint's child needs at the width
that checkpoint is handed (`checkpointWidth`). `none`, a
wrong arity and a table that does not shrink the operands all need nothing:
such a call is a leaf. -/
def nodeNeed (R : WidthRule) (arity : ℕ) (child : Fin arity → ℕ → ℕ × ℕ) (wx wz : ℕ) :
    Option ToomCookTable → ℕ × ℕ
  | none => (0, 0)
  | some T =>
      if arity = q T.k ∧ nextWidthBy R T.ops wx wz < max wx wz then
        (immediateXNeedBy R T.ops wx wz
            + T.k * (maxNeed arity fun l => child l (checkpointWidth R T wx wz l.val)).1,
         immediateZNeedBy R T.ops wx wz
            + T.k * (maxNeed arity fun l => child l (checkpointWidth R T wx wz l.val)).2)
      else
        (0, 0)

/-! The two functions above evaluate each child twice per component, so the recursion below
re-evaluates a tree's children `4 ^ depth` times. The compiler is given the same functions with each
child evaluated once (`@[csimp]`); the kernel and every statement keep the definitions above. -/

/-- `maxNeed` with `f` evaluated once per slot. -/
def maxNeedOnce (arity : ℕ) (f : Fin arity → ℕ × ℕ) : ℕ × ℕ :=
  let rs := (List.finRange arity).map f
  (rs.foldr (fun r a => max r.1 a) 0, rs.foldr (fun r a => max r.2 a) 0)

@[csimp] theorem maxNeed_eq_maxNeedOnce : @maxNeed = @maxNeedOnce := by
  funext arity f
  simp [maxNeed, maxNeedOnce, List.foldr_map]

/-- `nodeNeed` with the maximum over the children taken once. -/
def nodeNeedOnce (R : WidthRule) (arity : ℕ) (child : Fin arity → ℕ → ℕ × ℕ) (wx wz : ℕ) :
    Option ToomCookTable → ℕ × ℕ
  | none => (0, 0)
  | some T =>
      if arity = q T.k ∧ nextWidthBy R T.ops wx wz < max wx wz then
        let m := maxNeed arity fun l => child l (checkpointWidth R T wx wz l.val)
        (immediateXNeedBy R T.ops wx wz + T.k * m.1,
         immediateZNeedBy R T.ops wx wz + T.k * m.2)
      else
        (0, 0)

@[csimp] theorem nodeNeed_eq_nodeNeedOnce : @nodeNeed = @nodeNeedOnce := by
  funext R arity child wx wz o
  cases o <;> simp [nodeNeed, nodeNeedOnce]

/-- Reserve `(x side, z side)` for the whole recursion a tree describes on
operands of widths `wx`, `wz`. -/
def reserveNeed (P : ShorLoweringPolicy) : ShorLoweringTree → ℕ → ℕ → ℕ × ℕ
  | .leaf, _, _ => (0, 0)
  | .bands, wx, wz => Policy.reserveNeed P wx wz
  | .node band arity children, wx, wz =>
      nodeNeed P.widthRule arity (fun l w => reserveNeed P (children l) w w) wx wz (P.tableAt band)

/-! Evaluation-only memo of `reserveNeed`, as `Policy.reserveNeed` has one. The lowerer asks for the same
`(P, t, wx, wz)` once per site of a run, so a compiled caller recomputes the whole recursion each time. The
cache is keyed on the addresses of the policy and the tree (it holds both objects) and the widths
(`reserveNeedMemo`, `@[implemented_by]`); `@[csimp]` routes compiled callers through it. Trusted for compiled
evaluation only, never for a kernel proof. -/

initialize treeReserveNeedCache :
    IO.Ref (Std.HashMap (USize × USize × ℕ × ℕ) (NonScalar × NonScalar × (ℕ × ℕ))) ← IO.mkRef {}

private unsafe def reserveNeedMemoImpl (P : ShorLoweringPolicy) (t : ShorLoweringTree) (wx wz : ℕ) : ℕ × ℕ :=
  unsafeBaseIO do
    let key := (ptrAddrUnsafe P, ptrAddrUnsafe t, wx, wz)
    match (← treeReserveNeedCache.get)[key]? with
    | some (_, _, v) => return v
    | none =>
      let v := reserveNeed P t wx wz
      treeReserveNeedCache.modify (·.insert key (unsafeCast P, unsafeCast t, v))
      return v

/-- `reserveNeed`, memoised in compiled code (see above). -/
@[implemented_by reserveNeedMemoImpl]
def reserveNeedMemo (P : ShorLoweringPolicy) (t : ShorLoweringTree) (wx wz : ℕ) : ℕ × ℕ :=
  reserveNeed P t wx wz

@[csimp] theorem reserveNeed_eq_memo : @reserveNeed = @reserveNeedMemo := by
  funext P t wx wz
  rfl

/-- `Policy.WorkspaceOK` with the tree's reserve recurrence. -/
structure WorkspaceOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (x z : ExtReg) : Prop where
  /-- The complete owned regions of `x` and `z` do not overlap. -/
  owned_disjoint : ExtReg.OwnedDisjoint x z
  /-- `x.reserve` is large enough for the complete recursive compilation. -/
  x_reserve_sufficient : (reserveNeed P t x.width z.width).1 ≤ x.capacity
  /-- `z.reserve` is large enough for the complete recursive compilation. -/
  z_reserve_sufficient : (reserveNeed P t x.width z.width).2 ≤ z.capacity

/-- The `bands` tree asks exactly what the policy asks. -/
theorem workspaceOK_bands_iff {P : ShorLoweringPolicy} {x z : ExtReg} :
    WorkspaceOK P .bands x z ↔ Policy.WorkspaceOK P x z :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-! =========================================================
    One recursive step with individual child reserves
========================================================= -/

/-- Reserve for register slot `i` on one side: its growth now plus what the
calls made on it need. -/
def childReserve (R : WidthRule) (T : ToomCookTable) (side : PhaseSide) (wx wz : ℕ)
    (need : Fin T.k → ℕ × ℕ) (i : Fin T.k) : ℕ :=
  (nextWidthBy R T.ops wx wz - phaseSplitLogicalWidth (side.width wx wz) (limbWidth T.k wx wz) T.k i)
    + side.reserveComponent (need i)

/-- The layout of one recursive step for table `T` whose register slot `i`
needs reserve `need i`: budgets are the chunks' requirements, slack on the top chunk. -/
def stepLayout (R : WidthRule) (T : ToomCookTable) (x z : ExtReg) (need : Fin T.k → ℕ × ℕ) :
    Gate.PhaseProductLayout x z T.k :=
  have hkpos : 0 < T.k := by have := T.hk; omega
  { xSplit := PhaseSplitLayout.ofBudget x T.k (phaseLimbWidth x z T.k)
      (ReserveBudget.ofRequirements hkpos (childReserve R T PhaseSide.x x.width z.width need))
    zSplit := PhaseSplitLayout.ofBudget z T.k (phaseLimbWidth x z T.k)
      (ReserveBudget.ofRequirements hkpos (childReserve R T PhaseSide.z x.width z.width need)) }

/-- What the proofs need to know about one step: the layout is valid, every
chunk can grow to the width this level needs, and every register slot has the
recursive width, disjoint owned regions, and the reserve `need` asks for it. -/
structure StepSpec (R : WidthRule) (T : ToomCookTable) (x z : ExtReg) (need : Fin T.k → ℕ × ℕ)
    (layout : Gate.PhaseProductLayout x z T.k) : Prop where
  valid : layout.Valid
  capacity : (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy R x z T.ops)
  childOwned :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy R x z T.ops)
    ∀ i : Fin T.k, ExtReg.OwnedDisjoint (dst.xslot i) (dst.zslot i)
  childXWidth :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy R x z T.ops)
    ∀ i : Fin T.k, (dst.xslot i).width = nextSignedWidthBy R x z T.ops
  childZWidth :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy R x z T.ops)
    ∀ i : Fin T.k, (dst.zslot i).width = nextSignedWidthBy R x z T.ops
  childXReserve :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy R x z T.ops)
    ∀ i : Fin T.k, (need i).1 ≤ (dst.xslot i).capacity
  childZReserve :
    let src := initSignedLayoutState layout
    let dst := targetSignedLayoutState src (neededWidthsBy R x z T.ops)
    ∀ i : Fin T.k, (need i).2 ≤ (dst.zslot i).capacity

/-- The step layout satisfies its spec whenever the operands are disjoint and
each reserve covers this level's growth plus the sum of the slots' needs. -/
theorem stepLayout_spec {R : WidthRule} {T : ToomCookTable} {x z : ExtReg} {need : Fin T.k → ℕ × ℕ}
    (howned : ExtReg.OwnedDisjoint x z)
    (hx : immediateXNeedBy R T.ops x.width z.width + ∑ i : Fin T.k, (need i).1 ≤ x.capacity)
    (hz : immediateZNeedBy R T.ops x.width z.width + ∑ i : Fin T.k, (need i).2 ≤ z.capacity) :
    StepSpec R T x z need (stepLayout R T x z need) := by
  let reqX : Fin T.k → ℕ := childReserve R T PhaseSide.x x.width z.width need
  let reqZ : Fin T.k → ℕ := childReserve R T PhaseSide.z x.width z.width need
  have hkpos : 0 < T.k := by have := T.hk; omega
  have hlimb : limbWidth T.k x.width z.width = phaseLimbWidth x z T.k := Policy.limbWidth_eq T.k x z
  have hnext : nextWidthBy R T.ops x.width z.width = nextSignedWidthBy R x z T.ops :=
    Policy.nextSignedWidthBy_eq_widthModel R T.ops x z
  have hxfit : (List.ofFn reqX).sum ≤ x.capacity := by
    have hsum : (List.ofFn reqX).sum
        = immediateXNeedBy R T.ops x.width z.width + ∑ i : Fin T.k, (need i).1 := by
      rw [List.sum_ofFn]
      simp only [reqX, childReserve, immediateXNeedBy, immediateNeedBy,
        RecursivePhaseWorkspace.PhaseSide.reserveComponent]
      rw [Finset.sum_add_distrib]
    rw [hsum]; exact hx
  have hzfit : (List.ofFn reqZ).sum ≤ z.capacity := by
    have hsum : (List.ofFn reqZ).sum
        = immediateZNeedBy R T.ops x.width z.width + ∑ i : Fin T.k, (need i).2 := by
      rw [List.sum_ofFn]
      simp only [reqZ, childReserve, immediateZNeedBy, immediateNeedBy,
        RecursivePhaseWorkspace.PhaseSide.reserveComponent]
      rw [Finset.sum_add_distrib]
    rw [hsum]; exact hz
  let xBudget : ReserveBudget x T.k := ReserveBudget.ofRequirements hkpos reqX
  let zBudget : ReserveBudget z T.k := ReserveBudget.ofRequirements hkpos reqZ
  let xSplit : PhaseSplitLayout x T.k (phaseLimbWidth x z T.k) :=
    PhaseSplitLayout.ofBudget x T.k (phaseLimbWidth x z T.k) xBudget
  let zSplit : PhaseSplitLayout z T.k (phaseLimbWidth x z T.k) :=
    PhaseSplitLayout.ofBudget z T.k (phaseLimbWidth x z T.k) zBudget
  let layout : Gate.PhaseProductLayout x z T.k := stepLayout R T x z need
  have hvx : xSplit.Valid :=
    PhaseSplitLayout.ofBudget_valid (phaseLimbWidth_valid_left x z hkpos) xBudget
      (ReserveBudget.fillSlack_sum hkpos x.capacity reqX hxfit)
  have hvz : zSplit.Valid :=
    PhaseSplitLayout.ofBudget_valid (phaseLimbWidth_valid_right x z hkpos) zBudget
      (ReserveBudget.fillSlack_sum hkpos z.capacity reqZ hzfit)
  have hvalid : layout.Valid :=
    { xSplit := hvx
      zSplit := hvz
      cross_owned_disjoint := by
        intro i j; unfold ExtReg.OwnedDisjoint
        exact List.disjoint_of_subset_left
          (PhaseSplitLayout.child_owned_subset_parent hvx i)
          (List.disjoint_of_subset_right
            (PhaseSplitLayout.child_owned_subset_parent hvz j)
            howned) }
  have hreqX_formula (i : Fin T.k) :
      reqX i = (nextSignedWidthBy R x z T.ops - (xSplit.child i).width) + (need i).1 := by
    dsimp [reqX, childReserve,
      RecursivePhaseWorkspace.PhaseSide.width,
      RecursivePhaseWorkspace.PhaseSide.reserveComponent]
    rw [hlimb, hnext, xSplit.child_width (phaseLimbWidth_valid_left x z hkpos)]
  have hreqZ_formula (i : Fin T.k) :
      reqZ i = (nextSignedWidthBy R x z T.ops - (zSplit.child i).width) + (need i).2 := by
    dsimp [reqZ, childReserve,
      RecursivePhaseWorkspace.PhaseSide.width,
      RecursivePhaseWorkspace.PhaseSide.reserveComponent]
    rw [hlimb, hnext, zSplit.child_width (phaseLimbWidth_valid_right x z hkpos)]
  have hxChildCapacity (i : Fin T.k) : reqX i ≤ (xSplit.child i).capacity := by
    have h := ReserveBudget.required_le_childReserve_size (parent := x) hkpos reqX hxfit i
    simpa [xSplit, xBudget, PhaseSplitLayout.ofBudget, PhaseSplitLayout.child,
      ExtReg.withReserve, ExtReg.capacity] using h
  have hzChildCapacity (i : Fin T.k) : reqZ i ≤ (zSplit.child i).capacity := by
    have h := ReserveBudget.required_le_childReserve_size (parent := z) hkpos reqZ hzfit i
    simpa [zSplit, zBudget, PhaseSplitLayout.ofBudget, PhaseSplitLayout.child,
      ExtReg.withReserve, ExtReg.capacity] using h
  have hcapacity :
      (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy R x z T.ops) := by
    change LayoutState.CanGrowTo (initSignedLayoutState layout) (nextSignedWidthBy R x z T.ops)
    constructor
    · intro i
      change nextSignedWidthBy R x z T.ops - (xSplit.child i).width ≤ (xSplit.child i).capacity
      have hsize := hxChildCapacity i
      rw [hreqX_formula i] at hsize
      omega
    · intro i
      change nextSignedWidthBy R x z T.ops - (zSplit.child i).width ≤ (zSplit.child i).capacity
      have hsize := hzChildCapacity i
      rw [hreqZ_formula i] at hsize
      omega
  have hxgrow (i : Fin T.k) :
      (xSplit.child i).CanGrow (nextSignedWidthBy R x z T.ops - (xSplit.child i).width) := by
    have h := hcapacity.1 i
    change (xSplit.child i).CanGrow (nextSignedWidthBy R x z T.ops - (xSplit.child i).width) at h
    exact h
  have hzgrow (i : Fin T.k) :
      (zSplit.child i).CanGrow (nextSignedWidthBy R x z T.ops - (zSplit.child i).width) := by
    have h := hcapacity.2 i
    change (zSplit.child i).CanGrow (nextSignedWidthBy R x z T.ops - (zSplit.child i).width) at h
    exact h
  refine
    { valid := hvalid
      capacity := hcapacity
      childOwned := ?_
      childXWidth := ?_
      childZWidth := ?_
      childXReserve := ?_
      childZReserve := ?_ }
  · dsimp only
    intro i
    have hpair := targetSignedLayoutState_owned_disjoint hvalid (neededWidthsBy R x z T.ops)
    exact hpair.2.2 i i
  · dsimp only
    intro i
    simpa [nextSignedWidthBy] using
      targetSignedLayoutState_xslot_width_by R layout T.ops i hcapacity
  · dsimp only
    intro i
    simpa [nextSignedWidthBy] using
      targetSignedLayoutState_zslot_width_by R layout T.ops i hcapacity
  · dsimp only
    intro i
    have hxcapacity :
        ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).xslot i).capacity
          = (xSplit.child i).capacity - (nextSignedWidthBy R x z T.ops - (xSplit.child i).width) := by
      change
        ((xSplit.child i).grow (nextSignedWidthBy R x z T.ops - (xSplit.child i).width)).capacity
          = (xSplit.child i).capacity - (nextSignedWidthBy R x z T.ops - (xSplit.child i).width)
      exact ExtReg.capacity_grow (xSplit.child i)
        (nextSignedWidthBy R x z T.ops - (xSplit.child i).width) (hxgrow i)
    rw [hxcapacity]
    have hsize := hxChildCapacity i
    rw [hreqX_formula i] at hsize
    omega
  · dsimp only
    intro i
    have hzcapacity :
        ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).zslot i).capacity
          = (zSplit.child i).capacity - (nextSignedWidthBy R x z T.ops - (zSplit.child i).width) := by
      change
        ((zSplit.child i).grow (nextSignedWidthBy R x z T.ops - (zSplit.child i).width)).capacity
          = (zSplit.child i).capacity - (nextSignedWidthBy R x z T.ops - (zSplit.child i).width)
      exact ExtReg.capacity_grow (zSplit.child i)
        (nextSignedWidthBy R x z T.ops - (zSplit.child i).width) (hzgrow i)
    rw [hzcapacity]
    have hsize := hzChildCapacity i
    rw [hreqZ_formula i] at hsize
    omega

/-! =========================================================
    The plan
========================================================= -/

/-- The plan of one `node`, with the lookup result passed in and the children
abstracted: `need l w` is the reserve of checkpoint `l`'s child at operand
width `w`, and `rec l` builds that child's plan for any call. Every register
slot is laid out with the largest of the children's reserves, so whichever
slot checkpoint `l` acts on can host child `l`. Child `l` is called on the
low `checkpointWidth … l` bits of that slot. -/
def nodePlan (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ) (arity : ℕ)
    (need : Fin arity → ℕ → ℕ × ℕ)
    (rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.SignedPhaseProd theta x' z')) :
    Option ToomCookTable → PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | none => PhaseLoweringPlan.signedBase phi x z
  | some T =>
      if h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z then
        -- Evaluated once: the layout reads a slot's need many times.
        let slotNeed : ℕ × ℕ :=
          maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val)
        let layout : Gate.PhaseProductLayout x z T.k :=
          stepLayout P.widthRule T x z (fun _ => slotNeed)
        PhaseLoweringPlan.signedStep phi x z T layout
          (stepPlanL P T phi x z layout
            (fun l i theta =>
              PhaseLoweringPlan.signedVia theta _ _
                (((targetSignedLayoutState (initSignedLayoutState layout)
                    (neededWidthsBy P.widthRule x z T.ops)).xslot i).narrow
                  (checkpointWidth P.widthRule T x.width z.width l.val))
                (((targetSignedLayoutState (initSignedLayoutState layout)
                    (neededWidthsBy P.widthRule x z T.ops)).zslot i).narrow
                  (checkpointWidth P.widthRule T x.width z.width l.val))
                (rec (Fin.cast h.1.symm l) theta _ _
                  (checkpointWidth P.widthRule T x.width z.width l.val))))
      else
        PhaseLoweringPlan.signedBase phi x z

/-- The lowering plan a tree describes for one signed phase product. `n`
labels the plan, as in `Policy.signedPlanOf`. -/
def signedPlanOf (P : ShorLoweringPolicy) :
    ShorLoweringTree → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ),
      PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.signedBase phi x z
  | .bands, phi, x, z, n => Policy.signedPlanOf P phi x z n _ rfl
  | .node band arity children, phi, x, z, n =>
      nodePlan P phi x z n arity (fun l w => reserveNeed P (children l) w w)
        (fun l theta x' z' n' => signedPlanOf P (children l) theta x' z' n') (P.tableAt band)

/-- Canonical plan for a signed phase product under a tree. -/
def signedPlan (P : ShorLoweringPolicy) (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  signedPlanOf P t phi x z (phaseInputSize x z)

/-- The lowered circuit for a signed phase product under a tree. -/
def lowerSignedPhaseProd (P : ShorLoweringPolicy) (t : ShorLoweringTree) (phi : Angle)
    (x z : ExtReg) : LowGate :=
  lowerGateRec (signedPlan P t phi x z)

/-- The `bands` tree lowers to exactly the policy's circuit. -/
theorem lowerSignedPhaseProd_bands (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) :
    lowerSignedPhaseProd P .bands phi x z = Policy.lowerSignedPhaseProd P phi x z := rfl

/-! =========================================================
    Readiness on the zero state

`PhaseLoweringPlan.Valid` also records that every base case is one where the
policy stops, and that every step uses the table the policy chooses at its
width. A tree's leaves and tables are wherever the tree says, so neither clause
holds for tree plans, and readiness on the zero state needs neither. `StepsOK`
is `Valid` without the first and with `P.Offers T` for the second
(`SignedStepOffersOK`).
========================================================= -/

end Tree

/-- Every recursive step of the plan satisfies its static facts. -/
def PhaseLoweringPlan.StepsOK
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : Prop := by
  induction plan with
  | id initSize => exact True
  | seq left right okLeft okRight => exact okLeft ∧ okRight
  | H initSize qbit => exact True
  | X initSize qbit => exact True
  | ShiftL initSize r n => exact True
  | ShiftR initSize r n => exact True
  | Negate initSize r => exact True
  | AddScaled initSize dst src negSrc shift => exact True
  | zeroExtend initSize r n => exact True
  | signExtend initSize r n => exact True
  | zeroDealloc initSize r n => exact True
  | signDealloc initSize r n => exact True
  | RadixReverse initSize r m => exact True
  | signedBase phi x z => exact True
  | signedStep phi x z T layout child okChild =>
      exact SignedStepOffersOK P x z T layout ∧ okChild
  | cSignedBase ctrl phi x z => exact True
  | cSignedStep ctrl phi x z T layout child okChild =>
      exact CSignedStepOffersOK P ctrl x z T layout ∧ okChild
  | signedVia phi x z x' z' child okChild => exact okChild
  | cSignedVia ctrl phi x z x' z' child okChild => exact okChild
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => exact True
  | Toffoli initSize c₁ c₂ t => exact True
  | signedBy phi x z G child okChild => exact okChild
  | cSignedBy ctrl phi x z G child okChild => exact okChild

/-- A valid plan has sound steps. -/
theorem PhaseLoweringPlan.Valid.stepsOK
    {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate}
    {plan : PhaseLoweringPlan P initSize U} (hv : plan.Valid) : plan.StepsOK := by
  induction plan with
  | id initSize => trivial
  | seq left right ihLeft ihRight => exact ⟨ihLeft hv.1, ihRight hv.2⟩
  | H initSize qbit => trivial
  | X initSize qbit => trivial
  | ShiftL initSize r n => trivial
  | ShiftR initSize r n => trivial
  | Negate initSize r => trivial
  | AddScaled initSize dst src negSrc shift => trivial
  | zeroExtend initSize r n => trivial
  | signExtend initSize r n => trivial
  | zeroDealloc initSize r n => trivial
  | signDealloc initSize r n => trivial
  | RadixReverse initSize r m => trivial
  | signedBase phi x z => trivial
  | signedStep phi x z T layout child ihChild => exact ⟨SignedStepOK.offers hv.1, ihChild hv.2⟩
  | cSignedBase ctrl phi x z => trivial
  | cSignedStep ctrl phi x z T layout child ihChild => exact ⟨CSignedStepOK.offers hv.1, ihChild hv.2⟩
  | signedVia phi x z x' z' child ihChild => exact False.elim hv
  | cSignedVia ctrl phi x z x' z' child ihChild => exact False.elim hv
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => exact False.elim hv
  | Toffoli initSize c₁ c₂ t => exact False.elim hv
  | signedBy phi x z G child ihChild => exact False.elim hv
  | cSignedBy ctrl phi x z G child ihChild => exact False.elim hv

/-- A plan with sound steps is ready on the zero state. -/
lemma PhaseLoweringOffersReady.zero_of_stepsOK
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U)
    (hv : plan.StepsOK) :
    PhaseLoweringOffersReady qs plan 0 := by
  induction plan with
  | id initSize => trivial
  | seq left right ihLeft ihRight =>
      change
        PhaseLoweringOffersReady qs left 0
          ∧
        PhaseLoweringOffersReady qs right (LowerGateClass.evalL (qs := qs) (lowerGateRec left) 0)
      constructor
      · exact ihLeft hv.1
      · rw [evalL_lowerGateRec_zero]
        exact ihRight hv.2
  | H initSize qbit => trivial
  | X initSize qbit => trivial
  | ShiftL initSize r n => trivial
  | ShiftR initSize r n => trivial
  | Negate initSize r => trivial
  | AddScaled initSize dst src negSrc shift => trivial
  | zeroExtend initSize r n => trivial
  | signExtend initSize r n => trivial
  | zeroDealloc initSize r n => trivial
  | signDealloc initSize r n => trivial
  | RadixReverse initSize r m => trivial
  | signedBase phi x z => trivial
  | signedStep phi x z T layout child ihChild =>
      change
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) 0
          ∧
        PhaseLoweringOffersReady qs child 0
      exact ⟨hv.1, CleanClosure.zero, ihChild hv.2⟩
  | cSignedBase ctrl phi x z => trivial
  | cSignedStep ctrl phi x z T layout child ihChild =>
      change
        CSignedStepOffersOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) 0
          ∧
        PhaseLoweringOffersReady qs child 0
      exact ⟨hv.1, CleanClosure.zero, ihChild hv.2⟩
  | signedVia phi x z x' z' child ihChild => exact ⟨ihChild hv, CleanClosure.zero⟩
  | cSignedVia ctrl phi x z x' z' child ihChild => exact ⟨ihChild hv, CleanClosure.zero⟩
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT initSize c t => trivial
  | Toffoli initSize c₁ c₂ t => trivial
  | signedBy phi x z G child ihChild =>
      exact ⟨ihChild hv, by rw [QSemantics.eval_zero, QSemantics.eval_zero]⟩
  | cSignedBy ctrl phi x z G child ihChild =>
      exact ⟨ihChild hv, by rw [QSemantics.eval_zero, QSemantics.eval_zero]⟩

/-- Soundness of steps is unchanged by a cast of the plan's gate index. -/
lemma PhaseLoweringPlan.StepsOK.cast_gate_mpr
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U V : Gate}
    (h : V = U)
    (plan : PhaseLoweringPlan P initSize U)
    (hv : plan.StepsOK) :
    (Eq.mpr (congrArg (PhaseLoweringPlan P initSize) h) plan).StepsOK := by
  subst V
  exact hv

/-- The checkpoint-indexed body plan has sound steps when every leaf plan has. -/
lemma planCompileAnnotatedOpsToSignedGateAuxL_stepsOK
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).StepsOK) :
    ∀ annotatedOps : List (AnnotatedOp k),
      (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize phi phaseCoeff st recurse
        annotatedOps).StepsOK
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToSignedGateAuxL_stepsOK (hk := hk) initSize phi phaseCoeff st recurse
        hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

/-- The controlled twin. -/
lemma planCompileAnnotatedOpsToCSignedGateAuxL_stepsOK
    {P : ShorLoweringPolicy}
    {k : ℕ}
    {hk : 1 < k}
    (initSize : ℕ)
    (ctrl : ℕ)
    (phi : Angle)
    (phaseCoeff : Fin (q k) → ℚ)
    (st : LayoutState k)
    (recurse :
      ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize
          (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).StepsOK) :
    ∀ annotatedOps : List (AnnotatedOp k),
      (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl phi phaseCoeff st recurse
        annotatedOps).StepsOK
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := planCompileAnnotatedOpsToCSignedGateAuxL_stepsOK (hk := hk) initSize ctrl phi phaseCoeff st
        recurse hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

/-- One recursive step's plan has sound steps when every child plan has. -/
lemma Tree.stepPlanL_stepsOK
    (P : ShorLoweringPolicy)
    (T : ToomCookTable)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).StepsOK) :
    (Tree.stepPlanL P T phi x z layout recurse).StepsOK := by
  unfold Tree.stepPlanL
  dsimp only
  exact ⟨(planCompileSignedAllocations_valid _ _ _).stepsOK,
    planCompileAnnotatedOpsToSignedGateAuxL_stepsOK _ _ _ _ recurse hrecurse _,
    (planCompileSignedDeallocations_valid _ _ _).stepsOK⟩

/-- The controlled twin. -/
lemma Tree.cStepPlanL_stepsOK
    (P : ShorLoweringPolicy)
    (T : ToomCookTable)
    (ctrl : ℕ)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, (recurse l i theta).StepsOK) :
    (Tree.cStepPlanL P T ctrl phi x z layout recurse).StepsOK := by
  unfold Tree.cStepPlanL
  dsimp only
  exact
    PhaseLoweringPlan.StepsOK.cast_gate_mpr
      (by
        simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
          controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
          controlPhaseLeaves_compileSignedDeallocations])
      _
      ⟨(planCompileSignedAllocations_valid _ _ _).stepsOK,
        planCompileAnnotatedOpsToCSignedGateAuxL_stepsOK _ _ _ _ _ recurse hrecurse _,
        (planCompileSignedDeallocations_valid _ _ _).stepsOK⟩

/-! =========================================================
    Readiness of one checkpoint-indexed step on a clean basis ket

    `planCompiledSignedPhaseGate_ready_ket` and its controlled twin, for
    `Tree.stepPlanL` and `Tree.cStepPlanL`: allocation, the body (by
    `BodyReadinessL.lean`), deallocation.
========================================================= -/

/-- Readiness of the checkpoint-indexed step plan on a clean basis ket. -/
lemma Tree.stepPlanL_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    (hP : P.Admissible)
    (T : ToomCookTable)
    (hC : ProgConsumesPtsSafe (k := T.k) (by have := T.hk; omega) State.start_state T.ops T.pts)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (hlayout : layout.Valid)
    (hcapacity : (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (hleaf :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ l i theta b',
        RecursiveWorkspaceCleanBasis (dst.xslot i) (dst.zslot i) b' →
        FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l.val)
          (extToInt (dst.xslot i) b') →
        FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l.val)
          (extToInt (dst.zslot i) b') →
        PhaseLoweringOffersReady qs (recurse l i theta) (qs.ket b'))
    (b : qs.Basis)
    (hclean : RecursiveWorkspaceCleanBasis x z b) :
    PhaseLoweringOffersReady qs (Tree.stepPlanL P T phi x z layout recurse) (qs.ket b) := by
  have hk : 1 < T.k := T.hk
  let need : NeededWidths T.k := neededWidthsBy P.widthRule x z T.ops
  let src : LayoutState T.k := initSignedLayoutState layout
  let dst : LayoutState T.k := targetSignedLayoutState src need
  let coeff : Fin (q T.k) → ℚ := cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts
  let annOps := annotatePhaseTermsAux T.k 0 T.ops
  let allocPlan :=
    planCompileSignedAllocations
      (P := P) (nextSignedWidthBy P.widthRule x z T.ops) src dst
  let bodyPlan :=
    planCompileAnnotatedOpsToSignedGateAuxL
      (P := P) (hk := T.hk) (nextSignedWidthBy P.widthRule x z T.ops) phi coeff dst recurse annOps
  let deallocPlan :=
    planCompileSignedDeallocations
      (P := P) (nextSignedWidthBy P.widthRule x z T.ops) src dst
  have hworkspace : CompilerWorkspaceOK src need b := by
    simpa [src, need] using
      compilerWorkspaceOK_of_recursiveWorkspaceCleanBasis_by (R := P.widthRule) T.ops x z layout hlayout hcapacity b hclean
  rcases eval_compileSignedAllocations_ket_fits_and_child_clean_by (R := P.widthRule)
        qs T.ops x z layout hlayout b hworkspace hclean with
    ⟨bAlloc, hAllocEval, hEncAlloc, hAllocClean⟩
  have hFits :
      ∀ {τ : State T.k},
        (∃ pre rest, T.ops = pre ++ rest ∧ run? pre State.start_state = some τ) →
        (∀ j : Fin T.k, FitsSignedWidth (ExtReg.width (dst.xslot j))
          (evalRowX (qs := qs) src (τ j) b)) ∧
        (∀ j : Fin T.k, FitsSignedWidth (ExtReg.width (dst.zslot j))
          (evalRowZ (qs := qs) src (τ j) b)) := by
    intro τ hτ
    simpa [src, dst, need] using
      allocated_widths_sound_by (R := P.widthRule) (qs := qs) layout T.ops hcapacity b (σ := τ) hτ
  have hdisjoint : LayoutSlotsDisjoint dst := by
    simpa [src, dst, need] using targetSignedLayoutState_owned_disjoint hlayout need
  have hblocks : BlockDecomposition (k := T.k) (by omega) State.start_state T.ops T.pts :=
    progConsumesPts_has_blockDecomposition (k := T.k) (by omega) T.ops State.start_state T.pts hC.1
  have hBodyReady : PhaseLoweringOffersReady qs bodyPlan (qs.ket bAlloc) := by
    apply
      planCompileAnnotatedOpsL_ready_ket_of_blocks_from
        qs T.hk hP
        (nextSignedWidthBy P.widthRule x z T.ops) phi coeff src dst recurse
        (fun l _ vx vz =>
          FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l) vx ∧
          FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l) vz)
        (fun l i theta b' hcl hG => hleaf l i theta b' hcl hG.1 hG.2)
        hblocks 0 (by simpa using T.hpts) b bAlloc hdisjoint hFits
        (fun {pre rest i τ} hops hrun => by
          have h := checkpoint_fits P.widthRule qs T layout hcapacity b hops hrun
          simpa only [Nat.zero_add] using h)
        hC.2 hEncAlloc
    exact hAllocClean
  have hAllocReady : PhaseLoweringOffersReady qs allocPlan (qs.ket b) :=
    PhaseLoweringReady.offers qs allocPlan (qs.ket b)
      (planCompileSignedAllocations_ready qs (nextSignedWidthBy P.widthRule x z T.ops) src dst (qs.ket b))
  have hLowAlloc :
      LowerGateClass.evalL (qs := qs) (lowerGateRec allocPlan) (qs.ket b) = qs.ket bAlloc := by
    calc
      LowerGateClass.evalL (qs := qs) (lowerGateRec allocPlan) (qs.ket b)
          = qs.eval (compileSignedAllocations T.k src dst) (qs.ket b) := by
            exact evalL_lowerGateRec_correct_offers (qs := qs) hP allocPlan (qs.ket b) hAllocReady
      _ = qs.ket bAlloc := hAllocEval
  have hDeallocReady :
      PhaseLoweringOffersReady qs deallocPlan
        (LowerGateClass.evalL (qs := qs) (lowerGateRec bodyPlan) (qs.ket bAlloc)) :=
    PhaseLoweringReady.offers qs deallocPlan _
      (planCompileSignedDeallocations_ready qs (nextSignedWidthBy P.widthRule x z T.ops) src dst _)
  unfold Tree.stepPlanL
  dsimp only
  refine ⟨hAllocReady, ?_⟩
  rw [hLowAlloc]
  exact ⟨hBodyReady, hDeallocReady⟩

/-- Readiness of the checkpoint-indexed controlled step plan on a clean basis ket. -/
lemma Tree.cStepPlanL_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    (hP : P.Admissible)
    (T : ToomCookTable)
    (hC : ProgConsumesPtsSafe (k := T.k) (by have := T.hk; omega) State.start_state T.ops T.pts)
    (ctrl : ℕ)
    (phi : Angle)
    (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (hlayout : layout.Valid)
    (hcapacity : (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i)))
    (hleaf :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ l i theta b',
        RecursiveWorkspaceCleanBasis (dst.xslot i) (dst.zslot i) b' →
        FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l.val)
          (extToInt (dst.xslot i) b') →
        FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l.val)
          (extToInt (dst.zslot i) b') →
        PhaseLoweringOffersReady qs (recurse l i theta) (qs.ket b'))
    (b : qs.Basis)
    (hclean : RecursiveWorkspaceCleanBasis x z b) :
    PhaseLoweringOffersReady qs (Tree.cStepPlanL P T ctrl phi x z layout recurse) (qs.ket b) := by
  have hk : 1 < T.k := T.hk
  let need : NeededWidths T.k := neededWidthsBy P.widthRule x z T.ops
  let src : LayoutState T.k := initSignedLayoutState layout
  let dst : LayoutState T.k := targetSignedLayoutState src need
  let coeff : Fin (q T.k) → ℚ := cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts
  let annOps := annotatePhaseTermsAux T.k 0 T.ops
  let allocPlan :=
    planCompileSignedAllocations
      (P := P) (nextSignedWidthBy P.widthRule x z T.ops) src dst
  let bodyPlan :=
    planCompileAnnotatedOpsToCSignedGateAuxL
      (P := P) (hk := T.hk) (nextSignedWidthBy P.widthRule x z T.ops) ctrl phi coeff dst recurse annOps
  let deallocPlan :=
    planCompileSignedDeallocations
      (P := P) (nextSignedWidthBy P.widthRule x z T.ops) src dst
  have hworkspace : CompilerWorkspaceOK src need b := by
    simpa [src, need] using
      compilerWorkspaceOK_of_recursiveWorkspaceCleanBasis_by (R := P.widthRule) T.ops x z layout hlayout hcapacity b hclean
  rcases eval_compileSignedAllocations_ket_fits_and_child_clean_by (R := P.widthRule)
        qs T.ops x z layout hlayout b hworkspace hclean with
    ⟨bAlloc, hAllocEval, hEncAlloc, hAllocClean⟩
  have hFits :
      ∀ {τ : State T.k},
        (∃ pre rest, T.ops = pre ++ rest ∧ run? pre State.start_state = some τ) →
        (∀ j : Fin T.k, FitsSignedWidth (ExtReg.width (dst.xslot j))
          (evalRowX (qs := qs) src (τ j) b)) ∧
        (∀ j : Fin T.k, FitsSignedWidth (ExtReg.width (dst.zslot j))
          (evalRowZ (qs := qs) src (τ j) b)) := by
    intro τ hτ
    simpa [src, dst, need] using
      allocated_widths_sound_by (R := P.widthRule) (qs := qs) layout T.ops hcapacity b (σ := τ) hτ
  have hdisjoint : LayoutSlotsDisjoint dst := by
    simpa [src, dst, need] using targetSignedLayoutState_owned_disjoint hlayout need
  have hblocks : BlockDecomposition (k := T.k) (by omega) State.start_state T.ops T.pts :=
    progConsumesPts_has_blockDecomposition (k := T.k) (by omega) T.ops State.start_state T.pts hC.1
  have hBodyReady : PhaseLoweringOffersReady qs bodyPlan (qs.ket bAlloc) := by
    apply
      planCompileAnnotatedOpsL_c_ready_ket_of_blocks_from
        qs T.hk hP
        (nextSignedWidthBy P.widthRule x z T.ops) ctrl phi coeff src dst recurse
        (fun l _ vx vz =>
          FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l) vx ∧
          FitsSignedWidth (checkpointWidth P.widthRule T x.width z.width l) vz)
        (fun l i theta b' hcl hG => hleaf l i theta b' hcl hG.1 hG.2)
        hblocks 0 (by simpa using T.hpts) b bAlloc hdisjoint hFits
        (fun {pre rest i τ} hops hrun => by
          have h := checkpoint_fits P.widthRule qs T layout hcapacity b hops hrun
          simpa only [Nat.zero_add] using h)
        hC.2 hEncAlloc
    exact hAllocClean
  have hAllocReady : PhaseLoweringOffersReady qs allocPlan (qs.ket b) :=
    PhaseLoweringReady.offers qs allocPlan (qs.ket b)
      (planCompileSignedAllocations_ready qs (nextSignedWidthBy P.widthRule x z T.ops) src dst (qs.ket b))
  have hLowAlloc :
      LowerGateClass.evalL (qs := qs) (lowerGateRec allocPlan) (qs.ket b) = qs.ket bAlloc := by
    calc
      LowerGateClass.evalL (qs := qs) (lowerGateRec allocPlan) (qs.ket b)
          = qs.eval (compileSignedAllocations T.k src dst) (qs.ket b) := by
            exact evalL_lowerGateRec_correct_offers (qs := qs) hP allocPlan (qs.ket b) hAllocReady
      _ = qs.ket bAlloc := hAllocEval
  have hDeallocReady :
      PhaseLoweringOffersReady qs deallocPlan
        (LowerGateClass.evalL (qs := qs) (lowerGateRec bodyPlan) (qs.ket bAlloc)) :=
    PhaseLoweringReady.offers qs deallocPlan _
      (planCompileSignedDeallocations_ready qs (nextSignedWidthBy P.widthRule x z T.ops) src dst _)
  have hCompleteReady :
      PhaseLoweringOffersReady qs (PhaseLoweringPlan.seq allocPlan (PhaseLoweringPlan.seq bodyPlan deallocPlan))
        (qs.ket b) := by
    refine ⟨hAllocReady, ?_⟩
    rw [hLowAlloc]
    exact ⟨hBodyReady, hDeallocReady⟩
  unfold Tree.cStepPlanL
  dsimp only
  exact
    PhaseLoweringOffersReady.cast_gate_mpr
      qs
      (by
        simp [compiledCSignedPhaseGateBy, compileOpsToSignedGateBy, compileOpsToCSignedGateBy,
          controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
          controlPhaseLeaves_compileSignedDeallocations])
      _
      hCompleteReady

namespace Tree

/-! =========================================================
    One node
========================================================= -/

/-- What a child of a `node` is handed: disjoint operands of one common
width (its checkpoint's `checkpointWidth`), with the reserve its own subtree
needs at that width. -/
structure ChildOK (need : ℕ → ℕ × ℕ) (x z : ExtReg) : Prop where
  owned_disjoint : ExtReg.OwnedDisjoint x z
  width_eq : z.width = x.width
  x_reserve_sufficient : (need x.width).1 ≤ x.capacity
  z_reserve_sufficient : (need x.width).2 ≤ z.capacity

/-- The facts about one `node` that both readiness proofs start from: the
step shrinks, and the layout, which gives every register slot the largest of
the children's reserves, meets its spec. -/
theorem node_step {P : ShorLoweringPolicy} {x z : ExtReg} {arity : ℕ} {need : Fin arity → ℕ → ℕ × ℕ}
    {T : ToomCookTable}
    (howned : ExtReg.OwnedDisjoint x z)
    (hxres : (nodeNeed P.widthRule arity need x.width z.width (some T)).1 ≤ x.capacity)
    (hzres : (nodeNeed P.widthRule arity need x.width z.width (some T)).2 ≤ z.capacity)
    (h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z) :
    StepSpec P.widthRule T x z
      (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))
      (stepLayout P.widthRule T x z
        (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))) := by
  have hnext : nextWidthBy P.widthRule T.ops x.width z.width = nextSignedWidthBy P.widthRule x z T.ops :=
    Policy.nextSignedWidthBy_eq_widthModel P.widthRule T.ops x z
  have h' : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < max x.width z.width := h
  simp only [nodeNeed, hnext, ite_eq_left h'] at hxres hzres
  refine stepLayout_spec howned ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hxres
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hzres

/-- A checkpoint's width is at most the width of every register slot of the step. -/
theorem checkpointWidth_le_slot {R : WidthRule} {T : ToomCookTable} {x z : ExtReg}
    {need : Fin T.k → ℕ × ℕ} {layout : Gate.PhaseProductLayout x z T.k}
    (hspec : StepSpec R T x z need layout) (l : ℕ) (i : Fin T.k) :
    checkpointWidth R T x.width z.width l
        ≤ ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).xslot i).width ∧
    checkpointWidth R T x.width z.width l
        ≤ ((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).zslot i).width := by
  have h := checkpointWidth_le R T x.width z.width l
  rw [Policy.nextSignedWidthBy_eq_widthModel R T.ops x z] at h
  constructor
  · rw [hspec.childXWidth i]; exact h
  · rw [hspec.childZWidth i]; exact h

/-- Whatever slot a checkpoint acts on, the low `checkpointWidth` bits of that
slot satisfy `ChildOK` for the checkpoint's own child: the slot was laid out
for the largest of the children, and narrowing keeps its reserve. -/
theorem childOK_of_stepSpec {R : WidthRule} {T : ToomCookTable} {x z : ExtReg} {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ} {layout : Gate.PhaseProductLayout x z T.k}
    (hspec : StepSpec R T x z
      (fun _ => maxNeed arity fun l => need l (checkpointWidth R T x.width z.width l.val)) layout)
    (l : Fin arity) (i : Fin T.k) :
    ChildOK (need l)
      (((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).xslot i).narrow
        (checkpointWidth R T x.width z.width l.val))
      (((targetSignedLayoutState (initSignedLayoutState layout) (neededWidthsBy R x z T.ops)).zslot i).narrow
        (checkpointWidth R T x.width z.width l.val)) := by
  obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec l.val i
  refine ⟨ExtReg.ownedDisjoint_narrow (hspec.childOwned i) _ _, ?_, ?_, ?_⟩
  · rw [ExtReg.narrow_width_of_le _ hlz, ExtReg.narrow_width_of_le _ hlx]
  · rw [ExtReg.narrow_width_of_le _ hlx]
    exact le_trans
      (le_maxNeed_fst (fun l => need l (checkpointWidth R T x.width z.width l.val)) l)
      (hspec.childXReserve i)
  · rw [ExtReg.narrow_width_of_le _ hlx]
    exact le_trans
      (le_maxNeed_snd (fun l => need l (checkpointWidth R T x.width z.width l.val)) l)
      (hspec.childZReserve i)

/-- A node's plan has sound steps when every child's plan has, on any call it
is handed. -/
theorem nodePlan_stepsOK {P : ShorLoweringPolicy} (phi : Angle) (x z : ExtReg) (n : ℕ) {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.SignedPhaseProd theta x' z')}
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' → (rec l theta x' z' n').StepsOK)
    (howned : ExtReg.OwnedDisjoint x z) :
    ∀ (o : Option ToomCookTable), (∀ T, o = some T → P.Offers T) →
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      (nodePlan P phi x z n arity need rec o).StepsOK := by
  intro o hoffer hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        simp only [nodePlan, dite_eq_left h]
        refine ⟨⟨hoffer T rfl, h.2, hspec.valid, hspec.capacity⟩, ?_⟩
        apply stepPlanL_stepsOK
        intro l i theta
        change (rec (Fin.cast h.1.symm l) theta _ _ _).StepsOK
        exact hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
      · simp only [nodePlan, dite_eq_right h]
        trivial

/-- A node's plan is ready on a clean basis ket when every child's plan is,
on any call it is handed. -/
theorem nodePlan_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    (hP : P.Admissible)
    (phi : Angle) (x z : ExtReg) (n : ℕ) {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.SignedPhaseProd theta x' z')}
    (hrec : ∀ l theta x' z' n' (b' : qs.Basis), ChildOK (need l) x' z' →
      RecursiveWorkspaceCleanBasis x' z' b' →
      PhaseLoweringOffersReady qs (rec l theta x' z' n') (qs.ket b'))
    (b : qs.Basis)
    (howned : ExtReg.OwnedDisjoint x z)
    (hclean : RecursiveWorkspaceCleanBasis x z b) :
    ∀ (o : Option ToomCookTable), (∀ T, o = some T → P.Offers T) →
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      PhaseLoweringOffersReady qs (nodePlan P phi x z n arity need rec o) (qs.ket b) := by
  intro o hoffer hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        obtain ⟨hInterp, hC, hRun⟩ := hP.of_offers (hoffer T rfl)
        have hcurrent :
            CleanWorkspaceState qs
              (initSignedLayoutState (stepLayout P.widthRule T x z
                (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))))
              (neededWidthsBy P.widthRule x z T.ops) (qs.ket b) :=
          cleanWorkspaceState_ket_of_recursiveWorkspaceCleanBasis_by (R := P.widthRule) qs T.ops x z _
            hspec.valid hspec.capacity b hclean
        simp only [nodePlan, dite_eq_left h]
        refine ⟨⟨hoffer T rfl, h.2, hspec.valid, hspec.capacity⟩, hcurrent, ?_⟩
        apply
          stepPlanL_ready_ket
            (qs := qs)
            (hP := hP)
            (T := T)
            (hC := hC)
            (phi := phi)
            (x := x)
            (z := z)
            (hlayout := hspec.valid)
            (hcapacity := hspec.capacity)
            (b := b)
            (hclean := hclean)
        dsimp only
        intro l i theta b' hclean' hfx hfz
        obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec l.val i
        exact
          ⟨hrec _ theta _ _ _ b' (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
              (recursiveWorkspaceCleanBasis_narrow hclean' _ _),
            CleanClosure.ket b'
              ⟨extToInt_narrow_of_fits _ _ b' hlx hfx, extToInt_narrow_of_fits _ _ b' hlz hfz⟩⟩
      · simp only [nodePlan, dite_eq_right h]
        trivial

/-! =========================================================
    The whole tree
========================================================= -/

/-- A child handed `ChildOK` for its own reserve recurrence has its workspace. -/
theorem workspaceOK_of_childOK {P : ShorLoweringPolicy} {t : ShorLoweringTree} {x z : ExtReg}
    (h : ChildOK (fun w => reserveNeed P t w w) x z) : WorkspaceOK P t x z := by
  refine ⟨h.owned_disjoint, ?_, ?_⟩
  · rw [h.width_eq]; exact h.x_reserve_sufficient
  · rw [h.width_eq]; exact h.z_reserve_sufficient

/-- The tree's plan has sound steps whenever the workspace fits. -/
theorem signedPlanOf_stepsOK (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      WorkspaceOK P t x z → (signedPlanOf P t phi x z n).StepsOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands =>
      intro phi x z n hws
      exact (Policy.signedPlanOf_valid P phi x z n (workspaceOK_bands_iff.mp hws) _ rfl).stepsOK
  | node band arity children ih =>
      intro phi x z n hws
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [signedPlanOf]
      exact nodePlan_stepsOK phi x z n
        (fun l theta x' z' n' hchild => ih l theta x' z' n' (workspaceOK_of_childOK hchild))
        hws.owned_disjoint _ (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz

/-- The tree's plan is ready on a clean basis ket whenever the workspace fits. -/
theorem signedPlanOf_ready_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ) (b : qs.Basis),
      WorkspaceOK P t x z → RecursiveWorkspaceCleanBasis x z b →
      PhaseLoweringOffersReady qs (signedPlanOf P t phi x z n) (qs.ket b) := by
  intro t
  induction t with
  | leaf => intro phi x z n b _ _; trivial
  | bands =>
      intro phi x z n b hws hclean
      exact PhaseLoweringReady.offers qs _ _
        (Policy.signedPlanOf_ready_ket qs P hP phi x z b (workspaceOK_bands_iff.mp hws) hclean n _ rfl)
  | node band arity children ih =>
      intro phi x z n b hws hclean
      have hx := hws.x_reserve_sufficient
      have hz := hws.z_reserve_sufficient
      rw [reserveNeed] at hx hz
      rw [signedPlanOf]
      exact nodePlan_ready_ket qs hP phi x z n
        (fun l theta x' z' n' b' hchild hclean' =>
          ih l theta x' z' n' b' (workspaceOK_of_childOK hchild) hclean')
        b hws.owned_disjoint hclean _ (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz

/-- The tree's plan is ready on any clean state. -/
theorem signedPlanOf_ready
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State)
    (hstatic : WorkspaceOK P t x z)
    (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    PhaseLoweringOffersReady qs (signedPlanOf P t phi x z n) ψ := by
  induction hclean with
  | zero =>
      exact PhaseLoweringOffersReady.zero_of_stepsOK qs _ (signedPlanOf_stepsOK P t phi x z n hstatic)
  | ket b hcleanBasis => exact signedPlanOf_ready_ket qs P hP t phi x z n b hstatic hcleanBasis
  | add hψ hφ ihψ ihφ => exact PhaseLoweringOffersReady.add qs _ ihψ ihφ
  | smul a hψ ihψ => exact PhaseLoweringOffersReady.smul qs _ a ihψ

/-- The complete workspace precondition for a signed phase product lowered
through a tree: enough reserve for the tree's recursion, all of it zero. -/
structure WorkspaceStateOK (qs : QSemantics) [RegEncoding qs.Basis]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (x z : ExtReg) (ψ : qs.State) : Prop where
  /-- The reserves are large enough for the whole tree-driven recursion. -/
  static : WorkspaceOK P t x z
  /-- Every reserve qubit is zero. -/
  clean : RecursiveWorkspaceCleanState qs x z ψ

/-- **Correctness of tree lowering.** For an admissible policy and any tree
over its bands, the lowered circuit acts as the signed phase product on every
state whose reserves are large enough and clean. No hypothesis on the tree;
no bound on the operand width. -/
theorem lowerSignedPhaseProduct_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : WorkspaceStateOK qs P t x z ψ) :
    LowerGateClass.evalL (qs := qs) (lowerSignedPhaseProd P t phi x z) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  evalL_lowerGateRec_correct_offers (qs := qs) hP (signedPlan P t phi x z) ψ
    (signedPlanOf_ready qs P hP t phi x z _ ψ hws.static hws.clean)

/-- Tree lowering leaves the reserves clean. -/
theorem lowerSignedPhaseProduct_preserves_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (P : ShorLoweringPolicy)
    (hP : P.Admissible)
    (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : WorkspaceStateOK qs P t x z ψ) :
    RecursiveWorkspaceCleanState qs x z
      (LowerGateClass.evalL (qs := qs) (lowerSignedPhaseProd P t phi x z) ψ) := by
  rw [lowerSignedPhaseProduct_correct qs P hP t phi x z ψ hws]
  exact eval_SignedPhaseProd_preserves_recursiveWorkspaceClean qs phi x z hws.clean

/-- **What a tree submission proves.** Its bands carry C1–C4, so its policy
is admissible, and the theorem above applies to its tree as it stands. -/
theorem submission_correct
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (s : ShorTreeSubmission) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : WorkspaceStateOK qs s.policy s.tree x z ψ) :
    LowerGateClass.evalL (qs := qs) (lowerSignedPhaseProd s.policy s.tree phi x z) ψ
      = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  lowerSignedPhaseProduct_correct qs s.policy s.policy_admissible s.tree phi x z ψ hws

end Tree

end Shor
