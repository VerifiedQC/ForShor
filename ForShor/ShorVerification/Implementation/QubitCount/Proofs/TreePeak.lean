import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Level
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Budgets
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PhaseProduct
import ForShor.ShorVerification.Implementation.PhaseProduct.Tree
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Lemmas

/-!
# Qubit count: the phase product lowered through a tree

The lowered signed phase product of any tree returns the live set it started from, and its
peak, scratch included, is that set's size plus `Tree.peakNeed`, a recurrence on the tree:

* a leaf adds nothing;
* `bands` adds the policy's own `Rec.peakReserve`;
* a node of table `T` adds this level's chunk growth plus the larger of its body's scratch and
  the largest of its checkpoints' children, each at the width it is called on
  (`checkpointWidth`).

Upstream's `plan_walk` (`PhaseProduct.lean`) charges every phase-product leaf by its registers'
widths, which cannot tell two checkpoints on one register slot apart, and it reads the table the
policy chose at each width from the plan's validity, which a tree plan does not have. This file
reuses upstream's level lemmas (`level_walk`, `clevel_walk`, `peakReserve_of_step`, ...) and walks
the plans the tree builds (`Tree.signedPlanOf`) by recursion on the tree instead, with one charge
per checkpoint (`stepPlanL_walk`), and the policy's own plans (`Policy.signedPlanOf`) by
recursion on the width.
-/

namespace Shor
namespace QubitCount

open Gate Operations
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy)

/-! ## Bookkeeping plans walk as their gates -/

/-- The low-level circuit of any plan for a bookkeeping gate (allocations and deallocations)
walks exactly as the gate does. -/
theorem bookkeeping_walk (m : NegationMethod) (ex : ExtReg → ExtReg → ℕ) {P : ShorLoweringPolicy}
    {n : ℕ} {U : Gate} (p : PhaseLoweringPlan P n U) (hbook : BookkeepingGate U) :
    ∀ L : Finset ℕ, gGood n U L →
      after (lowerGateRec p) true L = gAfter U L ∧
      peak (scratchFor m) (lowerGateRec p) true L = gPeak m ex U L ∧
      WellFormed (lowerGateRec p) true L := by
  revert hbook
  induction p with
  | id n => intro _ L _; simp [lowerGateRec, gAfter, gPeak, after, peak, WellFormed]
  | seq left right ihl ihr =>
      intro hbook L h
      obtain ⟨hl, hr⟩ := h
      obtain ⟨al, pl, wl⟩ := ihl hbook.1 L hl
      obtain ⟨ar, pr, wr⟩ := ihr hbook.2 _ hr
      simp only [lowerGateRec, after, peak, WellFormed, gAfter, gPeak]
      rw [al, ar, pl, pr]
      exact ⟨rfl, rfl, wl, wr⟩
  | zeroExtend _ _ _ | signExtend _ _ _ | zeroDealloc _ _ _ | signDealloc _ _ _ =>
      intro _ L h
      exact ⟨rfl, rfl, h⟩
  | H _ _ | X _ _ | ShiftL _ _ _ | ShiftR _ _ _ | Negate _ _ | AddScaled _ _ _ _ _
  | RadixReverse _ _ _ | signedBase | signedStep | cSignedBase | cSignedStep | signedVia
  | cSignedVia | CNOT | Toffoli | signedBy | cSignedBy =>
      intro hbook; exact hbook.elim


/-! ## The body of a level, with one charge per checkpoint -/

section Body

variable {k : ℕ}

/-- The largest charge `e l` over the checkpoints `l` an annotated program calls. -/
def annMax (e : Fin (q k) → ℕ) : List (AnnotatedOp k) → ℕ
  | [] => 0
  | ⟨.phaseProduct _, some l⟩ :: rest => max (e l) (annMax e rest)
  | _ :: rest => annMax e rest

/-- With one charge for every checkpoint, `annMax` is that charge if there is a checkpoint. -/
lemma annMax_const (e : ℕ) :
    ∀ ops : List (AnnotatedOp k), annMax (fun _ => e) ops = if hasLeaf ops then e else 0 := by
  intro ops
  induction ops with
  | nil => rfl
  | cons a rest ih =>
      obtain ⟨op, t⟩ := a
      cases op with
      | phaseProduct i =>
          cases t with
          | none => simp only [annMax, hasLeaf_pp_none]; exact ih
          | some l =>
              simp only [annMax, hasLeaf_pp_some, ite_true, ih]
              split <;> omega
      | shiftL _ _ => simp only [annMax, hasLeaf_shiftL]; exact ih
      | shiftR _ _ => simp only [annMax, hasLeaf_shiftR]; exact ih
      | negate _ => simp only [annMax, hasLeaf_negate]; exact ih
      | addScaled _ _ _ _ => simp only [annMax, hasLeaf_addScaled]; exact ih

lemma after_seq (U V : LowGate) (L : Finset ℕ) : after (U ;; V) true L = after V true (after U true L) := rfl
lemma peak_seq (anc : LowGate → ℕ) (U V : LowGate) (L : Finset ℕ) :
    peak anc (U ;; V) true L = max (peak anc U true L) (peak anc V true (after U true L)) := rfl
lemma wf_seq (U V : LowGate) (L : Finset ℕ) :
    WellFormed (U ;; V) true L = (WellFormed U true L ∧ WellFormed V true (after U true L)) := rfl

/-- The body of a level, its checkpoints lowered by any plans: it leaves the live set alone,
and its peak is the larger of the largest checkpoint charge and its arithmetic's scratch. -/
theorem body_plan_walk (m : NegationMethod) {P : ShorLoweringPolicy} (hk : 1 < k) (phi : Angle)
    (coeff : Fin (q k) → ℚ) (st : LayoutState k) (n : ℕ)
    (recurse : ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
      PhaseLoweringPlan P n (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i)))
    (e : Fin (q k) → ℕ) (L : Finset ℕ)
    (hact : ∀ i, regQubitSet (st.xslot i).active ⊆ L ∧ regQubitSet (st.zslot i).active ⊆ L)
    (hrec : ∀ l i theta,
      after (lowerGateRec (recurse l i theta)) true L = L ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L = L.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L)
    {W : ℕ} (hW : ∀ i, (st.xslot i).width = W ∧ (st.zslot i).width = W) :
    ∀ ops : List (AnnotatedOp k),
      after (lowerGateRec (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) n phi coeff st recurse ops))
          true L = L ∧
      peak (scratchFor m)
          (lowerGateRec (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) n phi coeff st recurse ops)) true L
        = L.card + max (annMax e ops) (annScratch m W ops) ∧
      WellFormed (lowerGateRec (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) n phi coeff st recurse ops))
        true L := by
  have touch : ∀ u : LowGate, TouchIn L u →
      after u true L = L ∧ peak (scratchFor m) u true L = L.card + tmax (scratchFor m) u ∧
        WellFormed u true L :=
    fun u hu => touch_walk_anc (scratchFor m) L u hu true
  intro ops
  induction ops with
  | nil =>
      simp [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after, peak, WellFormed, annMax,
        annScratch]
  | cons a rest ih =>
      obtain ⟨op, term?⟩ := a
      obtain ⟨ia, ip, ig⟩ := ih
      cases op with
      | shiftL i j =>
          obtain ⟨a1, p1, w1⟩ := touch (.ShiftL (st.xslot i) j) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.ShiftL (st.zslot i) j) (hact i).2
          simp only [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_ShiftL, scratchFor_ShiftL, Policy.opScratch]
          omega
      | shiftR i j =>
          obtain ⟨a1, p1, w1⟩ := touch (.ShiftR (st.xslot i) j) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.ShiftR (st.zslot i) j) (hact i).2
          simp only [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_ShiftR, scratchFor_ShiftR, Policy.opScratch]
          omega
      | negate i =>
          obtain ⟨a1, p1, w1⟩ := touch (.Negate (st.xslot i)) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.Negate (st.zslot i)) (hact i).2
          simp only [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_Negate, scratchFor_Negate, (hW i).1, (hW i).2,
            Policy.opScratch]
          omega
      | addScaled d s b j =>
          obtain ⟨a1, p1, w1⟩ := touch (.AddScaled (st.xslot d) (st.xslot s) b j)
            (Finset.union_subset (hact d).1 (hact s).1)
          obtain ⟨a2, p2, w2⟩ := touch (.AddScaled (st.zslot d) (st.zslot s) b j)
            (Finset.union_subset (hact d).2 (hact s).2)
          simp only [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_AddScaled, scratchFor_AddScaled, Policy.opScratch]
          omega
      | phaseProduct i =>
          cases term? with
          | none =>
              simp only [planCompileAnnotatedOpsToSignedGateAuxL]
              refine ⟨ia, ip.trans ?_, ig⟩
              simp only [annMax, annScratch, Policy.opScratch]
              omega
          | some l =>
              obtain ⟨a1, p1, w1⟩ := hrec l i (phi * coeff l)
              simp only [planCompileAnnotatedOpsToSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
              rw [a1, ia, p1, ip]
              refine ⟨rfl, ?_, w1, ig⟩
              simp only [annMax, annScratch, Policy.opScratch]
              omega

end Body

/-! ## One level, with one charge per checkpoint -/

section Level


variable {P : ShorLoweringPolicy} {x z : ExtReg} {T : ToomCookTable}

/-- One recursive step built by `Tree.stepPlanL`: it returns the live set it started from, and
its peak is the start size plus this level's chunk growth plus the larger of its body's
scratch and the largest charge `e l` of a checkpoint it calls, when the plan at checkpoint `l`
peaks at `e l` above any live set holding its operands and not their reserves. -/
theorem stepPlanL_walk (m : NegationMethod) (phi : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (hv : layout.Valid)
    (hcap : (srcOf layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    (recurse : ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (Gate.SignedPhaseProd theta ((dstOf P.widthRule layout T.ops).xslot i)
          ((dstOf P.widthRule layout T.ops).zslot i)))
    (e : Fin (q T.k) → ℕ)
    (hrec : ∀ l i theta (L' : Finset ℕ),
      regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).active ⊆ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).active ⊆ L' →
      _root_.Disjoint L' (regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).reserve ∪
        regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).reserve) →
      after (lowerGateRec (recurse l i theta)) true L' = L' ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L' = L'.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L')
    {L : Finset ℕ} (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    after (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L
      = L.card + (immediateXNeedBy P.widthRule T.ops x.width z.width
          + immediateZNeedBy P.widthRule T.ops x.width z.width)
        + max (annMax e (annotatePhaseTermsAux T.k 0 T.ops))
            (Policy.opsScratch m T.ops (nextSignedWidthBy P.widthRule x z T.ops)) ∧
    WellFormed (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L := by
  have hfresh := freshBits_of_layout (R := P.widthRule) (ops := T.ops) (layout := layout) hv hres
  obtain ⟨a1, p1, g1⟩ := allocs_walk m (fun _ _ => 0) (nextSignedWidthBy P.widthRule x z T.ops) hfresh
    T.k le_rfl
  obtain ⟨a3, p3, g3⟩ := deallocs_walk m (fun _ _ => 0) (nextSignedWidthBy P.widthRule x z T.ops) hfresh
    T.k le_rfl
  obtain ⟨aA, pA, wA⟩ := bookkeeping_walk m (fun _ _ => 0)
    (planCompileSignedAllocations (P := P) (nextSignedWidthBy P.widthRule x z T.ops) (srcOf layout)
      (dstOf P.widthRule layout T.ops))
    (compileSignedAllocations_bookkeeping _ _ _) L (by unfold compileSignedAllocations; exact g1)
  obtain ⟨aD, pD, wD⟩ := bookkeeping_walk m (fun _ _ => 0)
    (planCompileSignedDeallocations (P := P) (nextSignedWidthBy P.widthRule x z T.ops) (srcOf layout)
      (dstOf P.widthRule layout T.ops))
    (compileSignedDeallocations_bookkeeping _ _ _)
    (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k)
    (by unfold compileSignedDeallocations; exact g3)
  have hact := dst_active_subset (R := P.widthRule) (ops := T.ops) hcap hx hz
  obtain ⟨aB, pB, wB⟩ := body_plan_walk m T.hk phi
    (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts) (dstOf P.widthRule layout T.ops)
    (nextSignedWidthBy P.widthRule x z T.ops) recurse e
    (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k) hact
    (fun l i theta => hrec l i theta _ (hact i).1 (hact i).2 (dst_reserve_disjoint hv hcap hres i))
    (dst_widths hcap) (annotatePhaseTermsAux T.k 0 T.ops)
  have hA : gAfter (compileSignedAllocations T.k (srcOf layout) (dstOf P.widthRule layout T.ops)) L
      = L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k := by
    unfold compileSignedAllocations; exact a1
  have hPA : gPeak m (fun _ _ => 0) (compileSignedAllocations T.k (srcOf layout) (dstOf P.widthRule layout T.ops)) L
      = (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k).card := by
    unfold compileSignedAllocations; exact p1
  have hD : gAfter (compileSignedDeallocations T.k (srcOf layout) (dstOf P.widthRule layout T.ops))
      (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k) = L := by
    unfold compileSignedDeallocations; exact a3
  have hPD : gPeak m (fun _ _ => 0) (compileSignedDeallocations T.k (srcOf layout) (dstOf P.widthRule layout T.ops))
      (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k)
      = (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k).card := by
    unfold compileSignedDeallocations; exact p3
  simp only [Tree.stepPlanL, lowerGateRec, after_seq, peak_seq, wf_seq]
  rw [aA, hA, aB, aD, hD, pA, hPA, pB, pD, hPD]
  refine ⟨rfl, ?_, wA, wB, wD⟩
  rw [card_allocSet hfresh, sum_bits hcap, annScratch_annotate m]
  omega

/-- `stepPlanL_walk` with the peak named, so that `refine` reads the children off the goal. -/
theorem stepPlanL_walk' (m : NegationMethod) (phi : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (hv : layout.Valid)
    (hcap : (srcOf layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    {recurse : ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (Gate.SignedPhaseProd theta ((dstOf P.widthRule layout T.ops).xslot i)
          ((dstOf P.widthRule layout T.ops).zslot i))}
    (e : Fin (q T.k) → ℕ)
    (hrec : ∀ l i theta (L' : Finset ℕ),
      regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).active ⊆ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).active ⊆ L' →
      _root_.Disjoint L' (regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).reserve ∪
        regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).reserve) →
      after (lowerGateRec (recurse l i theta)) true L' = L' ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L' = L'.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L')
    {L : Finset ℕ} (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) {V : ℕ}
    (hV : L.card + (immediateXNeedBy P.widthRule T.ops x.width z.width
          + immediateZNeedBy P.widthRule T.ops x.width z.width)
        + max (annMax e (annotatePhaseTermsAux T.k 0 T.ops))
            (Policy.opsScratch m T.ops (nextSignedWidthBy P.widthRule x z T.ops)) = V) :
    after (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L = V ∧
    WellFormed (lowerGateRec (Tree.stepPlanL P T phi x z layout recurse)) true L := by
  obtain ⟨a, pk, w⟩ := stepPlanL_walk m phi layout hv hcap recurse e hrec hx hz hres
  exact ⟨a, pk.trans hV, w⟩

end Level

/-! ## The policy's own plans -/

section Policy


/-- A naive base case leaves the live set alone and adds nothing to it. -/
lemma base_walk (m : NegationMethod) {P : ShorLoweringPolicy} {n : ℕ} (phi : Angle) {x z : ExtReg}
    {L : Finset ℕ} (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L) :
    after (lowerGateRec (PhaseLoweringPlan.signedBase (P := P) (initSize := n) phi x z)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (PhaseLoweringPlan.signedBase (P := P) (initSize := n) phi x z))
      true L = L.card ∧
    WellFormed (lowerGateRec (PhaseLoweringPlan.signedBase (P := P) (initSize := n) phi x z)) true L :=
  touch_walk_quiet m L _ (touchIn_naive phi hx hz) (tmax_naive m phi x z) true

/-- The policy's plan for a signed phase product (`Policy.signedPlanOf`, the `bands` tree)
returns its live set and peaks at `Rec.peakReserve` above it. By recursion on the width, with
the table the policy chose read off the plan builder, not off the plan's validity. -/
theorem policyPlan_walk {P : ShorLoweringPolicy} (hP : P.Admissible) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (hws : Policy.WorkspaceOK P x z) :
    ∀ (o : Option ToomCookTable) (ho : P.choose (phaseInputSize x z) = o) (L : Finset ℕ),
      regQubitSet x.active ⊆ L → regQubitSet z.active ⊆ L →
      _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
      after (lowerGateRec (Policy.signedPlanOf P phi x z n o ho)) true L = L ∧
      peak (scratchFor P.negation) (lowerGateRec (Policy.signedPlanOf P phi x z n o ho)) true L
        = L.card + Rec.peakReserve P x.width z.width ∧
      WellFormed (lowerGateRec (Policy.signedPlanOf P phi x z n o ho)) true L := by
  intro o ho L hx hz hres
  have hmax : P.choose (max x.width z.width) = o := ho
  cases o with
  | none =>
      rw [Policy.signedPlanOf]
      obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
      refine ⟨a, ?_, w⟩
      rw [pk, Rec.peakReserve, hmax]
      rfl
  | some T =>
      rw [Policy.signedPlanOf]
      split
      next hrec =>
        have hspec := Policy.canonicalStep_spec ho hrec hws
        simp only [lowerGateRec]
        rw [Tree.stepPlan_eq_L]
        obtain ⟨a, pk, w⟩ := stepPlanL_walk (P := P) P.negation phi (Policy.canonicalStep P T x z)
          hspec.valid hspec.capacity _
          (fun _ => Rec.peakReserve P (nextSignedWidthBy P.widthRule x z T.ops)
            (nextSignedWidthBy P.widthRule x z T.ops))
          (fun l i theta L' hxa hza hra => by
            obtain ⟨a', p', w'⟩ :=
              policyPlan_walk hP theta _ _ _ (hspec.childWorkspace i) _ rfl L' hxa hza hra
            refine ⟨a', ?_, w'⟩
            rw [p', (dst_widths hspec.capacity i).1, (dst_widths hspec.capacity i).2])
          hx hz hres
        refine ⟨a, ?_, w⟩
        rw [pk, annMax_const, hasLeaf_of_admissible (hP.of_choose ho), ite_eq_left rfl,
          peakReserve_of_step rfl ho hrec, Nat.add_assoc]
      next hstop =>
        obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
        refine ⟨a, ?_, w⟩
        have hstop' : ¬ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width := by
          rw [Policy.nextSignedWidthBy_eq_widthModel]; exact hstop
        rw [pk, Rec.peakReserve, hmax]
        dsimp only
        rw [dite_eq_right hstop']
        rfl
termination_by phaseInputSize x z
decreasing_by
  all_goals
    refine lt_of_le_of_lt (phaseInputSize_target_le_by P.widthRule _ _ _) ?_
    assumption

end Policy

end QubitCount

/-! ## The tree's plans -/

namespace Tree

open QubitCount
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy)

/-- **Peak extra qubits of the signed phase product a tree lowers**, on operands of widths `wx`
and `wz`: nothing for a leaf (and for a node that is a leaf: an absent band, a wrong arity, a
table that does not shrink); the policy's `Rec.peakReserve` for `bands`; for a node, this
level's chunk growth plus the larger of its body's scratch and the largest peak of the
children its checkpoints call, each at the width that checkpoint is handed. -/
def peakNeed (P : ShorLoweringPolicy) : ShorLoweringTree → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .bands, wx, wz => Rec.peakReserve P wx wz
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          if h : arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz then
            immediateXNeedBy P.widthRule T.ops wx wz + immediateZNeedBy P.widthRule T.ops wx wz
              + max (annMax (fun l => peakNeed P (children (Fin.cast h.1.symm l))
                        (checkpointWidth P.widthRule T wx wz l.val)
                        (checkpointWidth P.widthRule T wx wz l.val))
                      (annotatePhaseTermsAux T.k 0 T.ops))
                  (Policy.opsScratch P.negation T.ops (nextWidthBy P.widthRule T.ops wx wz))
          else 0

lemma narrow_active_subset (e : ExtReg) (c : ℕ) :
    regQubitSet (e.narrow c).active ⊆ regQubitSet e.active := by
  intro q hq
  simp only [regQubitSet, ExtReg.narrow, ExtReg.withReserve, Reg.take, List.mem_toFinset] at hq ⊢
  exact List.mem_of_mem_take hq

/-- The plan a tree describes returns its live set and peaks at `peakNeed` above it. -/
theorem signedPlanOf_walk {P : ShorLoweringPolicy} (hP : P.Admissible) (t : ShorLoweringTree) :
    ∀ (phi : Angle) (x z : ExtReg) (n : ℕ), WorkspaceOK P t x z → ∀ L : Finset ℕ,
      regQubitSet x.active ⊆ L → regQubitSet z.active ⊆ L →
      _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
      after (lowerGateRec (signedPlanOf P t phi x z n)) true L = L ∧
      peak (scratchFor P.negation) (lowerGateRec (signedPlanOf P t phi x z n)) true L
        = L.card + peakNeed P t x.width z.width ∧
      WellFormed (lowerGateRec (signedPlanOf P t phi x z n)) true L := by
  induction t with
  | leaf =>
      intro phi x z n _ L hx hz _
      exact base_walk P.negation phi hx hz
  | bands =>
      intro phi x z n hws L hx hz hres
      exact policyPlan_walk hP phi x z n (workspaceOK_bands_iff.mp hws) _ rfl L hx hz hres
  | node band arity children ih =>
      intro phi x z n hws L hx hz hres
      have hxres := hws.x_reserve_sufficient
      have hzres := hws.z_reserve_sufficient
      simp only [reserveNeed] at hxres hzres
      simp only [signedPlanOf]
      cases hT : P.tableAt band with
      | none =>
          obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
          simp only [nodePlan]
          exact ⟨a, by rw [pk, peakNeed, hT]; rfl, w⟩
      | some T =>
          rw [hT] at hxres hzres
          have hnext := Policy.nextSignedWidthBy_eq_widthModel P.widthRule T.ops x z
          by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
          · have h' : arity = q T.k ∧ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width := by
              rw [hnext]; exact h
            have hspec := node_step hws.owned_disjoint hxres hzres h
            simp only [nodePlan, dite_eq_left h, lowerGateRec]
            refine stepPlanL_walk' (P := P) P.negation phi _ hspec.valid hspec.capacity
              (fun l => peakNeed P (children (Fin.cast h.1.symm l))
                (checkpointWidth P.widthRule T x.width z.width l.val)
                (checkpointWidth P.widthRule T x.width z.width l.val)) ?_ hx hz hres ?_
            · intro l i theta L' hxa hza hra
              have hok := childOK_of_stepSpec (need := fun l w => reserveNeed P (children l) w w)
                hspec (Fin.cast h.1.symm l) i
              obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec (Fin.cast h.1.symm l).val i
              obtain ⟨a', p', w'⟩ := ih (Fin.cast h.1.symm l) theta _ _
                (checkpointWidth P.widthRule T x.width z.width l.val) (workspaceOK_of_childOK hok) L'
                ((narrow_active_subset _ _).trans hxa) ((narrow_active_subset _ _).trans hza)
                (by simpa only [ExtReg.narrow_reserve] using hra)
              refine ⟨a', p'.trans ?_, w'⟩
              rw [ExtReg.narrow_width_of_le _ hlx, ExtReg.narrow_width_of_le _ hlz]
              rfl
            · rw [peakNeed, hT]
              simp only [hnext]
              rw [dite_eq_left (show arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < max x.width z.width
                from h)]
              omega
          · have h' : ¬ (arity = q T.k ∧ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width) := by
              rw [hnext]; exact h
            obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
            simp only [nodePlan, dite_eq_right h]
            exact ⟨a, by rw [pk, peakNeed, hT]; simp only [dite_eq_right h']; rfl, w⟩

/-- **The qubit count of a phase product lowered through a tree.** For an admissible policy,
every tree, every angle and every pair of operand registers with the reserve the tree needs:
started from any live set holding the operands and none of their reserves, the lowered circuit
returns that set, its peak, scratch included, is the set's size plus `peakNeed`, and it never
misuses a qubit. -/
theorem signedPhaseProductPeak (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (hws : WorkspaceOK P t x z) (L : Finset ℕ)
    (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    after (lowerSignedPhaseProd P t phi x z) true L = L ∧
    (lowerSignedPhaseProd P t phi x z).peakQubitsFor P.negation L = L.card + peakNeed P t x.width z.width ∧
    WellFormed (lowerSignedPhaseProd P t phi x z) true L :=
  signedPlanOf_walk hP t phi x z _ hws L hx hz hres

end Tree

end Shor

#print axioms Shor.QubitCount.bookkeeping_walk
#print axioms Shor.QubitCount.body_plan_walk
#print axioms Shor.QubitCount.stepPlanL_walk
#print axioms Shor.QubitCount.policyPlan_walk
#print axioms Shor.Tree.signedPlanOf_walk
#print axioms Shor.Tree.signedPhaseProductPeak
