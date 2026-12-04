import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreePeak
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Policy
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# Qubit count: the controlled phase product lowered through a tree

The controlled twin of `TreePeak.lean`. A controlled step's body is the uncontrolled body with its
checkpoints controlled (`controlPhaseLeaves`), so with the control live it walks as the uncontrolled
one: the lowered controlled signed phase product of any tree returns the live set it started from,
and its peak, scratch included, is that set's size plus the same `Tree.peakNeed`.

* `cbody_plan_walk`, `cStepPlanL_walk`: `body_plan_walk`, `stepPlanL_walk` with the controlled
  builders (`Tree.cStepPlanL` is a cast of the sequence; `lowerGateRec_mpr_gate_of_eq` erases it);
* the `bands` tree is the policy's own controlled plan, whose walk is upstream's
  `cSignedPhaseProductPeak` (`Policy.lowerCSignedPhaseProd_eq_of` relabels it);
* `Tree.cSignedPlanOf_walk`: by recursion on the tree, the children on their narrowed slots with the
  control outside them (`ctrlDisjoint_child`, `ExtReg.ctrlDisjoint_narrow`).
-/

namespace Shor
namespace QubitCount

open Gate Operations
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy)

section Body

variable {k : ℕ}

/-- The controlled body of a level, its checkpoints lowered by any plans: as `body_plan_walk`. -/
theorem cbody_plan_walk (m : NegationMethod) {P : ShorLoweringPolicy} (hk : 1 < k) (ctrl : ℕ)
    (phi : Angle) (coeff : Fin (q k) → ℚ) (st : LayoutState k) (n : ℕ)
    (recurse : ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i)))
    (e : Fin (q k) → ℕ) (L : Finset ℕ)
    (hact : ∀ i, regQubitSet (st.xslot i).active ⊆ L ∧ regQubitSet (st.zslot i).active ⊆ L)
    (hrec : ∀ l i theta,
      after (lowerGateRec (recurse l i theta)) true L = L ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L = L.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L)
    {W : ℕ} (hW : ∀ i, (st.xslot i).width = W ∧ (st.zslot i).width = W) :
    ∀ ops : List (AnnotatedOp k),
      after (lowerGateRec
          (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) n ctrl phi coeff st recurse ops)) true L = L ∧
      peak (scratchFor m)
          (lowerGateRec (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) n ctrl phi coeff st recurse ops))
          true L
        = L.card + max (annMax e ops) (annScratch m W ops) ∧
      WellFormed (lowerGateRec
          (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) n ctrl phi coeff st recurse ops)) true L := by
  have touch : ∀ u : LowGate, TouchIn L u →
      after u true L = L ∧ peak (scratchFor m) u true L = L.card + tmax (scratchFor m) u ∧
        WellFormed u true L :=
    fun u hu => touch_walk_anc (scratchFor m) L u hu true
  intro ops
  induction ops with
  | nil =>
      simp [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after, peak, WellFormed, annMax,
        annScratch]
  | cons a rest ih =>
      obtain ⟨op, term?⟩ := a
      obtain ⟨ia, ip, ig⟩ := ih
      cases op with
      | shiftL i j =>
          obtain ⟨a1, p1, w1⟩ := touch (.ShiftL (st.xslot i) j) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.ShiftL (st.zslot i) j) (hact i).2
          simp only [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_ShiftL, scratchFor_ShiftL, Policy.opScratch]
          omega
      | shiftR i j =>
          obtain ⟨a1, p1, w1⟩ := touch (.ShiftR (st.xslot i) j) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.ShiftR (st.zslot i) j) (hact i).2
          simp only [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_ShiftR, scratchFor_ShiftR, Policy.opScratch]
          omega
      | negate i =>
          obtain ⟨a1, p1, w1⟩ := touch (.Negate (st.xslot i)) (hact i).1
          obtain ⟨a2, p2, w2⟩ := touch (.Negate (st.zslot i)) (hact i).2
          simp only [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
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
          simp only [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
          rw [a1, a2, ia, p1, p2, ip]
          refine ⟨rfl, ?_, w1, w2, ig⟩
          simp only [annMax, annScratch, tmax_AddScaled, scratchFor_AddScaled, Policy.opScratch]
          omega
      | phaseProduct i =>
          cases term? with
          | none =>
              simp only [planCompileAnnotatedOpsToCSignedGateAuxL]
              refine ⟨ia, ip.trans ?_, ig⟩
              simp only [annMax, annScratch, Policy.opScratch]
              omega
          | some l =>
              obtain ⟨a1, p1, w1⟩ := hrec l i (phi * coeff l)
              simp only [planCompileAnnotatedOpsToCSignedGateAuxL, lowerGateRec, after_seq, peak_seq, wf_seq]
              -- the leaf's plan is indexed by `controlPhaseLeaves ctrl (SignedPhaseProd …)` here and by
              -- `CSignedPhaseProd …` in `hrec` (equal by unfolding), so rewrite up to unfolding
              erw [a1, ia, p1, ip]
              refine ⟨rfl, ?_, w1, ig⟩
              simp only [annMax, annScratch, Policy.opScratch]
              omega

end Body

section Level

variable {P : ShorLoweringPolicy} {x z : ExtReg} {T : ToomCookTable}

/-- `Tree.cStepPlanL` lowers to its allocation, controlled body and deallocation in sequence. -/
theorem lowerGateRec_cStepPlanL (ctrl : ℕ) (phi : Angle) (layout : Gate.PhaseProductLayout x z T.k)
    (recurse : ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (Gate.CSignedPhaseProd ctrl theta ((dstOf P.widthRule layout T.ops).xslot i)
          ((dstOf P.widthRule layout T.ops).zslot i))) :
    lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse) =
      (lowerGateRec (planCompileSignedAllocations (P := P) (nextSignedWidthBy P.widthRule x z T.ops)
          (srcOf layout) (dstOf P.widthRule layout T.ops)) ;;
        (lowerGateRec (planCompileAnnotatedOpsToCSignedGateAuxL (hk := T.hk)
            (nextSignedWidthBy P.widthRule x z T.ops) ctrl phi
            (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts)
            (dstOf P.widthRule layout T.ops) recurse (annotatePhaseTermsAux T.k 0 T.ops)) ;;
          lowerGateRec (planCompileSignedDeallocations (P := P) (nextSignedWidthBy P.widthRule x z T.ops)
            (srcOf layout) (dstOf P.widthRule layout T.ops)))) := by
  unfold Tree.cStepPlanL
  dsimp only
  rw [lowerGateRec_mpr_gate_of_eq (P := P)
    (hUV := by
      simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
        controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
        controlPhaseLeaves_compileSignedDeallocations])]
  rfl

/-- `stepPlanL_walk` for `Tree.cStepPlanL`, with the control live. -/
theorem cStepPlanL_walk (m : NegationMethod) (ctrl : ℕ) (phi : Angle)
    (layout : Gate.PhaseProductLayout x z T.k) (hv : layout.Valid)
    (hcap : (srcOf layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    (recurse : ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (Gate.CSignedPhaseProd ctrl theta ((dstOf P.widthRule layout T.ops).xslot i)
          ((dstOf P.widthRule layout T.ops).zslot i)))
    (e : Fin (q T.k) → ℕ)
    (hrec : ∀ l i theta (L' : Finset ℕ), ctrl ∈ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).active ⊆ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).active ⊆ L' →
      _root_.Disjoint L' (regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).reserve ∪
        regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).reserve) →
      after (lowerGateRec (recurse l i theta)) true L' = L' ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L' = L'.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L')
    {L : Finset ℕ} (hc : ctrl ∈ L) (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    after (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L
      = L.card + (immediateXNeedBy P.widthRule T.ops x.width z.width
          + immediateZNeedBy P.widthRule T.ops x.width z.width)
        + max (annMax e (annotatePhaseTermsAux T.k 0 T.ops))
            (Policy.opsScratch m T.ops (nextSignedWidthBy P.widthRule x z T.ops)) ∧
    WellFormed (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L := by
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
  obtain ⟨aB, pB, wB⟩ := cbody_plan_walk m T.hk ctrl phi
    (cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts) (dstOf P.widthRule layout T.ops)
    (nextSignedWidthBy P.widthRule x z T.ops) recurse e
    (L ∪ allocSet (srcOf layout) (dstOf P.widthRule layout T.ops) T.k) hact
    (fun l i theta => hrec l i theta _ (Finset.mem_union_left _ hc) (hact i).1 (hact i).2
      (dst_reserve_disjoint hv hcap hres i))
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
  rw [lowerGateRec_cStepPlanL]
  simp only [after_seq, peak_seq, wf_seq]
  rw [aA, hA, aB, aD, hD, pA, hPA, pB, pD, hPD]
  refine ⟨rfl, ?_, wA, wB, wD⟩
  rw [card_allocSet hfresh, sum_bits hcap, annScratch_annotate m]
  omega

/-- `cStepPlanL_walk` with the peak named. -/
theorem cStepPlanL_walk' (m : NegationMethod) (ctrl : ℕ) (phi : Angle)
    (layout : Gate.PhaseProductLayout x z T.k) (hv : layout.Valid)
    (hcap : (srcOf layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops))
    {recurse : ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
      PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
        (Gate.CSignedPhaseProd ctrl theta ((dstOf P.widthRule layout T.ops).xslot i)
          ((dstOf P.widthRule layout T.ops).zslot i))}
    (e : Fin (q T.k) → ℕ)
    (hrec : ∀ l i theta (L' : Finset ℕ), ctrl ∈ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).active ⊆ L' →
      regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).active ⊆ L' →
      _root_.Disjoint L' (regQubitSet ((dstOf P.widthRule layout T.ops).xslot i).reserve ∪
        regQubitSet ((dstOf P.widthRule layout T.ops).zslot i).reserve) →
      after (lowerGateRec (recurse l i theta)) true L' = L' ∧
      peak (scratchFor m) (lowerGateRec (recurse l i theta)) true L' = L'.card + e l ∧
      WellFormed (lowerGateRec (recurse l i theta)) true L')
    {L : Finset ℕ} (hc : ctrl ∈ L) (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) {V : ℕ}
    (hV : L.card + (immediateXNeedBy P.widthRule T.ops x.width z.width
          + immediateZNeedBy P.widthRule T.ops x.width z.width)
        + max (annMax e (annotatePhaseTermsAux T.k 0 T.ops))
            (Policy.opsScratch m T.ops (nextSignedWidthBy P.widthRule x z T.ops)) = V) :
    after (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L = V ∧
    WellFormed (lowerGateRec (Tree.cStepPlanL P T ctrl phi x z layout recurse)) true L := by
  obtain ⟨a, pk, w⟩ := cStepPlanL_walk m ctrl phi layout hv hcap recurse e hrec hc hx hz hres
  exact ⟨a, pk.trans hV, w⟩

end Level

/-- A naive controlled base case leaves the live set alone and adds nothing to it. -/
lemma cbase_walk (m : NegationMethod) {P : ShorLoweringPolicy} {n : ℕ} (ctrl : ℕ) (phi : Angle)
    {x z : ExtReg} {L : Finset ℕ} (hc : ctrl ∈ L) (hx : regQubitSet x.active ⊆ L)
    (hz : regQubitSet z.active ⊆ L) :
    after (lowerGateRec (PhaseLoweringPlan.cSignedBase (P := P) (initSize := n) ctrl phi x z)) true L = L ∧
    peak (scratchFor m) (lowerGateRec (PhaseLoweringPlan.cSignedBase (P := P) (initSize := n) ctrl phi x z))
      true L = L.card ∧
    WellFormed (lowerGateRec (PhaseLoweringPlan.cSignedBase (P := P) (initSize := n) ctrl phi x z)) true L :=
  touch_walk_quiet m L _ (touchIn_cnaive phi hc hx hz) (tmax_cnaive m ctrl phi x z) true

end QubitCount

namespace Tree

open QubitCount
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy)

/-- The controlled plan a tree describes returns its live set and peaks at `peakNeed` above it,
with the control live. -/
theorem cSignedPlanOf_walk {P : ShorLoweringPolicy} (hP : P.Admissible) (ctrl : ℕ) (t : ShorLoweringTree) :
    ∀ (phi : Angle) (x z : ExtReg) (n : ℕ), CWorkspaceOK P t ctrl x z → ∀ L : Finset ℕ, ctrl ∈ L →
      regQubitSet x.active ⊆ L → regQubitSet z.active ⊆ L →
      _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
      after (lowerGateRec (cSignedPlanOf P ctrl t phi x z n)) true L = L ∧
      peak (scratchFor P.negation) (lowerGateRec (cSignedPlanOf P ctrl t phi x z n)) true L
        = L.card + peakNeed P t x.width z.width ∧
      WellFormed (lowerGateRec (cSignedPlanOf P ctrl t phi x z n)) true L := by
  induction t with
  | leaf =>
      intro phi x z n _ L hc hx hz _
      exact cbase_walk P.negation ctrl phi hc hx hz
  | bands =>
      intro phi x z n hws L hc hx hz hres
      have h := QubitCount.cSignedPhaseProductPeak P hP ctrl phi x z (cWorkspaceOK_bands_iff.mp hws) L hc hx hz hres
      rw [Policy.lowerCSignedPhaseProd_eq_of P ctrl phi x z n _ rfl] at h
      exact h
  | node band arity children ih =>
      intro phi x z n hws L hc hx hz hres
      have hxres := hws.x_reserve_sufficient
      have hzres := hws.z_reserve_sufficient
      simp only [reserveNeed] at hxres hzres
      simp only [cSignedPlanOf]
      cases hT : P.tableAt band with
      | none =>
          obtain ⟨a, pk, w⟩ := cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
          simp only [cNodePlan]
          exact ⟨a, by rw [pk, peakNeed, hT]; rfl, w⟩
      | some T =>
          rw [hT] at hxres hzres
          have hnext := Policy.nextSignedWidthBy_eq_widthModel P.widthRule T.ops x z
          by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
          · have hspec := node_step hws.owned_disjoint hxres hzres h
            have hctrlLayout := Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hspec.valid
              hws.control_disjoint
            simp only [cNodePlan, dite_eq_left h, lowerGateRec]
            refine cStepPlanL_walk' (P := P) P.negation ctrl phi _ hspec.valid hspec.capacity
              (fun l => peakNeed P (children (Fin.cast h.1.symm l))
                (checkpointWidth P.widthRule T x.width z.width l.val)
                (checkpointWidth P.widthRule T x.width z.width l.val)) ?_ hc hx hz hres ?_
            · intro l i theta L' hcL hxa hza hra
              have hok := childOK_of_stepSpec (need := fun l w => reserveNeed P (children l) w w)
                hspec (Fin.cast h.1.symm l) i
              obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec (Fin.cast h.1.symm l).val i
              obtain ⟨a', p', w'⟩ := ih (Fin.cast h.1.symm l) theta _ _
                (checkpointWidth P.widthRule T x.width z.width l.val)
                (cWorkspaceOK_of_childOK hok
                  (ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child (R := P.widthRule) (T := T) hctrlLayout i) _ _))
                L' hcL ((narrow_active_subset _ _).trans hxa) ((narrow_active_subset _ _).trans hza)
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
            obtain ⟨a, pk, w⟩ := cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
            simp only [cNodePlan, dite_eq_right h]
            exact ⟨a, by rw [pk, peakNeed, hT]; simp only [dite_eq_right h']; rfl, w⟩

/-- **The qubit count of a controlled phase product lowered through a tree.** For an admissible
policy, every tree, every control, angle and pair of operand registers with the reserve the tree
needs and the control outside them: started from any live set holding the control and the operands
and none of their reserves, the lowered circuit returns that set, its peak, scratch included, is the
set's size plus `peakNeed`, and it never misuses a qubit. -/
theorem cSignedPhaseProductPeak (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (hws : CWorkspaceOK P t ctrl x z) (L : Finset ℕ)
    (hc : ctrl ∈ L) (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    after (lowerCSignedPhaseProd P t ctrl phi x z) true L = L ∧
    (lowerCSignedPhaseProd P t ctrl phi x z).peakQubitsFor P.negation L
      = L.card + peakNeed P t x.width z.width ∧
    WellFormed (lowerCSignedPhaseProd P t ctrl phi x z) true L :=
  cSignedPlanOf_walk hP ctrl t phi x z _ hws L hc hx hz hres

end Tree

end Shor

#print axioms Shor.QubitCount.cbody_plan_walk
#print axioms Shor.QubitCount.cStepPlanL_walk
#print axioms Shor.Tree.cSignedPlanOf_walk
#print axioms Shor.Tree.cSignedPhaseProductPeak
