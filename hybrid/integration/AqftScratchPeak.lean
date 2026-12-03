import AqftCoherent

/-!
# The reference core's peak with an approximate `scratch` role

`AqftReferencePeak.aqftCore_fact` covers a `scratch` role that is exact. With `classic m` or `directCT t`
on the scratch role the core's walk differs at one place: Step 3 (`CmpGeConst`/`CSubConst`) leaves the
scratch register's first reserve qubit `U` live, and the exact Step-4 QFT is what released it (its first
phase product's x-pool starts with `U`). A direct-phase transform touches only the active register, so
`U` stays live into the Step-4 product `PhaseProdUsing … ws` -- whose z-side extension is exactly `U`
(`ws.zExt = scratch`). That product releases it (`pp_prelive`: from `L ∪ U` it ends and peaks exactly as
from `L`), so the multiplication still returns to its start set. Its peak is ForShor's eight-phase timeline
with the work, data and scratch QFT entries replaced by the driver's terms (`aqftModMulPeakS`), the
prelive transform's one qubit being under Step 3's term.

* `pp_prelive`, `step4_scratch_fwd`, `aqftCore_fact_scratch`;
* `aqftCore_factS`: every scratch choice but `arithmeticCT` (exact: `aqftCore_fact`), one formula;
* seams: `aqftMeasured_factS` (measured loop), `aqftCoherent_factS` (coherent chain).
-/

namespace Hybrid.AqftPeak

open Shor Shor.QubitCount ArithmeticAQFT Gate

/-- ForShor's eight phase peaks with the work, data and scratch QFT entries the driver's terms. -/
def aqftModMulPeakS (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler)
    (ctx : ArithmeticContext) : ℕ :=
  (aqftModMulPhasePeaks F (ppPeakL F)
    (roleTerm F ctx.work.width (A.choice .work))
    (roleTerm F (ctx.data.width + 1) (A.choice .dataCarry))
    ctx.data.width ctx.data.capacity ctx.work.width ctx.work.capacity ctx.scratch.width
    ctx.scratch.capacity).set 5 (roleTerm F ctx.scratch.width (A.choice .scratch)) |>.foldr max 0

/-- With an exact scratch role it is `aqftModMulPeak`. -/
theorem aqftModMulPeakS_exact {A : ArithmeticPolicy} {F : PhaseProductLowerer.Facts A.compiler}
    {ctx : ArithmeticContext} (h : A.choice .scratch = .exact) :
    aqftModMulPeakS A F ctx = aqftModMulPeak A F ctx := by
  simp [aqftModMulPeakS, aqftModMulPeak, aqftModMulPhasePeaks, h, roleTerm]

theorem seq_fwd (anc : LowGate → ℕ) (U V : LowGate) (L : Finset ℕ) :
    after (U ;; V) true L = after V true (after U true L) ∧
      peak anc (U ;; V) true L = max (peak anc U true L) (peak anc V true (after U true L)) := ⟨rfl, rfl⟩

/-- Two extensions, then anything: started with the second extension's qubit already live, the walk ends and
peaks as from the set without it. -/
theorem extend_prelive (anc : LowGate → ℕ) (xe ze : ExtReg) (R : LowGate) (L : Finset ℕ) :
    after (.zeroExtend xe 1 ;; (.zeroExtend ze 1 ;; R)) true (L ∪ allocBits ze 1) =
        after (.zeroExtend xe 1 ;; (.zeroExtend ze 1 ;; R)) true L ∧
      peak anc (.zeroExtend xe 1 ;; (.zeroExtend ze 1 ;; R)) true (L ∪ allocBits ze 1) =
        peak anc (.zeroExtend xe 1 ;; (.zeroExtend ze 1 ;; R)) true L := by
  have hM : L ∪ allocBits ze 1 ∪ allocBits xe 1 ∪ allocBits ze 1 = L ∪ allocBits xe 1 ∪ allocBits ze 1 := by
    ext q; simp only [Finset.mem_union]; tauto
  have c1 : (L ∪ allocBits ze 1).card ≤ (L ∪ allocBits xe 1 ∪ allocBits ze 1).card :=
    Finset.card_le_card (by intro q; simp only [Finset.mem_union]; tauto)
  have c2 : (L ∪ allocBits ze 1 ∪ allocBits xe 1).card = (L ∪ allocBits xe 1 ∪ allocBits ze 1).card := by
    congr 1; ext q; simp only [Finset.mem_union]; tauto
  have c3 : L.card ≤ (L ∪ allocBits xe 1 ∪ allocBits ze 1).card :=
    Finset.card_le_card (by intro q; simp only [Finset.mem_union]; tauto)
  have c4 : (L ∪ allocBits xe 1).card ≤ (L ∪ allocBits xe 1 ∪ allocBits ze 1).card :=
    Finset.card_le_card Finset.subset_union_left
  simp only [after, peak, move, ite_true]
  rw [hM, c2]
  refine ⟨rfl, ?_⟩
  generalize peak anc R true (L ∪ allocBits xe 1 ∪ allocBits ze 1) = p
  simp only [max_self]
  omega

/-- **A phase product whose z-side extension qubit is already live** ends and peaks as from the set without it. -/
theorem pp_prelive (Lw : PhaseProductLowerer) (phi : Angle) {x z : Reg} (ws : PhaseProdWorkspace x z)
    (hw : Lw.GateWorkspaceOK (PhaseProdUsing phi x z ws)) (L : Finset ℕ) :
    after (Lw.lowerGate (PhaseProdUsing phi x z ws) hw) true (L ∪ allocBits ws.zExt 1) =
        after (Lw.lowerGate (PhaseProdUsing phi x z ws) hw) true L ∧
      peak (scratchFor Lw.policy.negation) (Lw.lowerGate (PhaseProdUsing phi x z ws) hw) true (L ∪ allocBits ws.zExt 1) =
        peak (scratchFor Lw.policy.negation) (Lw.lowerGate (PhaseProdUsing phi x z ws) hw) true L :=
  extend_prelive _ ws.xExt ws.zExt _ L

section Scratch
variable {A : ArithmeticPolicy} {F : PhaseProductLowerer.Facts A.compiler} {ctx : ArithmeticContext} {L : Finset ℕ}
  (hP : A.compiler.policy.Admissible)
  (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
  (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t) (hcs0 : A.choice .scratch ≠ .exact)
  (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)

/-- The rest of Step 4 after the compute multiplication: difference, sign copy, difference back, the
uncompute multiplication (it is `step4Plan`'s tail by `rfl`). -/
def step4Rest (ctx : ArithmeticContext) : ArithmeticPlan :=
  let diff : ArithmeticPlan :=
    .atom (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) rfl
  let sign := cmpLtNWSignQubit ctx.scratch
    (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))
  .seq diff <|
    .seq (.atom (Gate.CNOT sign ctx.flag) rfl) <|
    .seq (.adj diff) <|
    .adj (comparatorMulPlan ctx .step4UncomputeExit .step4UncomputeEnter)

theorem step4Plan_eq (ctx : ArithmeticContext) :
    step4Plan ctx = .seq (comparatorMulPlan ctx .step4ComputeEnter .step4ComputeExit) (step4Rest ctx) := rfl

include hcs hcs0 h in
/-- A scratch-site transform of a direct-phase choice, from any live set holding the scratch register. -/
theorem scratch_site_fwd (s : Site) (hs : siteRole s = .scratch) (hw) (d : Bool) {M : Finset ℕ} (hM : L ⊆ M) :
    after ((ArithmeticPlan.qft s).lower A ctx hw) d M = M ∧
      peak (scratchFor A.compiler.policy.negation) ((ArithmeticPlan.qft s).lower A ctx hw) d M = M.card := by
  have hr : regQubitSet (siteRegister ctx s).active ⊆ M := by
    have : (siteRegister ctx s) = ctx.hstep4.mulWorkspace.zExt := by cases s <;> simp_all [siteRole, siteRegister]
    rw [this, mulWs_zExt ctx.hstep4]
    exact h.scratch_live.trans hM
  have hl : ArithmeticPlan.lower A ctx (.qft s) hw =
      (A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) hw := rfl
  rw [hl, hs]
  have e1 := hcs
  have e0 := hcs0
  revert e1 e0
  cases A.choice Role.scratch with
  | exact => intro _ h0; exact absurd rfl h0
  | classic m =>
    intro _ _
    obtain ⟨a, p, -⟩ := Hybrid.lowerPlan_fact A.compiler.policy.negation (truncPlan _ m) hr d
    exact ⟨a, p.trans (Nat.add_zero _)⟩
  | directCT t =>
    intro _ _
    obtain ⟨a, p, -⟩ := Hybrid.lowerPlan_fact A.compiler.policy.negation (leadingPlan _ t) hr d
    exact ⟨a, p.trans (Nat.add_zero _)⟩
  | arithmeticCT t => intro h1 _; exact absurd rfl (h1 t)

include F hP hcs hcs0 h in
/-- **Step 4 with a direct-phase scratch role**, from the set Step 3 leaves (`L ∪ U`): it ends at `L`. -/
theorem step4_scratch_fwd (hw : A.compiler.GateWorkspaceOK ((step4Plan ctx).erase ctx)) :
    after ((step4Plan ctx).lower A ctx hw) true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor A.compiler.policy.negation) ((step4Plan ctx).lower A ctx hw) true (L ∪ allocBits ctx.scratch 1) =
        L.card + max 1 (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
          (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
          (1 + negationScratch A.compiler.policy.negation ctx.scratch.width)) := by
  have hz := mulWs_zExt ctx.hstep4
  have hU : _root_.Disjoint (allocBits ctx.scratch 1) L :=
    Finset.disjoint_of_subset_left (allocBits_subset_reserve _ 1) h.scratch_res.symm
  have hcardU : (L ∪ allocBits ctx.scratch 1).card = L.card + 1 := by
    rw [Finset.card_union_of_disjoint hU.symm, card_allocBits _ (scratch_canGrow ctx.hstep4)]
  have hres : _root_.Disjoint L (regQubitSet ctx.hstep4.mulWorkspace.xReserve ∪ regQubitSet ctx.hstep4.mulWorkspace.zReserve) := by
    rw [ctx.hstep4.mul_xReserve_eq, ctx.hstep4.mul_zReserve_eq]; exact h.res_ws
  have hz' : ctx.hstep4.mulWorkspace.zExt = ctx.scratch := hz
  -- the four pieces of the lowered Step 4, as the plan lowers them
  set QE := (ArithmeticPlan.qft .step4ComputeEnter).lower A ctx hw.1.1
  set PPa := (ArithmeticPlan.atom (PhaseProdUsing ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ))
    ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace) rfl).lower A ctx hw.1.2.1
  set QX := (ArithmeticPlan.qft .step4ComputeExit).lower A ctx hw.1.2.2
  set RE := (step4Rest ctx).lower A ctx hw.2
  have fQ := scratch_site_fwd hcs hcs0 h .step4ComputeEnter rfl hw.1.1 true
    (Finset.subset_union_left (s₂ := allocBits ctx.scratch 1))
  have pp := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.hstep4.mulWorkspace
    ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) h.work_live h.scratch_live hres true
  have wPP : after PPa true L = L ∧ peak (scratchFor A.compiler.policy.negation) PPa true L =
      L.card + (2 + ppPeakL F (regSize ctx.work.active + 1) (regSize ctx.hstep4.mulWorkspace.xReserve - 1)
        (regSize ctx.scratch.active + 1) (regSize ctx.hstep4.mulWorkspace.zReserve - 1)) := by
    obtain ⟨a, p⟩ := lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP _ hw.1.2.1 true L pp.1
    exact ⟨a.trans pp.2.1, p.trans pp.2.2⟩
  have pre : after PPa true (L ∪ allocBits ctx.scratch 1) = after PPa true L ∧
      peak (scratchFor A.compiler.policy.negation) PPa true (L ∪ allocBits ctx.scratch 1) =
        peak (scratchFor A.compiler.policy.negation) PPa true L := by
    have := pp_prelive A.compiler ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) ctx.hstep4.mulWorkspace hw.1.2.1 L
    rw [hz'] at this
    exact this
  have fQ' := scratch_site_fwd hcs hcs0 h .step4ComputeExit rfl hw.1.2.2 false (subset_rfl (a := L))
  -- the rest from L
  have dif := diff_factsL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) (L := L) (ctx.data.grow 1) ctx.hstep4.data_can_grow
    (regSize ctx.work.active) h.data_live h.scratch_live h.data_res
  have hsign : ∀ hlt, cmpLtNWSignQubit ctx.scratch hlt ∈ L := fun hlt => by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  have reg (s : Site) (hs : siteRole s = .scratch) : siteRegister ctx s = ctx.scratch := by
    rw [← hz']; cases s <;> simp_all [siteRole, siteRegister]
  have uSite (s : Site) (hs : siteRole s = .scratch) (d : Bool) : PFact A F ctx (.qft s) d L L (L.card + 0) := by
    have := PFact.site (A := A) (F := F) (ctx := ctx) (L := L) s (by rw [hs]; exact hcs) (by rw [reg s hs]; exact h.scratch_live)
      (by rw [reg s hs]; exact h.scratch_res) d
    refine this.congr_peak ?_
    rw [hs]
    have hca := hcs
    revert hcs0 hca
    cases A.choice Role.scratch <;> simp [roleTerm]
  have ppB := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.hstep4.mulWorkspace
    ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) h.work_live h.scratch_live hres false
  have mulU := PFact.adj (d := true) (PFact.seqB (PFact.seqB (PFact.adj (uSite .step4UncomputeEnter rfl true))
    (PFact.atom rfl ppB)) (uSite .step4UncomputeExit rfl false))
  have rest := PFact.seq (PFact.atom rfl dif.1) (PFact.seq (PFact.atom rfl (SFactL.CNOT (hsign (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) h.flag_mem true))
    (PFact.seq (PFact.adj (PFact.atom rfl dif.2)) mulU))
  obtain ⟨aR, pR⟩ := lower_walk_aqft A F ctx hP (step4Rest ctx) hw.2 true L rest.1
  replace aR := aR.trans rest.2.1
  replace pR := pR.trans rest.2.2
  -- assemble: Step 4 lowers to (QE ;; (PPa ;; QX†)) ;; RE
  have key : after ((QE ;; (PPa ;; .adj QX)) ;; RE) true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor A.compiler.policy.negation) ((QE ;; (PPa ;; .adj QX)) ;; RE) true (L ∪ allocBits ctx.scratch 1) =
        L.card + max 1 (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
          (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
          (1 + negationScratch A.compiler.policy.negation ctx.scratch.width)) := by
    simp only [after, peak, Bool.not_true]
    obtain ⟨a1, p1⟩ := fQ
    obtain ⟨a3, p3⟩ := fQ'
    have a3' : after QX false L = L := a3
    have p3' : peak (scratchFor A.compiler.policy.negation) QX false L = L.card := p3
    have aR' : after RE true L = L := aR
    have pR' : peak (scratchFor A.compiler.policy.negation) RE true L = _ := pR
    rw [a1, p1, pre.1, pre.2, wPP.1, wPP.2, a3', p3', aR', pR', hcardU, ctx.hstep4.mul_xReserve_eq,
      ctx.hstep4.mul_zReserve_eq]
    refine ⟨rfl, ?_⟩
    simp only [show regSize ctx.work.active = ctx.work.width from rfl,
      show regSize ctx.scratch.active = ctx.scratch.width from rfl]
    have e1 : regSize ctx.work.reserve - 1 = ctx.work.capacity - 1 := rfl
    have e2 : regSize ctx.scratch.reserve - 1 = ctx.scratch.capacity - 1 := rfl
    rw [e1, e2]
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  exact key

include F hP hcw hcd hcs hcs0 h in
/-- **The reference core with a direct-phase scratch role** returns to its `MulSpace` start set and peaks at
`|L| + aqftModMulPeakS`. -/
theorem aqftCore_fact_scratch (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L = L.card + aqftModMulPeakS A F ctx := by
  have H : A.compiler.GateWorkspaceOK ((refCorePlan ctx).erase ctx) := corePlan_erase ctx ▸ hw
  have f1 := step1_pfact (A := A) (F := F) hcw h
  have f2 := step2_pfact (A := A) (F := F) hcd h
  have f5 := step5_pfact (A := A) (F := F) hcw h
  obtain ⟨a1, p1⟩ := lower_walk_aqft A F ctx hP (step1Plan ctx) H.1 true L f1.1
  obtain ⟨a2, p2⟩ := lower_walk_aqft A F ctx hP (step2Plan ctx) H.2.1 true L f2.1
  obtain ⟨a5, p5⟩ := lower_walk_aqft A F ctx hP (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) H.2.2.2.2 true L f5.1
  have s3 := step3_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h
  obtain ⟨a3, p3⟩ := lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP _ H.2.2.1 true L s3.1
  obtain ⟨a4, p4⟩ := step4_scratch_fwd (F := F) hP hcs hcs0 h H.2.2.2.1
  have key : ∀ (S1 S2 S3 S4 S5 : LowGate),
      after S1 true L = L → peak (scratchFor A.compiler.policy.negation) S1 true L = pPeak A F ctx (step1Plan ctx) true L →
      after S2 true L = L → peak (scratchFor A.compiler.policy.negation) S2 true L = pPeak A F ctx (step2Plan ctx) true L →
      after S3 true L = L ∪ allocBits ctx.scratch 1 →
      peak (scratchFor A.compiler.policy.negation) S3 true L = L.card + step3Peak A.compiler.policy.negation ctx.scratch.width →
      after S4 true (L ∪ allocBits ctx.scratch 1) = L →
      peak (scratchFor A.compiler.policy.negation) S4 true (L ∪ allocBits ctx.scratch 1) =
        L.card + max 1 (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
          (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
          (1 + negationScratch A.compiler.policy.negation ctx.scratch.width)) →
      after S5 true L = L →
      peak (scratchFor A.compiler.policy.negation) S5 true L = pPeak A F ctx (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) true L →
      after (S1 ;; (S2 ;; (S3 ;; (S4 ;; S5)))) true L = L ∧
        peak (scratchFor A.compiler.policy.negation) (S1 ;; (S2 ;; (S3 ;; (S4 ;; S5)))) true L = L.card + aqftModMulPeakS A F ctx := by
    intro S1 S2 S3 S4 S5 e1 q1 e2 q2 e3 q3 e4 q4 e5 q5
    simp only [after, peak]
    rw [e1, e2, e3, e4, e5, q1, q2, q3, q4, q5, f1.2.2, f2.2.2, f5.2.2]
    refine ⟨rfl, ?_⟩
    have hn := one_le_negationScratch A.compiler.policy.negation ctx.scratch.width
    have ht : roleTerm F ctx.scratch.width (A.choice .scratch) = 0 := by
      revert hcs hcs0; cases A.choice Role.scratch <;> simp [roleTerm]
    simp only [aqftModMulPeakS, aqftModMulPhasePeaks, List.set, List.foldr, step3Peak, ht] at *
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  change after ((refCorePlan ctx).lower A ctx H) true L = L ∧
    peak (scratchFor A.compiler.policy.negation) ((refCorePlan ctx).lower A ctx H) true L = L.card + aqftModMulPeakS A F ctx
  exact key ((step1Plan ctx).lower A ctx H.1) ((step2Plan ctx).lower A ctx H.2.1) ((step3Plan ctx).lower A ctx H.2.2.1)
    ((step4Plan ctx).lower A ctx H.2.2.2.1) ((step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)).lower A ctx H.2.2.2.2)
    (a1.trans f1.2.1) p1 (a2.trans f2.2.1) p2 (a3.trans s3.2.1) (p3.trans s3.2.2) a4 p4 (a5.trans f5.2.1) p5

include F hP hcw hcd hcs h in
/-- **Every scratch choice but `arithmeticCT`**, one formula (exact: `aqftCore_fact`). -/
theorem aqftCore_factS (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L = L.card + aqftModMulPeakS A F ctx := by
  by_cases h0 : A.choice .scratch = .exact
  · rw [aqftModMulPeakS_exact h0]; exact aqftCore_fact hP hcw hcd h0 h hw
  · exact aqftCore_fact_scratch hP hcw hcd hcs h0 h hw

end Scratch

/-! ## Seams (S1) -/

/-- **The reference's measured run with the driver, any scratch choice but `arithmeticCT`** (peak). -/
theorem aqftMeasured_factS (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
    (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t) (ctxOf : ℕ → ArithmeticContext)
    (hw : ∀ j, A.compiler.GateWorkspaceOK (ctxOf j).coreGate) {c : ℕ} {L : Finset ℕ}
    (hc : c ∈ L) (m : ℕ)
    (hL : ∀ j < m, MulSpace (ctxOf j).data (ctxOf j).work (ctxOf j).scratch (ctxOf j).flag (ctxOf j).ctrl L) :
    Shor.Readout.MFact A.compiler.policy (Hybrid.lowRounds (fun j => buildCore A (ctxOf j) (hw j)) c m) L L
      (L.card + (Finset.range m).sup fun j => aqftModMulPeakS A F (ctxOf j)) :=
  Hybrid.lowRounds_fact (P := A.compiler.policy) _ _ hc m fun j hj => aqftCore_factS (F := F) hP hcw hcd hcs (hL j hj) (hw j)

/-- **The reference's coherent chain with the driver, any scratch choice but `arithmeticCT`** (forward walk). -/
theorem aqftCoherent_factS (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
    (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t) (ctxOf : ℕ → ℕ → ArithmeticContext)
    (hw : ∀ e c, A.compiler.GateWorkspaceOK (ctxOf e c).coreGate) {L : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (hL : ∀ i : Fin ctrls.length, MulSpace (ctxOf (e + i.1) (ctrls.get i)).data (ctxOf (e + i.1) (ctrls.get i)).work
      (ctxOf (e + i.1) (ctrls.get i)).scratch (ctxOf (e + i.1) (ctrls.get i)).flag (ctxOf (e + i.1) (ctrls.get i)).ctrl L) :
    after (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L =
        L.card + (Finset.range ctrls.length).sup fun i => aqftModMulPeakS A F (ctxOf (e + i) (ctrls.getD i 0)) := by
  have h := Hybrid.lowSteps_forward (scratchFor A.compiler.policy.negation) (fun e c => buildCore A (ctxOf e c) (hw e c))
    (fun k => aqftModMulPeakS A F (ctxOf k (ctrls.getD (k - e) 0))) ctrls e fun i => by
      have := aqftCore_factS (F := F) hP hcw hcd hcs (hL i) (hw _ _)
      simpa [List.getD_eq_getElem _ _ i.2] using this
  simpa using h

#print axioms extend_prelive
#print axioms pp_prelive
#print axioms step4_scratch_fwd
#print axioms aqftCore_fact_scratch
#print axioms aqftCore_factS
#print axioms aqftMeasured_factS
#print axioms aqftCoherent_factS

end Hybrid.AqftPeak
