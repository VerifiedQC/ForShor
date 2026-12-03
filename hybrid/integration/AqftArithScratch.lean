import AqftArithPeak

/-!
# `arithmeticCT t` on the reference core's scratch role (`R:aqft-reference-arith-scratch`)

Step 3 (`CmpGeConst`/`CSubConst`) leaves the scratch register's first reserve qubit `U` live. Under
`arithmeticCT t` the scratch role's transform is `tableCT` on the scratch register's own reserve pools
(`FourierChoice.circuit`), and the x-side pool starts with `U`: Step 4's first transform starts with its first
workspace qubit already live. This is the case ForShor's `qftPlan_walk` covers for its own QFT.

* `tableCT_prelive`: the table form of that case. With the register live and the pools not, started from
  `L ∪ firstOf X`, a table transform on at least two qubits ends at `L` and peaks at
  `|L| + approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t (regSize r)`; a narrower one is `.id`/`H` and leaves the set as it is. The
  recursion is `tableCT_fact`'s: the first split product's x-extension is the live qubit
  (`tableMiddle_prelive`, via `extend_prelive_x`), and ForShor's wrapper releases it.
* `tableCT_reserve_prelive`: on an `ExtReg` of width `≥ 2` with `TableReserveOK`, the table's first workspace qubit
  is `allocBits r 1`.
* `step4_arith_fwd`: Step 4 with `arithmeticCT t` on the scratch role, from `L ∪ U`, ends at `L`.
* `aqftCore_factA_arith`; `aqftCore_factAll`: **every** `work` / `dataCarry` / `scratch` choice, one formula
  `aqftModMulPeakS`, given forshor_aqft's `ReserveFits` on the three role registers.
* Seams (S1): `aqftMeasured_factAll`, `aqftCoherent_factAll`.
-/

namespace Hybrid.AqftPeak

open Shor Shor.QubitCount ArithmeticAQFT Gate

/-! ## The table transform with its first workspace qubit already live -/

/-- One extension, then anything: started with the extension's qubit already live, the walk ends and peaks
as from the set without it. -/
theorem extend_prelive_x (anc : LowGate → ℕ) (xe : ExtReg) (R : LowGate) (L : Finset ℕ) :
    after (.zeroExtend xe 1 ;; R) true (L ∪ allocBits xe 1) = after (.zeroExtend xe 1 ;; R) true L ∧
      peak anc (.zeroExtend xe 1 ;; R) true (L ∪ allocBits xe 1) =
        peak anc (.zeroExtend xe 1 ;; R) true L := by
  have hM : L ∪ allocBits xe 1 ∪ allocBits xe 1 = L ∪ allocBits xe 1 := by
    rw [Finset.union_assoc, Finset.union_idempotent]
  have c : L.card ≤ (L ∪ allocBits xe 1).card := Finset.card_le_card Finset.subset_union_left
  simp only [after, peak, move, ite_true]
  rw [hM]
  refine ⟨rfl, ?_⟩
  generalize peak anc R true (L ∪ allocBits xe 1) = p
  simp only [max_self]
  omega

section Table
variable {L : PhaseProductLowerer} {t : ℕ}

/-- **A split product of the table with its x-side extension qubit already live** ends and peaks as from the
set without it. -/
theorem tableMiddle_prelive {r X Z : Reg} (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r)
    (Ls : Finset ℕ) :
    after (tableMiddle h hn) true (Ls ∪ firstOf X) = after (tableMiddle h hn) true Ls ∧
      peak (scratchFor L.policy.negation) (tableMiddle h hn) true (Ls ∪ firstOf X) =
        peak (scratchFor L.policy.negation) (tableMiddle h hn) true Ls := by
  have hb : firstOf X = allocBits (tableWorkspace h hn).xExt 1 := rfl
  have hs : tableMiddle h hn = .zeroExtend (tableWorkspace h hn).xExt 1 ;;
      (LowGate.zeroExtend (tableWorkspace h hn).zExt 1 ;;
        (lowerGateRec (L.plan (tableAngle r t) ((tableWorkspace h hn).xExt.grow 1)
          ((tableWorkspace h hn).zExt.grow 1)) ;;
          (LowGate.zeroDealloc (tableWorkspace h hn).zExt 1 ;;
            LowGate.zeroDealloc (tableWorkspace h hn).xExt 1))) := rfl
  rw [hs, hb]
  exact extend_prelive_x _ _ _ Ls

theorem seq4_fwd (anc : LowGate → ℕ) (R M F G : LowGate) (S : Finset ℕ) :
    after (R ;; (M ;; (F ;; G))) true S = after G true (after F true (after M true (after R true S))) ∧
      peak anc (R ;; (M ;; (F ;; G))) true S =
        max (peak anc R true S) (max (peak anc M true (after R true S))
          (max (peak anc F true (after M true (after R true S)))
            (peak anc G true (after F true (after M true (after R true S)))))) := ⟨rfl, rfl⟩

/-- **The walk of `tableCT` with its first workspace qubit already live** (the table form of ForShor's
`qftPlan_walk`). With `r` live and neither pool live, started from `Ls ∪ firstOf X`: on at least two qubits it
ends at `Ls` and peaks at `|Ls| + approxQftPeak F t (regSize r)`; on fewer it leaves the set as it is. -/
theorem tableCT_prelive (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {X Z : Reg} {Ls : Finset ℕ}
    (hpool : _root_.Disjoint Ls (regQubitSet X ∪ regQubitSet Z)) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → TableWorkspaceOK L t r X Z → regQubitSet r ⊆ Ls →
      after (tableCT L t r X Z) true (Ls ∪ firstOf X) =
          (if 2 ≤ regSize r then Ls else Ls ∪ firstOf X) ∧
        peak (scratchFor L.policy.negation) (tableCT L t r X Z) true (Ls ∪ firstOf X) =
          (if 2 ≤ regSize r then Ls.card + approxQftPeak F t (regSize r) else (Ls ∪ firstOf X).card) := by
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    have hn2 : ¬ 2 ≤ regSize r := by omega
    rw [tableCT_of_zero X Z (by omega)]
    simp only [hn2, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro r hr h hL
    by_cases h0 : regSize r = 0
    · have hn2 : ¬ 2 ≤ regSize r := by omega
      rw [tableCT_of_zero X Z h0]
      simp only [hn2, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    by_cases h1 : regSize r = 1
    · have hn2 : ¬ 2 ≤ regSize r := by omega
      rw [tableCT_of_one X Z h1]
      simp only [hn2, ↓reduceIte]
      have hq : r.lowQubit (by omega) ∈ Ls ∪ firstOf X := by
        apply Finset.mem_union_left
        apply hL
        rw [QubitCount.mem_regQubitSet]
        exact List.get_mem _ _
      obtain ⟨a, p, -⟩ := WalkFact.H L.policy.negation hq true
      exact ⟨a, p.trans (Nat.add_zero _)⟩
    have h2 : 2 ≤ regSize r := by omega
    simp only [h2, ↓reduceIte]
    rw [tableCT_split h h2]
    have iR := ih (rightReg r) (by rw [regSize_rightReg]; omega) (h.right h2)
      ((regQubitSet_rightReg r).trans hL)
    have fM := policyProduct_fact hP F (tablePools h) (tableFit h h2) (tableAngle r t)
      (((regQubitSet_highReg _ t).trans (regQubitSet_leftReg r)).trans hL)
      (((regQubitSet_highReg _ t).trans (regQubitSet_rightReg r)).trans hL) hpool true
    have fM' : after (tableMiddle h h2) true Ls = Ls ∧
        peak (scratchFor L.policy.negation) (tableMiddle h h2) true Ls =
          Ls.card + (2 + F.peak.need (regSize (highReg (leftReg r) t) + 1)
            (regSize (highReg (rightReg r) t) + 1)) := ⟨fM.1, fM.2.1⟩
    have pre := tableMiddle_prelive h h2 Ls
    have hRM : after (tableMiddle h h2) true (after (tableCT L t (rightReg r) X Z) true (Ls ∪ firstOf X)) = Ls ∧
        peak (scratchFor L.policy.negation) (tableMiddle h h2) true
            (after (tableCT L t (rightReg r) X Z) true (Ls ∪ firstOf X)) =
          Ls.card + (2 + F.peak.need (regSize (highReg (leftReg r) t) + 1)
            (regSize (highReg (rightReg r) t) + 1)) := by
      rw [iR.1]
      split
      · exact fM'
      · rw [pre.1, pre.2]; exact fM'
    obtain ⟨aL, pL, -⟩ := tableCT_fact hP F hpool _ (leftReg r) le_rfl (h.left h2)
      ((regQubitSet_leftReg r).trans hL) true
    obtain ⟨aX, pX, -⟩ := WalkFact.RadixReverse L.policy.negation (regSize r / 2) hL true
    obtain ⟨e1, e2⟩ := seq4_fwd (scratchFor L.policy.negation) (tableCT L t (rightReg r) X Z) (tableMiddle h h2)
      (tableCT L t (leftReg r) X Z) (.RadixReverse r (regSize r / 2)) (Ls ∪ firstOf X)
    rw [e1, e2, hRM.1, hRM.2, aL, pL, aX, pX, iR.2]
    refine ⟨rfl, ?_⟩
    have hc : (Ls ∪ firstOf X).card ≤ Ls.card + 1 :=
      (Finset.card_union_le _ _).trans (by have := firstOf_card_le X; omega)
    rw [approxQftPeak_split F t h2]
    simp only [regSize_leftReg, regSize_rightReg, regSize_highReg'] at *
    split
    · apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
    · rename_i hR
      rw [approxQftPeak_lt_two F t (n := regSize r - regSize r / 2) (by omega)]
      apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-- On an `ExtReg` of width at least two, the table's first workspace qubit is the register's first reserve
qubit. -/
theorem tableFirst_eq (L : PhaseProductLowerer) (t : ℕ) {r : ExtReg} (h2 : 2 ≤ r.width) :
    firstOf (qftXWorkOf (tableWorkspaceNeed L t) r) = allocBits r 1 := by
  have hk : 1 ≤ (tableWorkspaceNeed L t r.width).1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h2
    rw [hm]; simp [tableWorkspaceNeed, qftWorkspaceNeedOf]
  simp only [firstOf, allocBits, ExtReg.newBits, qftXWorkOf, Reg.take, regQubitSet, List.take_take,
    Nat.min_eq_left hk]

/-- **`arithmeticCT t` as forshor_aqft lowers it, from a set holding the register's first reserve qubit**: on an
`ExtReg` of width at least two with `TableReserveOK`, its active register live and (but for that qubit) its
reserve not, it ends at `Ls` and peaks at `|Ls| + approxQftPeak F t width`. -/
theorem tableCT_reserve_prelive (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {r : ExtReg} (hfit : TableReserveOK L t r)
    (h2 : 2 ≤ r.width) {Ls : Finset ℕ} (hr : regQubitSet r.active ⊆ Ls)
    (hres : _root_.Disjoint Ls (regQubitSet r.reserve)) :
    after (tableCT L t r.active (qftXWorkOf (tableWorkspaceNeed L t) r) (qftZWorkOf (tableWorkspaceNeed L t) r))
        true (Ls ∪ allocBits r 1) = Ls ∧
      peak (scratchFor L.policy.negation)
          (tableCT L t r.active (qftXWorkOf (tableWorkspaceNeed L t) r) (qftZWorkOf (tableWorkspaceNeed L t) r))
          true (Ls ∪ allocBits r 1) =
        Ls.card + approxQftPeak F t r.width := by
  have w := tableCT_prelive hP F (Finset.disjoint_of_subset_right (tablePools_subset L t r) hres) _ _ le_rfl
    hfit.explicitWorkspace hr
  rw [tableFirst_eq L t h2] at w
  simp only [show 2 ≤ regSize r.active from h2, ↓reduceIte] at w
  exact w

end Table

/-! ## Step 4 with `arithmeticCT t` on the scratch role -/

/-- The scratch role's sites act on the scratch register. -/
theorem siteRegister_scratch (ctx : ArithmeticContext) (s : Site) (hs : siteRole s = .scratch) :
    siteRegister ctx s = ctx.scratch := by
  rw [← mulWs_zExt ctx.hstep4]; cases s <;> simp_all [siteRole, siteRegister]

/-- forshor_aqft's `ReserveFits` at a scratch site is the same condition on the scratch register. -/
theorem reserveFits_scratch_iff (P : PhaseProductLowerer) (c : FourierChoice) (ctx : ArithmeticContext)
    (s : Site) (hs : siteRole s = .scratch) :
    c.ReserveFits P (siteRegister ctx s) ↔ c.ReserveFits P ctx.scratch := by
  rw [siteRegister_scratch ctx s hs]

section ArithScratch
variable {A : ArithmeticPolicy} {F : PhaseProductLowerer.Facts A.compiler} {ctx : ArithmeticContext} {L : Finset ℕ} {t : ℕ}
  (hP : A.compiler.policy.Admissible)
  (hcs : A.choice .scratch = .arithmeticCT t) (hfs : TableReserveOK A.compiler t ctx.scratch)
  (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)

include F hcs hfs h in
/-- A scratch site under `arithmeticCT t`, from a live set holding the scratch register and none of its
reserve. -/
theorem scratch_pfact_arith (s : Site) (hs : siteRole s = .scratch) (d : Bool) :
    PFact A F ctx (.qft s) d L L (L.card + approxQftPeak F t ctx.scratch.width) := by
  have reg := siteRegister_scratch ctx s hs
  have := PFact.site' (A := A) (F := F) (ctx := ctx) (L := L) s (by rw [hs, hcs, reg]; exact hfs)
    (by rw [reg]; exact h.scratch_live) (by rw [reg]; exact h.scratch_res) d
  refine this.congr_peak ?_
  rw [hs, hcs, reg]
  rfl

include F hP hcs hfs h in
theorem scratch_site_arith (s : Site) (hs : siteRole s = .scratch) (hw) (d : Bool) :
    after ((ArithmeticPlan.qft s).lower A ctx hw) d L = L ∧
      peak (scratchFor A.compiler.policy.negation) ((ArithmeticPlan.qft s).lower A ctx hw) d L =
        L.card + approxQftPeak F t ctx.scratch.width := by
  have pf := scratch_pfact_arith (F := F) hcs hfs h s hs d
  obtain ⟨a, p⟩ := lower_walk_aqft A F ctx hP (.qft s) hw d L pf.1
  exact ⟨a.trans pf.2.1, p.trans pf.2.2⟩

include F hP hcs hfs h in
/-- **Step 4 with `arithmeticCT t` on the scratch role**, from the set Step 3 leaves (`L ∪ U`): its first
transform starts with its first workspace qubit `U` live and releases it (`tableCT_reserve_prelive`); Step 4
ends at `L`. -/
theorem step4_arith_fwd (hw : A.compiler.GateWorkspaceOK ((step4Plan ctx).erase ctx)) :
    after ((step4Plan ctx).lower A ctx hw) true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor A.compiler.policy.negation) ((step4Plan ctx).lower A ctx hw) true (L ∪ allocBits ctx.scratch 1) =
        L.card + max (approxQftPeak F t ctx.scratch.width)
          (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
            (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
            (1 + negationScratch A.compiler.policy.negation ctx.scratch.width)) := by
  have hz' : ctx.hstep4.mulWorkspace.zExt = ctx.scratch := mulWs_zExt ctx.hstep4
  have hres : _root_.Disjoint L (regQubitSet ctx.hstep4.mulWorkspace.xReserve ∪
      regQubitSet ctx.hstep4.mulWorkspace.zReserve) := by
    rw [ctx.hstep4.mul_xReserve_eq, ctx.hstep4.mul_zReserve_eq]; exact h.res_ws
  -- the four pieces of the lowered Step 4, as the plan lowers them
  set QE := (ArithmeticPlan.qft .step4ComputeEnter).lower A ctx hw.1.1
  set PPa := (ArithmeticPlan.atom (PhaseProdUsing ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ))
    ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace) rfl).lower A ctx hw.1.2.1
  set QX := (ArithmeticPlan.qft .step4ComputeExit).lower A ctx hw.1.2.2
  set RE := (step4Rest ctx).lower A ctx hw.2
  have fQ : after QE true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor A.compiler.policy.negation) QE true (L ∪ allocBits ctx.scratch 1) =
        L.card + approxQftPeak F t ctx.scratch.width := by
    have hl : QE = tableCT A.compiler t ctx.hstep4.mulWorkspace.zExt.active
        (qftXWorkOf (tableWorkspaceNeed A.compiler t) ctx.hstep4.mulWorkspace.zExt)
        (qftZWorkOf (tableWorkspaceNeed A.compiler t) ctx.hstep4.mulWorkspace.zExt) := by
      show FourierChoice.circuit A.compiler (siteRegister ctx .step4ComputeEnter) hw.1.1 (A.choice .scratch) = _
      rw [hcs]
      rfl
    rw [hl]
    have key : ∀ e : ExtReg, e = ctx.scratch →
        after (tableCT A.compiler t e.active (qftXWorkOf (tableWorkspaceNeed A.compiler t) e)
            (qftZWorkOf (tableWorkspaceNeed A.compiler t) e)) true (L ∪ allocBits ctx.scratch 1) = L ∧
          peak (scratchFor A.compiler.policy.negation) (tableCT A.compiler t e.active
              (qftXWorkOf (tableWorkspaceNeed A.compiler t) e) (qftZWorkOf (tableWorkspaceNeed A.compiler t) e))
              true (L ∪ allocBits ctx.scratch 1) =
            L.card + approxQftPeak F t ctx.scratch.width := by
      intro e he
      subst he
      exact tableCT_reserve_prelive hP F hfs (scratch_wide ctx.hstep4) h.scratch_live h.scratch_res
    exact key _ hz'
  have pp := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.hstep4.mulWorkspace
    ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) h.work_live h.scratch_live hres true
  have wPP : after PPa true L = L ∧ peak (scratchFor A.compiler.policy.negation) PPa true L =
      L.card + (2 + ppPeakL F (regSize ctx.work.active + 1) (regSize ctx.hstep4.mulWorkspace.xReserve - 1)
        (regSize ctx.scratch.active + 1) (regSize ctx.hstep4.mulWorkspace.zReserve - 1)) := by
    obtain ⟨a, p⟩ := lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP _ hw.1.2.1 true L pp.1
    exact ⟨a.trans pp.2.1, p.trans pp.2.2⟩
  have fQ' := scratch_site_arith (F := F) hP hcs hfs h .step4ComputeExit rfl hw.1.2.2 false
  -- the rest from L
  have dif := diff_factsL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) (L := L) (ctx.data.grow 1)
    ctx.hstep4.data_can_grow (regSize ctx.work.active) h.data_live h.scratch_live h.data_res
  have hsign : ∀ hlt, cmpLtNWSignQubit ctx.scratch hlt ∈ L := fun hlt => by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  have ppB := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.hstep4.mulWorkspace
    ((2 * (ctx.N : ℚ)) / (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) h.work_live h.scratch_live hres false
  have mulU := PFact.adj (d := true) (PFact.seqB (PFact.seqB
    (PFact.adj (scratch_pfact_arith (F := F) hcs hfs h .step4UncomputeEnter rfl true))
    (PFact.atom rfl ppB)) (scratch_pfact_arith (F := F) hcs hfs h .step4UncomputeExit rfl false))
  have rest := PFact.seq (PFact.atom rfl dif.1) (PFact.seq (PFact.atom rfl
    (SFactL.CNOT (hsign (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)))
      h.flag_mem true))
    (PFact.seq (PFact.adj (PFact.atom rfl dif.2)) mulU))
  obtain ⟨aR, pR⟩ := lower_walk_aqft A F ctx hP (step4Rest ctx) hw.2 true L rest.1
  replace aR := aR.trans rest.2.1
  replace pR := pR.trans rest.2.2
  -- assemble: Step 4 lowers to (QE ;; (PPa ;; QX†)) ;; RE
  have key : after ((QE ;; (PPa ;; .adj QX)) ;; RE) true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor A.compiler.policy.negation) ((QE ;; (PPa ;; .adj QX)) ;; RE) true (L ∪ allocBits ctx.scratch 1) =
        L.card + max (approxQftPeak F t ctx.scratch.width)
          (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
            (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
            (1 + negationScratch A.compiler.policy.negation ctx.scratch.width)) := by
    simp only [after, peak, Bool.not_true]
    obtain ⟨a1, p1⟩ := fQ
    obtain ⟨a3, p3⟩ := fQ'
    have a3' : after QX false L = L := a3
    have p3' : peak (scratchFor A.compiler.policy.negation) QX false L = _ := p3
    have aR' : after RE true L = L := aR
    have pR' : peak (scratchFor A.compiler.policy.negation) RE true L = _ := pR
    rw [a1, p1, wPP.1, wPP.2, a3', p3', aR', pR', ctx.hstep4.mul_xReserve_eq, ctx.hstep4.mul_zReserve_eq]
    refine ⟨rfl, ?_⟩
    simp only [show regSize ctx.work.active = ctx.work.width from rfl,
      show regSize ctx.scratch.active = ctx.scratch.width from rfl]
    have e1 : regSize ctx.work.reserve - 1 = ctx.work.capacity - 1 := rfl
    have e2 : regSize ctx.scratch.reserve - 1 = ctx.scratch.capacity - 1 := rfl
    rw [e1, e2]
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  exact key

end ArithScratch

/-! ## The reference core under every driver -/

section All
variable {A : ArithmeticPolicy} {F : PhaseProductLowerer.Facts A.compiler} {ctx : ArithmeticContext} {L : Finset ℕ}
  (hP : A.compiler.policy.Admissible)
  (hfw : (A.choice .work).ReserveFits A.compiler ctx.work)
  (hfd : (A.choice .dataCarry).ReserveFits A.compiler (ctx.data.grow 1))
  (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)

include F hP hfw hfd h in
/-- **The reference core, any work/dataCarry choice, `arithmeticCT t` on the scratch role**, returns to its
`MulSpace` start set and peaks at `|L| + aqftModMulPeakS`. -/
theorem aqftCore_factA_arith {t : ℕ} (hcs : A.choice .scratch = .arithmeticCT t)
    (hfs : TableReserveOK A.compiler t ctx.scratch) (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L = L.card + aqftModMulPeakS A F ctx := by
  have H : A.compiler.GateWorkspaceOK ((refCorePlan ctx).erase ctx) := corePlan_erase ctx ▸ hw
  have f1 := step1_pfactA (A := A) (F := F) hfw h
  have f2 := step2_pfactA (A := A) (F := F) hfd h
  have f5 := step5_pfactA (A := A) (F := F) hfw h
  obtain ⟨a1, p1⟩ := lower_walk_aqft A F ctx hP (step1Plan ctx) H.1 true L f1.1
  obtain ⟨a2, p2⟩ := lower_walk_aqft A F ctx hP (step2Plan ctx) H.2.1 true L f2.1
  obtain ⟨a5, p5⟩ := lower_walk_aqft A F ctx hP (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) H.2.2.2.2 true L f5.1
  have s3 := step3_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h
  obtain ⟨a3, p3⟩ := lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP _ H.2.2.1 true L s3.1
  obtain ⟨a4, p4⟩ := step4_arith_fwd (F := F) hP hcs hfs h H.2.2.2.1
  have key : ∀ (S1 S2 S3 S4 S5 : LowGate),
      after S1 true L = L → peak (scratchFor A.compiler.policy.negation) S1 true L = pPeak A F ctx (step1Plan ctx) true L →
      after S2 true L = L → peak (scratchFor A.compiler.policy.negation) S2 true L = pPeak A F ctx (step2Plan ctx) true L →
      after S3 true L = L ∪ allocBits ctx.scratch 1 →
      peak (scratchFor A.compiler.policy.negation) S3 true L = L.card + step3Peak A.compiler.policy.negation ctx.scratch.width →
      after S4 true (L ∪ allocBits ctx.scratch 1) = L →
      peak (scratchFor A.compiler.policy.negation) S4 true (L ∪ allocBits ctx.scratch 1) =
        L.card + max (approxQftPeak F t ctx.scratch.width)
          (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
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
    have ht : roleTerm F ctx.scratch.width (A.choice .scratch) =
        approxQftPeak F t ctx.scratch.width := by
      rw [hcs]; rfl
    simp only [aqftModMulPeakS, aqftModMulPhasePeaks, List.set, List.foldr, step3Peak, ht] at *
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  change after ((refCorePlan ctx).lower A ctx H) true L = L ∧
    peak (scratchFor A.compiler.policy.negation) ((refCorePlan ctx).lower A ctx H) true L = L.card + aqftModMulPeakS A F ctx
  exact key ((step1Plan ctx).lower A ctx H.1) ((step2Plan ctx).lower A ctx H.2.1) ((step3Plan ctx).lower A ctx H.2.2.1)
    ((step4Plan ctx).lower A ctx H.2.2.2.1) ((step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)).lower A ctx H.2.2.2.2)
    (a1.trans f1.2.1) p1 (a2.trans f2.2.1) p2 (a3.trans s3.2.1) (p3.trans s3.2.2) a4 p4 (a5.trans f5.2.1) p5

include F hP hfw hfd h in
/-- **The reference core under every driver**: any `work`, `dataCarry` and `scratch` choice, given
forshor_aqft's `ReserveFits` on the three role registers (`True` but for `arithmeticCT`), returns to its
`MulSpace` start set and peaks at `|L| + aqftModMulPeakS`. -/
theorem aqftCore_factAll (hfs : (A.choice .scratch).ReserveFits A.compiler ctx.scratch)
    (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L = L.card + aqftModMulPeakS A F ctx := by
  by_cases hc : ∃ t, A.choice .scratch = .arithmeticCT t
  · obtain ⟨t, ht⟩ := hc
    rw [ht] at hfs
    exact aqftCore_factA_arith (F := F) hP hfw hfd h ht hfs hw
  · exact aqftCore_factA (F := F) hP hfw hfd (fun t e => hc ⟨t, e⟩) h hw

end All

/-! ## Seams (S1) -/

/-- **The reference's measured run with the driver, every role choice** (peak). -/
theorem aqftMeasured_factAll (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible) (ctxOf : ℕ → ArithmeticContext)
    (hfw : ∀ j, (A.choice .work).ReserveFits A.compiler (ctxOf j).work)
    (hfd : ∀ j, (A.choice .dataCarry).ReserveFits A.compiler ((ctxOf j).data.grow 1))
    (hfs : ∀ j, (A.choice .scratch).ReserveFits A.compiler (ctxOf j).scratch)
    (hw : ∀ j, A.compiler.GateWorkspaceOK (ctxOf j).coreGate) {c : ℕ} {L : Finset ℕ}
    (hc : c ∈ L) (m : ℕ)
    (hL : ∀ j < m, MulSpace (ctxOf j).data (ctxOf j).work (ctxOf j).scratch (ctxOf j).flag (ctxOf j).ctrl L) :
    Shor.Readout.MFact A.compiler.policy (Hybrid.lowRounds (fun j => buildCore A (ctxOf j) (hw j)) c m) L L
      (L.card + (Finset.range m).sup fun j => aqftModMulPeakS A F (ctxOf j)) :=
  Hybrid.lowRounds_fact (P := A.compiler.policy) _ _ hc m fun j hj =>
    aqftCore_factAll (F := F) hP (hfw j) (hfd j) (hL j hj) (hfs j) (hw j)

/-- **The reference's coherent chain with the driver, every role choice** (forward walk). -/
theorem aqftCoherent_factAll (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible) (ctxOf : ℕ → ℕ → ArithmeticContext)
    (hfw : ∀ e c, (A.choice .work).ReserveFits A.compiler (ctxOf e c).work)
    (hfd : ∀ e c, (A.choice .dataCarry).ReserveFits A.compiler ((ctxOf e c).data.grow 1))
    (hfs : ∀ e c, (A.choice .scratch).ReserveFits A.compiler (ctxOf e c).scratch)
    (hw : ∀ e c, A.compiler.GateWorkspaceOK (ctxOf e c).coreGate) {L : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (hL : ∀ i : Fin ctrls.length, MulSpace (ctxOf (e + i.1) (ctrls.get i)).data (ctxOf (e + i.1) (ctrls.get i)).work
      (ctxOf (e + i.1) (ctrls.get i)).scratch (ctxOf (e + i.1) (ctrls.get i)).flag (ctxOf (e + i.1) (ctrls.get i)).ctrl L) :
    after (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L =
        L.card + (Finset.range ctrls.length).sup fun i => aqftModMulPeakS A F (ctxOf (e + i) (ctrls.getD i 0)) := by
  have h := Hybrid.lowSteps_forward (scratchFor A.compiler.policy.negation) (fun e c => buildCore A (ctxOf e c) (hw e c))
    (fun k => aqftModMulPeakS A F (ctxOf k (ctrls.getD (k - e) 0))) ctrls e fun i => by
      have := aqftCore_factAll (F := F) hP (hfw _ _) (hfd _ _) (hL i) (hfs _ _) (hw _ _)
      simpa [List.getD_eq_getElem _ _ i.2] using this
  simpa using h

#print axioms extend_prelive_x
#print axioms tableMiddle_prelive
#print axioms tableCT_prelive
#print axioms tableFirst_eq
#print axioms tableCT_reserve_prelive
#print axioms siteRegister_scratch
#print axioms reserveFits_scratch_iff
#print axioms scratch_pfact_arith
#print axioms scratch_site_arith
#print axioms step4_arith_fwd
#print axioms aqftCore_factA_arith
#print axioms aqftCore_factAll
#print axioms aqftMeasured_factAll
#print axioms aqftCoherent_factAll

end Hybrid.AqftPeak
