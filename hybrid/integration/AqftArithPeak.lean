import AqftScratchPeak

/-!
# `arithmeticCT t` on the reference core (`R:aqft-reference-arith`)

forshor_aqft's `arithmeticCT t` lowers a role's transform to `tableCT` on the register's own reserve pools
(`FourierChoice.circuit`). Its walk is `tableCT_reserve_fact` (`AqftTableWalk.lean`: the table middle is the
hybrid's `policyProduct` on those pools, by `rfl`), so a tagged site under `arithmeticCT t` returns to its start
set and peaks `approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t width` above it (`PFact.site'`, given forshor_aqft's `ReserveFits`).

* `step1_pfactA`, `step2_pfactA`, `step5_pfactA`: Steps 1, 2 and 5 under ANY `work` / `dataCarry` choice.
* `aqftCore_factA`: the core with any `work` / `dataCarry` choice and any `scratch` choice but `arithmeticCT`, one
  formula `aqftModMulPeakS` (its role terms `roleTerm`: `approxQftPeak (PhaseProductLowerer.ofPolicyFacts P) t` for `arithmeticCT t`).
* Seams (S1): `aqftMeasured_factA`, `aqftCoherent_factA`.

Not covered: `arithmeticCT` on the scratch role. Step 3 leaves the scratch register's first reserve qubit live, and
the table's x-side pool starts with that qubit, so Step 4's first transform starts on a live pool qubit (ForShor's
`qftPlan_walk` handles exactly that case for its own QFT; the table form of that lemma is not proved here).
-/

namespace Hybrid.AqftPeak

open Shor Shor.QubitCount ArithmeticAQFT Gate

section Arith
variable {A : ArithmeticPolicy} {F : PhaseProductLowerer.Facts A.compiler} {ctx : ArithmeticContext} {L : Finset ℕ}
  (hP : A.compiler.policy.Admissible)
  (hfw : (A.choice .work).ReserveFits A.compiler ctx.work)
  (hfd : (A.choice .dataCarry).ReserveFits A.compiler (ctx.data.grow 1))
  (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t) (hcs0 : A.choice .scratch ≠ .exact)
  (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)
include F hfw hfd hcs h

omit hfd hcs in
theorem step1_pfactA : PFact A F ctx (step1Plan ctx) true L L
    (L.card + max (2 + ppPeakL F (ctx.data.width + 1) (ctx.data.capacity - 2)
      (ctx.work.width + 1) (ctx.work.capacity - 1))
      (roleTerm F ctx.work.width (A.choice .work))) := by
  have hmod := ctx.hworkspace
  have f1 := SFactL.H_reg (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) h.work_live true
  have f2 := SFactL.cppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step1Workspace ctx.ctrl
    ((2 * (((ctx.c + ctx.N - 1) % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)) h.ctrl_mem h.data_active_live
    h.work_live h.res_dw true
  rw [step1_xcap ctx.hworkspace, step1_zcap ctx.hworkspace] at f2
  have f3 : PFact A F ctx (.adj (.qft .step1)) true L L
      (L.card + roleTerm F ctx.work.width (A.choice .work)) :=
    PFact.adj (PFact.site' (A := A) (F := F) (ctx := ctx) .step1 hfw h.work_live h.work_res false)
  exact (PFact.seq (PFact.atom (qftTrace_H_reg' _) f1) (PFact.seq (PFact.atom rfl f2) f3)).congr_peak
    (by simp)

omit hfw hcs in
theorem step2_pfactA : PFact A F ctx (step2Plan ctx) true L L
    (L.card + max (roleTerm F (ctx.data.width + 1) (A.choice .dataCarry))
      (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1) (ctx.data.width + 2)
        (ctx.data.capacity - 2))) := by
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : (ctx.data.grow 1).width = ctx.data.width + 1 := ExtReg.width_grow ctx.data 1 hcap1
  have f1 : PFact A F ctx (.qft .step2Enter) true L L
      (L.card + roleTerm F (ctx.data.width + 1) (A.choice .dataCarry)) := by
    have := PFact.site' (A := A) (F := F) (ctx := ctx) .step2Enter hfd h.data_live h.data_res true
    rw [show (siteRegister ctx .step2Enter).width = ctx.data.width + 1 from hw1] at this
    exact this
  have f2 := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step2Workspace
    ((2 * (ctx.N : ℚ)) / (2 : ℚ) ^ (regSize ctx.work.active + regSize (ctx.data.grow 1).active))
    h.work_live h.data_live h.res_wd true
  rw [step2_xcap ctx.hworkspace, step2_zcap ctx.hworkspace] at f2
  have f3 : PFact A F ctx (.adj (.qft .step2Exit)) true L L
      (L.card + roleTerm F (ctx.data.width + 1) (A.choice .dataCarry)) := by
    have := PFact.site' (A := A) (F := F) (ctx := ctx) .step2Exit hfd h.data_live h.data_res false
    rw [show (siteRegister ctx .step2Exit).width = ctx.data.width + 1 from hw1] at this
    exact PFact.adj this
  have := PFact.seq f1 (PFact.seq (PFact.atom rfl f2) f3)
  refine this.congr_peak ?_
  have hr : regSize (ctx.data.grow 1).active + 1 = ctx.data.width + 2 := by
    rw [show regSize (ctx.data.grow 1).active = (ctx.data.grow 1).width from rfl, hw1]
  rw [hr, show regSize ctx.work.active = ctx.work.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

omit hfd hcs in
theorem step5_pfactA : PFact A F ctx (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) true L L
    (L.card + max (2 + ppPeakL F (ctx.data.width + 2) (ctx.data.capacity - 2)
      (ctx.work.width + 1) (ctx.work.capacity - 1))
      (roleTerm F ctx.work.width (A.choice .work))) := by
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : regSize (ctx.data.grow 1).active + 1 = ctx.data.width + 2 := by
    rw [show regSize (ctx.data.grow 1).active = (ctx.data.grow 1).width from rfl,
      ExtReg.width_grow ctx.data 1 hcap1]
  have fH := SFactL.H_reg (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) h.work_live false
  have fC := SFactL.cppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step5Workspace ctx.ctrl
    ((2 * ((step5Constant ctx.c ctx.N % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)) h.ctrl_mem h.data_live
    h.work_live h.res_dw false
  rw [step5_xcap ctx.hworkspace, step5_zcap ctx.hworkspace] at fC
  have fQ : PFact A F ctx (.adj (.qft .step5)) false L L
      (L.card + roleTerm F ctx.work.width (A.choice .work)) :=
    PFact.adj (PFact.site' (A := A) (F := F) (ctx := ctx) .step5 hfw h.work_live h.work_res true)
  have := PFact.adj (d := true) (PFact.seqB (PFact.seqB fQ (PFact.atom rfl fC)) (PFact.atom (qftTrace_H_reg' _) fH))
  refine this.congr_peak ?_
  rw [hw1, show regSize ctx.work.active = ctx.work.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

omit hcs in
include F hP hfw hfd h in
/-- **The reference core, any work/dataCarry choice, an exact scratch role**, from every `MulSpace` live set. -/
theorem aqftCore_factA_exact (hcsE : A.choice .scratch = .exact) (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L =
        L.card + aqftModMulPeak A F ctx := by
  have f1 := step1_pfactA (F := F) hfw h
  have f2 := step2_pfactA (F := F) hfd h
  have f3 : PFact A F ctx (step3Plan ctx) true L (L ∪ allocBits ctx.scratch 1)
      (L.card + step3Peak A.compiler.policy.negation ctx.scratch.width) :=
    PFact.atom rfl (step3_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h)
  have f4 : PFact A F ctx (step4Plan ctx) true (L ∪ allocBits ctx.scratch 1) L
      (L.card + max (qftPeakL F ctx.scratch.width)
        (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
          (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
          (1 + negationScratch A.compiler.policy.negation ctx.scratch.width))) :=
    PFact.ofExact (step4_allExact hcsE)
      (step4_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h)
  have f5 := step5_pfactA (F := F) hfw h
  have hall := PFact.seq f1 (PFact.seq f2 (PFact.seq f3 (PFact.seq f4 f5)))
  replace hall : PFact A F ctx (corePlan ctx) true L L _ := hall
  obtain ⟨g, a, p⟩ := hall
  obtain ⟨a', p'⟩ := lower_walk_aqft A F ctx hP (corePlan ctx) (corePlan_erase ctx ▸ hw) true L g
  refine ⟨a'.trans a, p'.trans (p.trans ?_)⟩
  congr 1
  have := one_le_negationScratch A.compiler.policy.negation ctx.scratch.width
  simp only [aqftModMulPeak, aqftModMulPhasePeaks, List.foldr, step3Peak] at *
  apply le_antisymm
  · repeat' apply max_le
    all_goals omega
  · repeat' apply max_le
    all_goals omega

include F hP hfw hfd hcs hcs0 h in
/-- **The reference core, any work/dataCarry choice, a direct-phase scratch role** returns to its `MulSpace` start set and peaks at
`|L| + aqftModMulPeakS`. -/
theorem aqftCore_factA_scratch (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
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

include F hP hfw hfd hcs h in
/-- **Any work / dataCarry choice, any scratch choice but `arithmeticCT`**: one formula. -/
theorem aqftCore_factA (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L = L.card + aqftModMulPeakS A F ctx := by
  by_cases h0 : A.choice .scratch = .exact
  · rw [aqftModMulPeakS_exact h0]; exact aqftCore_factA_exact (F := F) hP hfw hfd h h0 hw
  · exact aqftCore_factA_scratch (F := F) hP hfw hfd hcs h0 h hw

end Arith

/-! ## Seams (S1) -/

/-- **The reference's measured run with the driver, `arithmeticCT` on work / dataCarry included** (peak). -/
theorem aqftMeasured_factA (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible) (ctxOf : ℕ → ArithmeticContext)
    (hfw : ∀ j, (A.choice .work).ReserveFits A.compiler (ctxOf j).work)
    (hfd : ∀ j, (A.choice .dataCarry).ReserveFits A.compiler ((ctxOf j).data.grow 1))
    (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t)
    (hw : ∀ j, A.compiler.GateWorkspaceOK (ctxOf j).coreGate) {c : ℕ} {L : Finset ℕ}
    (hc : c ∈ L) (m : ℕ)
    (hL : ∀ j < m, MulSpace (ctxOf j).data (ctxOf j).work (ctxOf j).scratch (ctxOf j).flag (ctxOf j).ctrl L) :
    Shor.Readout.MFact A.compiler.policy (Hybrid.lowRounds (fun j => buildCore A (ctxOf j) (hw j)) c m) L L
      (L.card + (Finset.range m).sup fun j => aqftModMulPeakS A F (ctxOf j)) :=
  Hybrid.lowRounds_fact (P := A.compiler.policy) _ _ hc m fun j hj =>
    aqftCore_factA (F := F) hP (hfw j) (hfd j) hcs (hL j hj) (hw j)

/-- **The reference's coherent chain with the driver, `arithmeticCT` on work / dataCarry included** (forward walk). -/
theorem aqftCoherent_factA (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible) (ctxOf : ℕ → ℕ → ArithmeticContext)
    (hfw : ∀ e c, (A.choice .work).ReserveFits A.compiler (ctxOf e c).work)
    (hfd : ∀ e c, (A.choice .dataCarry).ReserveFits A.compiler ((ctxOf e c).data.grow 1))
    (hcs : ∀ t, A.choice .scratch ≠ .arithmeticCT t)
    (hw : ∀ e c, A.compiler.GateWorkspaceOK (ctxOf e c).coreGate) {L : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (hL : ∀ i : Fin ctrls.length, MulSpace (ctxOf (e + i.1) (ctrls.get i)).data (ctxOf (e + i.1) (ctrls.get i)).work
      (ctxOf (e + i.1) (ctrls.get i)).scratch (ctxOf (e + i.1) (ctrls.get i)).flag (ctxOf (e + i.1) (ctrls.get i)).ctrl L) :
    after (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (Hybrid.lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L =
        L.card + (Finset.range ctrls.length).sup fun i => aqftModMulPeakS A F (ctxOf (e + i) (ctrls.getD i 0)) := by
  have h := Hybrid.lowSteps_forward (scratchFor A.compiler.policy.negation) (fun e c => buildCore A (ctxOf e c) (hw e c))
    (fun k => aqftModMulPeakS A F (ctxOf k (ctrls.getD (k - e) 0))) ctrls e fun i => by
      have := aqftCore_factA (F := F) hP (hfw _ _) (hfd _ _) hcs (hL i) (hw _ _)
      simpa [List.getD_eq_getElem _ _ i.2] using this
  simpa using h

#print axioms step1_pfactA
#print axioms step2_pfactA
#print axioms step5_pfactA
#print axioms aqftCore_factA_exact
#print axioms aqftCore_factA_scratch
#print axioms aqftCore_factA
#print axioms aqftMeasured_factA
#print axioms aqftCoherent_factA

end Hybrid.AqftPeak
