import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft

/-!
# P-AF21p: the peak of the repaired J5 driver core (promoted; sf_runs/P-AF21p/run1, 2/2), and `thm:peakA` by hand

Run declarations kept (`Hybrid.J5Aqft.sf_r_*`, P-AF21p run 1 `lean/Final.lean`, kernel-checked on `wb-frozen-DL14`,
axioms `[propext, Classical.choice, Quot.sound]`, judged faithful by sf-judge and both refjudges; text-only lint: two
unused `simp` arguments dropped). Reference names (`_judge/Reference.lean`): `j5AqftR_peak : J5AqftPeakRStmt P` (every
scratch choice but `arithmeticCT`: the repaired core returns to `L` and peaks no higher than J5) and
`j5AqftR_nonvacuous`.
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount

/-- N1 (`lem:nv`): the nonvacuity lemma (already proved in the workbench). -/
theorem sf_r_nv :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      (∀ (L : PhaseProductLowerer) (r : ExtReg),
        (FourierChoice.directCT 1).Fits L r ∧ (FourierChoice.classic 1).Fits L r) :=
  j5Aqft_nonvacuous

theorem sf_siteRegister_scratch (ctx : ArithmeticContext) (s : Site) (hs : siteRole s = .scratch) :
    siteRegister ctx s = ctx.scratch := by
  rw [← mulWs_zExt ctx.hstep4]; cases s <;> simp_all [siteRole, siteRegister]

/-- N3: Step 4 (J5 plan) walked from `L` to `L`, scratch role not exact and not arithmeticCT. -/
theorem sf_r_step4 (P : ShorLoweringPolicy) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (L : Finset ℕ)
    (hex : ch .scratch ≠ .exact) (hne : ∀ t, ch .scratch ≠ .arithmeticCT t)
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    ∃ q : ℕ, q ≤ Rec.qftPeakOf AF.zeroWalk ctx.scratch.width ∧
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) true L L
        (L.card + max q (max 0 (1 + negationScratch P.negation ctx.scratch.width))) := by
  
  refine ⟨0, Nat.zero_le _, ?_⟩
  have sf := AF.siteFacts_strip (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk 1
  have hz := mulWs_zExt ctx.hstep4
  have hne' : ∀ t, (sf_pk_A P ch).choice (siteRole .step4ComputeEnter) ≠ .arithmeticCT t := hne
  have rt : ∀ n, AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) n (ch .scratch) = 0 := by
    intro n
    cases hc : ch .scratch with
    | exact => exact absurd hc hex
    | classic m => rfl
    | directCT t => rfl
    | arithmeticCT t => exact absurd hc (hne t)
  have site : ∀ s, siteRole s = .scratch → ∀ d, AqftPeak.PFact (sf_pk_A P ch)
      (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.qft s) d L L (L.card + 0) := by
    intro s hs d
    have reg := sf_siteRegister_scratch ctx s hs
    have := AqftPeak.PFact.site (A := sf_pk_A P ch) (F := PhaseProductLowerer.ofPolicyShavedFacts P)
      (ctx := ctx) (L := L) s (by rw [hs]; exact hne)
      (by rw [reg]; exact h.scratch_live) (by rw [reg]; exact h.scratch_res) d
    refine this.congr_peak ?_
    show L.card + _ = _
    have := rt (siteRegister ctx s).width
    simp only [sf_pk_A, hs] at this ⊢
    rw [this]
  have pp : ∀ (phi : Angle) d, SFactL (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
      (fun _ _ _ _ => 0) (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace)) d L L (L.card + 0) := by
    intro phi d
    rw [show AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace) = _ from AF7bP.unextendBy_macro _ _ _ _ _ _]
    exact sf.1 phi ctx.work.active ctx.scratch.active d L h.work_live h.scratch_live
  obtain ⟨dF, dB⟩ := diff_factsL (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) (L := L) (ctx.data.grow 1) ctx.hstep4.data_can_grow
    (regSize ctx.work.active) h.data_live h.scratch_live h.data_res
  have hsign : cmpLtNWSignQubit ctx.scratch
      (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)) ∈ L := by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  have cn := SFactL.CNOT (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) hsign h.flag_mem true
  have ppA : ∀ d, AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
      (.atom (AF.fullBoardAF 1 (Gate.PhaseProdUsing ((2 * (ctx.N : ℚ)) /
        (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace)) (sf_pk_qftTrace_fba rfl)) d L L (L.card + 0) :=
    fun d => AqftPeak.PFact.atom (A := sf_pk_A P ch) (F := PhaseProductLowerer.ofPolicyShavedFacts P)
      _ (pp _ d)
  have dFp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := cmpLtNWDifference (ctx.data.grow 1) ctx.work
    ctx.scratch ctx.hstep4.data_can_grow) (by unfold cmpLtNWDifference; rfl)
    (g' := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)
    (AF7bP.diff_fix _ _ _ _ _ _) (d := true) (by unfold cmpLtNWDifference; exact dF)
  have dBp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := cmpLtNWDifference (ctx.data.grow 1) ctx.work
    ctx.scratch ctx.hstep4.data_can_grow) (by unfold cmpLtNWDifference; rfl)
    (g' := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)
    (AF7bP.diff_fix _ _ _ _ _ _) (d := false) (by unfold cmpLtNWDifference; exact dB)
  have cnp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := Gate.CNOT (cmpLtNWSignQubit ctx.scratch
      (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) ctx.flag) rfl rfl
    (d := true) cn
  have mulF : ∀ e x, siteRole e = .scratch → siteRole x = .scratch →
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.comparatorMulPlan ctx e x)) true L L (L.card + max 0 (max 0 0)) :=
    fun e x he hx => AqftPeak.PFact.seq (site e he true)
      (AqftPeak.PFact.seq (ppA true) (AqftPeak.PFact.adj (site x hx false)))
  have mulB : ∀ e x, siteRole e = .scratch → siteRole x = .scratch →
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.comparatorMulPlan ctx e x)) false L L (L.card + max (max 0 0) 0) :=
    fun e x he hx => AqftPeak.PFact.seqB
      (AqftPeak.PFact.seqB (AqftPeak.PFact.adj (site x hx true)) (ppA false)) (site e he false)
  have full := AqftPeak.PFact.seq (mulF .step4ComputeEnter .step4ComputeExit rfl rfl)
    (AqftPeak.PFact.seq dFp (AqftPeak.PFact.seq cnp (AqftPeak.PFact.seq (AqftPeak.PFact.adj dBp)
      (AqftPeak.PFact.adj (mulB .step4UncomputeExit .step4UncomputeEnter rfl rfl)))))
  refine (full : AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
    (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) true L L _).congr_peak ?_
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff, PhaseProductLowerer.ofPolicyShaved_policy] <;> omega


/-- N2: the release of the Step-3 scratch unit walks `L ∪ U` to `L`, peaking at `|L| + 1`. -/
theorem sf_r_release (P : ShorLoweringPolicy) (ctx : ArithmeticContext) (L : Finset ℕ)
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    after (LowGate.zeroDealloc ctx.scratch 1) true (L ∪ allocBits ctx.scratch 1) = L ∧
      peak (scratchFor P.negation) (LowGate.zeroDealloc ctx.scratch 1) true
        (L ∪ allocBits ctx.scratch 1) = L.card + 1 := by
  have hU : _root_.Disjoint (allocBits ctx.scratch 1) L :=
    Finset.disjoint_of_subset_left (allocBits_subset_reserve _ 1) h.scratch_res.symm
  have hA : (L ∪ allocBits ctx.scratch 1) \ allocBits ctx.scratch 1 = L := by
    rw [Finset.union_sdiff_right]; exact hU.symm.sdiff_eq_left
  have hcardU : (L ∪ allocBits ctx.scratch 1).card = L.card + 1 := by
    rw [Finset.card_union_of_disjoint hU.symm, card_allocBits _ (scratch_canGrow ctx.hstep4)]
  have hm : move (!true) (allocBits ctx.scratch 1) (L ∪ allocBits ctx.scratch 1) = L := by
    simp [move, hA]
  constructor
  · simp only [after]; exact hm
  · simp only [peak]; rw [hm, hcardU]; omega




theorem sf_assoc4 (anc : LowGate → ℕ) (Z C M R : LowGate) :
    (∀ L, after (LowGate.seq (LowGate.seq (LowGate.seq Z C) M) R) true L =
        after (LowGate.seq Z (LowGate.seq (LowGate.seq C M) R)) true L) ∧
      ∀ L, peak anc (LowGate.seq (LowGate.seq (LowGate.seq Z C) M) R) true L =
        peak anc (LowGate.seq Z (LowGate.seq (LowGate.seq C M) R)) true L := by
  have ha : ∀ U V L, after (LowGate.seq U V) true L = after V true (after U true L) :=
    fun U V L => (AqftPeak.seq_fwd anc U V L).1
  have hp : ∀ U V L, peak anc (LowGate.seq U V) true L =
      max (peak anc U true L) (peak anc V true (after U true L)) :=
    fun U V L => (AqftPeak.seq_fwd anc U V L).2
  refine ⟨fun L => ?_, fun L => ?_⟩
  · simp only [ha]
  · simp only [ha, hp, max_assoc]

theorem sf_chain (anc : LowGate → ℕ) (G G' : LowGate)
    (h1 : ∀ S, after G true S = after G' true S) (h2 : ∀ S, peak anc G true S = peak anc G' true S)
    (a b c e : LowGate) (L : Finset ℕ) :
    after (LowGate.seq a (LowGate.seq b (LowGate.seq c (LowGate.seq G e)))) true L =
        after (LowGate.seq a (LowGate.seq b (LowGate.seq c (LowGate.seq G' e)))) true L ∧
      peak anc (LowGate.seq a (LowGate.seq b (LowGate.seq c (LowGate.seq G e)))) true L =
        peak anc (LowGate.seq a (LowGate.seq b (LowGate.seq c (LowGate.seq G' e)))) true L := by
  have ha : ∀ U V L, after (LowGate.seq U V) true L = after V true (after U true L) :=
    fun U V L => (AqftPeak.seq_fwd anc U V L).1
  have hp : ∀ U V L, peak anc (LowGate.seq U V) true L =
      max (peak anc U true L) (peak anc V true (after U true L)) :=
    fun U V L => (AqftPeak.seq_fwd anc U V L).2
  simp only [ha, hp, h1, h2]
  exact ⟨trivial, trivial⟩

theorem sf_step4_split (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hcs : A.choice .scratch ≠ .exact)
    (h : A.compiler.GateWorkspaceOK (j5Erase ctx (AqftPeak.step4Plan ctx)))
    (h' : A.compiler.GateWorkspaceOK ((sf_pk_j5Plan (AqftPeak.step4Plan ctx)).erase ctx)) :
    ∃ C M R : LowGate,
      j5LowerR A ctx (AqftPeak.step4Plan ctx) h = LowGate.seq (LowGate.seq (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1) C) M) R ∧
      (sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower A ctx h' = LowGate.seq (LowGate.seq C M) R := by
  obtain ⟨C, M, R, e1, e2⟩ : ∃ C M R : LowGate,
      j5LowerR A ctx (AqftPeak.step4Plan ctx) h =
        LowGate.seq (LowGate.seq (scratchRelease ctx (A.choice .scratch) .step4ComputeEnter C) M) R ∧
      (sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower A ctx h' = LowGate.seq (LowGate.seq C M) R :=
    ⟨_, _, _, rfl, rfl⟩
  refine ⟨C, M, R, ?_, e2⟩
  rw [e1]
  generalize A.choice .scratch = c at hcs ⊢
  cases c <;> first | exact absurd rfl hcs | rfl

/-- N4: for a non-exact scratch role, `j5AqftCoreR` walks like the reassociated
`R1 ;; R2 ;; R3 ;; ((zeroDealloc ;; R4) ;; R5)`, `Ri` the lowering of `sf_pk_j5Plan (stepi)`. -/
theorem sf_r_walk_eq (P : ShorLoweringPolicy) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
    (hcs : ch .scratch ≠ .exact)
    (hw' : (sf_pk_A P ch).compiler.GateWorkspaceOK ((sf_pk_j5Plan (corePlan ctx)).erase ctx))
    (L : Finset ℕ) :
    after (j5AqftCoreR P ch ctx hw) true L =
        after (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step1Plan ctx)).lower (sf_pk_A P ch) ctx hw'.1)
          (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step2Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.1)
            (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step3Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.1)
              (LowGate.seq (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1)
                  ((sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1))
                ((sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))).lower
                  (sf_pk_A P ch) ctx hw'.2.2.2.2))))) true L ∧
      peak (scratchFor P.negation) (j5AqftCoreR P ch ctx hw) true L =
        peak (scratchFor P.negation)
          (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step1Plan ctx)).lower (sf_pk_A P ch) ctx hw'.1)
          (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step2Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.1)
            (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step3Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.1)
              (LowGate.seq (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1)
                  ((sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1))
                ((sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))).lower
                  (sf_pk_A P ch) ctx hw'.2.2.2.2))))) true L := by
  obtain ⟨C, M, R, e1, e2⟩ := sf_step4_split (⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ : ArithmeticPolicy) ctx hcs
    (by
      rw [← sf_pk_j5Plan_erase]; exact hw'.2.2.2.1) hw'.2.2.2.1
  have hcore : j5AqftCoreR P ch ctx hw =
      LowGate.seq ((sf_pk_j5Plan (AqftPeak.step1Plan ctx)).lower (sf_pk_A P ch) ctx hw'.1)
          (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step2Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.1)
            (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step3Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.1)
              (LowGate.seq (LowGate.seq (LowGate.seq (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1) C) M) R)
                ((sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))).lower
                  (sf_pk_A P ch) ctx hw'.2.2.2.2)))) := by
    have e0 : j5AqftCoreR P ch ctx hw =
      LowGate.seq ((sf_pk_j5Plan (AqftPeak.step1Plan ctx)).lower (sf_pk_A P ch) ctx hw'.1)
          (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step2Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.1)
            (LowGate.seq ((sf_pk_j5Plan (AqftPeak.step3Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.1)
              (LowGate.seq (j5LowerR (⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ : ArithmeticPolicy) ctx
                  (AqftPeak.step4Plan ctx) (by rw [← sf_pk_j5Plan_erase]; exact hw'.2.2.2.1))
                ((sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))).lower
                  (sf_pk_A P ch) ctx hw'.2.2.2.2)))) := rfl
    rw [e0, e1]
  rw [hcore, e2]
  have hs := sf_assoc4 (scratchFor P.negation) (LowGate.zeroDealloc ctx.scratch 1) C M R
  exact ⟨(sf_chain _ _ _ hs.1 hs.2 _ _ _ _ L).1, (sf_chain _ _ _ hs.1 hs.2 _ _ _ _ L).2⟩

/-- `thm:peak`: the peak of the repaired core. -/
theorem sf_r_peak (P : ShorLoweringPolicy) : J5AqftPeakRStmt P := by
  intro hP ch hne ctx hw L h fits
  by_cases hex : ch .scratch = .exact
  · exact j5AqftR_peak_scratchExact P hP ch hne hex ctx hw L h fits
  have hw' : (sf_pk_A P ch).compiler.GateWorkspaceOK ((sf_pk_j5Plan (corePlan ctx)).erase ctx) := by
    rw [sf_pk_j5Plan_erase]; exact j5Erase_wsOK _ rfl ctx (corePlan ctx) hw
  obtain ⟨e1, e2⟩ := sf_r_walk_eq P ch ctx hw hex hw' L
  have f1 := sf_pk_step1 (P := P) (ch := ch) (fits .step1).2 h
  have f2 := sf_pk_step2 (P := P) (ch := ch) (fits .step2Enter).2 h
  have f3 := sf_pk_step3 (P := P) (ch := ch) h
  have f5 := sf_pk_step5 (P := P) (ch := ch) (fits .step1).2 h
  obtain ⟨q, hq, f4⟩ := sf_r_step4 P ch ctx L hex hne h
  obtain ⟨r1, r2⟩ := sf_r_release P ctx L h
  obtain ⟨g1, a1, p1⟩ := f1
  obtain ⟨g2, a2, p2⟩ := f2
  obtain ⟨g3, a3, p3⟩ := f3
  obtain ⟨g4, a4, p4⟩ := f4
  obtain ⟨g5, a5, p5⟩ := f5
  obtain ⟨b1, c1⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step1Plan ctx)) hw'.1 true L g1
  obtain ⟨b2, c2⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step2Plan ctx)) hw'.2.1 true L g2
  obtain ⟨b3, c3⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step3Plan ctx)) hw'.2.2.1 true L g3
  obtain ⟨b4, c4⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) hw'.2.2.2.1 true L g4
  obtain ⟨b5, c5⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))) hw'.2.2.2.2 true L g5
  rw [e1, e2]
  obtain ⟨-, pc⟩ := sf_pk_j5Core P hP ctx hw L h
  rw [pc]
  change peak (scratchFor P.negation) _ true L = _ at c1
  change peak (scratchFor P.negation) _ true L = _ at c2
  change peak (scratchFor P.negation) _ true L = _ at c3
  change peak (scratchFor P.negation) _ true L = _ at c4
  change peak (scratchFor P.negation) _ true L = _ at c5
  have aS : after (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1) ((sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1)) true (L ∪ allocBits ctx.scratch 1) = L := by
    show after _ true (after (LowGate.zeroDealloc ctx.scratch 1) true (L ∪ allocBits ctx.scratch 1)) = L
    rw [r1, b4, a4]
  have aZ : after (LowGate.zeroDealloc ctx.scratch 1 ;; (sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1) true (L ∪ allocBits ctx.scratch 1) = L := aS
  simp only [peak_seq, after_seq, b1, c1, p1, a1, b2, c2, p2, a2, b3, c3, p3, a3, b5, c5, p5, a5, aZ, r1, r2, c4, p4]
  refine ⟨trivial, ?_⟩
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : (siteRegister ctx .step2Enter).width = ctx.data.width + 1 := ExtReg.width_grow ctx.data 1 hcap1
  have hw0 : (siteRegister ctx .step1).width = ctx.work.width := rfl
  have bW := sf_pk_roleTerm_le P (siteRegister ctx .step1).width (ch .work)
  have bD := sf_pk_roleTerm_le P (siteRegister ctx .step2Enter).width (ch .dataCarry)
  rw [hw0] at bW ⊢
  rw [hw1] at bD ⊢
  have hn := one_le_negationScratch P.negation ctx.scratch.width
  simp only [Rec.modMulPeakWithLAF, Rec.modMulPhasePeaksWithLAF, List.foldr, step3Peak,
    PhaseProductLowerer.ofPolicyShaved_policy] at p3 ⊢
  clear e1 e2 g1 g2 g3 g4 g5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 aS aZ a1 a2 a3 a4 a5 p1 p2 p4 p5 hw'
  repeat' apply max_le
  all_goals omega

/-! ## Reference names (P-AF21p) -/

/-- `thm:peak`: the repaired J5 driver core returns to its live set and peaks no higher than the J5 core. -/
theorem j5AqftR_peak (P : ShorLoweringPolicy) : J5AqftPeakRStmt P := sf_r_peak P

/-- `lem:nv`. -/
theorem j5AqftR_nonvacuous :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      (∀ (L : PhaseProductLowerer) (r : ExtReg), (FourierChoice.directCT 1).Fits L r ∧ (FourierChoice.classic 1).Fits L r) :=
  sf_r_nv

/-! ## The table's reserve beside J5 (lane B, by hand)

`arithmeticCT`'s `ReserveFits` is forshor_aqft's `TableReserveOK`. At the ancilla-free compiler (need `0`) it is the
exact QFT's reserve condition, which the J5 core's workspace condition gives at every site. -/

/-- At `ofPolicyShaved P` the table's reserve condition is the exact QFT's. -/
theorem tableReserveOK_shaved (P : ShorLoweringPolicy) (t : ℕ) (e : ExtReg) :
    TableReserveOK (PhaseProductLowerer.ofPolicyShaved P) t e ↔ (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK e :=
  Iff.rfl

/-- `arithmeticCT t` fits a register the exact AF QFT fits, for every positive `t`. -/
theorem arithmeticCT_fits_shaved (P : ShorLoweringPolicy) {t : ℕ} (ht : 0 < t) {e : ExtReg}
    (h : (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK e) :
    (FourierChoice.arithmeticCT t).Fits (PhaseProductLowerer.ofPolicyShaved P) e :=
  ⟨ht, (tableReserveOK_shaved P t e).mpr h⟩

/-! ## P-AF21q (`thm:peakA`), by hand (lane B): `arithmeticCT` on the scratch

P-AF21p's proof with the scratch sites through grow's `PFact.site'` (the table's walk from a live set disjoint from the
scratch's reserve, at `roleTerm (arithmeticCT t) = approxQftPeak`, which is the exact QFT's term at need `0`). -/

/-- Step 4 (J5 plan) walked from `L` to `L` for every scratch choice whose reserve fits (lane B, by hand: P-AF21p's
`sf_r_step4` with grow's `PFact.site'`, the site at `roleTerm`, `≤` the exact QFT's term). -/
theorem sf_r_step4A (P : ShorLoweringPolicy) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (L : Finset ℕ)
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) :
    ∃ q : ℕ, q ≤ Rec.qftPeakOf AF.zeroWalk ctx.scratch.width ∧
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) true L L
        (L.card + max q (max 0 (1 + negationScratch P.negation ctx.scratch.width))) := by
  
  refine ⟨AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch),
    sf_pk_roleTerm_le P _ _, ?_⟩
  have sf := AF.siteFacts_strip (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk 1
  have site : ∀ s, siteRole s = .scratch → ∀ d, AqftPeak.PFact (sf_pk_A P ch)
      (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.qft s) d L L
      (L.card + AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch)) := by
    intro s hs d
    have reg := sf_siteRegister_scratch ctx s hs
    have := AqftPeak.PFact.site' (A := sf_pk_A P ch) (F := PhaseProductLowerer.ofPolicyShavedFacts P)
      (ctx := ctx) (L := L) s (fits s).2
      (by rw [reg]; exact h.scratch_live) (by rw [reg]; exact h.scratch_res) d
    refine this.congr_peak ?_
    show L.card + _ = _
    simp only [sf_pk_A, hs, reg]
  have pp : ∀ (phi : Angle) d, SFactL (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
      (fun _ _ _ _ => 0) (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace)) d L L (L.card + 0) := by
    intro phi d
    rw [show AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace) = _ from AF7bP.unextendBy_macro _ _ _ _ _ _]
    exact sf.1 phi ctx.work.active ctx.scratch.active d L h.work_live h.scratch_live
  obtain ⟨dF, dB⟩ := diff_factsL (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) (L := L) (ctx.data.grow 1) ctx.hstep4.data_can_grow
    (regSize ctx.work.active) h.data_live h.scratch_live h.data_res
  have hsign : cmpLtNWSignQubit ctx.scratch
      (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)) ∈ L := by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  have cn := SFactL.CNOT (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) hsign h.flag_mem true
  have ppA : ∀ d, AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
      (.atom (AF.fullBoardAF 1 (Gate.PhaseProdUsing ((2 * (ctx.N : ℚ)) /
        (ASize ctx.hstep4.mulWorkspace.zExt.active : ℚ)) ctx.work.active ctx.scratch.active
        ctx.hstep4.mulWorkspace)) (sf_pk_qftTrace_fba rfl)) d L L (L.card + 0) :=
    fun d => AqftPeak.PFact.atom (A := sf_pk_A P ch) (F := PhaseProductLowerer.ofPolicyShavedFacts P)
      _ (pp _ d)
  have dFp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := cmpLtNWDifference (ctx.data.grow 1) ctx.work
    ctx.scratch ctx.hstep4.data_can_grow) (by unfold cmpLtNWDifference; rfl)
    (g' := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)
    (AF7bP.diff_fix _ _ _ _ _ _) (d := true) (by unfold cmpLtNWDifference; exact dF)
  have dBp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := cmpLtNWDifference (ctx.data.grow 1) ctx.work
    ctx.scratch ctx.hstep4.data_can_grow) (by unfold cmpLtNWDifference; rfl)
    (g' := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)
    (AF7bP.diff_fix _ _ _ _ _ _) (d := false) (by unfold cmpLtNWDifference; exact dB)
  have cnp := sf_pk_atom (P := P) (ch := ch) (ctx := ctx) (g := Gate.CNOT (cmpLtNWSignQubit ctx.scratch
      (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) ctx.flag) rfl rfl
    (d := true) cn
  have mulF : ∀ e x, siteRole e = .scratch → siteRole x = .scratch →
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.comparatorMulPlan ctx e x)) true L L (L.card + max (AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch)) (max 0 (AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch)))) :=
    fun e x he hx => AqftPeak.PFact.seq (site e he true)
      (AqftPeak.PFact.seq (ppA true) (AqftPeak.PFact.adj (site x hx false)))
  have mulB : ∀ e x, siteRole e = .scratch → siteRole x = .scratch →
      AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
        (sf_pk_j5Plan (AqftPeak.comparatorMulPlan ctx e x)) false L L (L.card + max (max (AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch)) 0) (AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) ctx.scratch.width (ch .scratch))) :=
    fun e x he hx => AqftPeak.PFact.seqB
      (AqftPeak.PFact.seqB (AqftPeak.PFact.adj (site x hx true)) (ppA false)) (site e he false)
  have full := AqftPeak.PFact.seq (mulF .step4ComputeEnter .step4ComputeExit rfl rfl)
    (AqftPeak.PFact.seq dFp (AqftPeak.PFact.seq cnp (AqftPeak.PFact.seq (AqftPeak.PFact.adj dBp)
      (AqftPeak.PFact.adj (mulB .step4UncomputeExit .step4UncomputeEnter rfl rfl)))))
  refine (full : AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
    (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) true L L _).congr_peak ?_
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff, PhaseProductLowerer.ofPolicyShaved_policy] <;> omega



/-- **`thm:peakA`**: the repaired core's peak for every role choice. -/
theorem sf_r_peakA (P : ShorLoweringPolicy) : J5AqftPeakRAStmt P := by
  intro hP ch ctx hw L h fits
  by_cases hne : ∀ t, ch .scratch ≠ .arithmeticCT t
  · exact j5AqftR_peak P hP ch hne ctx hw L h fits
  have hex : ch .scratch ≠ .exact := by
    intro he; exact hne (fun t ht => by rw [he] at ht; cases ht)
  have hw' : (sf_pk_A P ch).compiler.GateWorkspaceOK ((sf_pk_j5Plan (corePlan ctx)).erase ctx) := by
    rw [sf_pk_j5Plan_erase]; exact j5Erase_wsOK _ rfl ctx (corePlan ctx) hw
  obtain ⟨e1, e2⟩ := sf_r_walk_eq P ch ctx hw hex hw' L
  have f1 := sf_pk_step1 (P := P) (ch := ch) (fits .step1).2 h
  have f2 := sf_pk_step2 (P := P) (ch := ch) (fits .step2Enter).2 h
  have f3 := sf_pk_step3 (P := P) (ch := ch) h
  have f5 := sf_pk_step5 (P := P) (ch := ch) (fits .step1).2 h
  obtain ⟨q, hq, f4⟩ := sf_r_step4A P ch ctx L h fits
  obtain ⟨r1, r2⟩ := sf_r_release P ctx L h
  obtain ⟨g1, a1, p1⟩ := f1
  obtain ⟨g2, a2, p2⟩ := f2
  obtain ⟨g3, a3, p3⟩ := f3
  obtain ⟨g4, a4, p4⟩ := f4
  obtain ⟨g5, a5, p5⟩ := f5
  obtain ⟨b1, c1⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step1Plan ctx)) hw'.1 true L g1
  obtain ⟨b2, c2⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step2Plan ctx)) hw'.2.1 true L g2
  obtain ⟨b3, c3⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step3Plan ctx)) hw'.2.2.1 true L g3
  obtain ⟨b4, c4⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step4Plan ctx)) hw'.2.2.2.1 true L g4
  obtain ⟨b5, c5⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    (sf_pk_j5Plan (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))) hw'.2.2.2.2 true L g5
  rw [e1, e2]
  obtain ⟨-, pc⟩ := sf_pk_j5Core P hP ctx hw L h
  rw [pc]
  change peak (scratchFor P.negation) _ true L = _ at c1
  change peak (scratchFor P.negation) _ true L = _ at c2
  change peak (scratchFor P.negation) _ true L = _ at c3
  change peak (scratchFor P.negation) _ true L = _ at c4
  change peak (scratchFor P.negation) _ true L = _ at c5
  have aS : after (LowGate.seq (LowGate.zeroDealloc ctx.scratch 1) ((sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1)) true (L ∪ allocBits ctx.scratch 1) = L := by
    show after _ true (after (LowGate.zeroDealloc ctx.scratch 1) true (L ∪ allocBits ctx.scratch 1)) = L
    rw [r1, b4, a4]
  have aZ : after (LowGate.zeroDealloc ctx.scratch 1 ;; (sf_pk_j5Plan (AqftPeak.step4Plan ctx)).lower (sf_pk_A P ch) ctx hw'.2.2.2.1) true (L ∪ allocBits ctx.scratch 1) = L := aS
  simp only [peak_seq, after_seq, b1, c1, p1, a1, b2, c2, p2, a2, b3, c3, p3, a3, b5, c5, p5, a5, aZ, r1, r2, c4, p4]
  refine ⟨trivial, ?_⟩
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : (siteRegister ctx .step2Enter).width = ctx.data.width + 1 := ExtReg.width_grow ctx.data 1 hcap1
  have hw0 : (siteRegister ctx .step1).width = ctx.work.width := rfl
  have bW := sf_pk_roleTerm_le P (siteRegister ctx .step1).width (ch .work)
  have bD := sf_pk_roleTerm_le P (siteRegister ctx .step2Enter).width (ch .dataCarry)
  rw [hw0] at bW ⊢
  rw [hw1] at bD ⊢
  have hn := one_le_negationScratch P.negation ctx.scratch.width
  simp only [Rec.modMulPeakWithLAF, Rec.modMulPhasePeaksWithLAF, List.foldr, step3Peak,
    PhaseProductLowerer.ofPolicyShaved_policy] at p3 ⊢
  clear e1 e2 g1 g2 g3 g4 g5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 aS aZ a1 a2 a3 a4 a5 p1 p2 p4 p5 hw'
  repeat' apply max_le
  all_goals omega

/-- `thm:peakA` (reference name). -/
theorem j5AqftR_peakA (P : ShorLoweringPolicy) : J5AqftPeakRAStmt P := sf_r_peakA P

end J5Aqft
end Hybrid
