import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeOff

/-! Plain tree walks on the actual base sets. All Fourier providers use at most two
extra wires. Step 3 attains its own peak, and its live scratch bit must be consumed. -/

set_option autoImplicit false

namespace Hybrid.J5Aqft.TreePlain

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.SF16 Shor.AF.SF17p Shor.AF.KickLower
open Shor.AF.Quotient.PQ5 (sf8_macro_c sf8_macro_u sf8_strip_LWT sf_C2_N4d)
open TreeKickWalk (scLayout scControl scContext scWorkspace coLayout coContext coWorkspace coQftWorkspace)

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {ctx : ArithmeticContext} {L : Finset ℕ}

private abbrev lowered (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (q : ArithmeticPlan) (h : (ofTreeShaved P t).GateWorkspaceOK (q.erase ctx)) :=
  j5LowerR ⟨ofTreeShaved P t, ch⟩ ctx q (j5Erase_wsOK _ rfl ctx q h)

private theorem join_walk {a b : LowGate} {M N : Finset ℕ} {B : ℕ} {nm : NegationMethod}
    (ha : kW nm a L M B) (hb : kW nm b M N B) : kW nm (.seq a b) L N B :=
  kW_mono (kW_seq ha hb) (max_le le_rfl le_rfl)

private theorem join_reverse {a b : LowGate} {B : ℕ} {nm : NegationMethod}
    (hb : kW nm (.adj b) L L B) (ha : kW nm (.adj a) L L B) : kW nm (.adj (.seq a b)) L L B :=
  join_walk hb ha

private theorem ordinary (hP : P.Admissible) (t : ShorLoweringTree) (g : Gate)
    (h : (ofTreeShaved P t).GateWorkspaceOK g) (d : Bool) {M : Finset ℕ} {B : ℕ}
    (hf : SFactL (ofTreeShaved P t) AF.zeroWalk (fun _ _ _ _ => 0) g d L M B) :
    after ((ofTreeShaved P t).lowerGate g h) d L = M ∧
      peak (scratchFor P.negation) ((ofTreeShaved P t).lowerGate g h) d L = B := by
  let F := ofTreeShavedFacts P t
  obtain ⟨ha, hp⟩ := lower_walkL (ofTreeShaved P t) AF.zeroWalk F.peak.walk F.peak.cwalk hP g h d L hf.1
  exact ⟨ha.trans hf.2.1, hp.trans hf.2.2⟩

private theorem fixed_atom (hP : P.Admissible) (t : ShorLoweringTree) (g : Gate)
    (h : (ofTreeShaved P t).GateWorkspaceOK g) (eq : AF.fullBoardAF 1 g = g) (d : Bool) {M : Finset ℕ} {B : ℕ}
    (hf : SFactL (ofTreeShaved P t) AF.zeroWalk (fun _ _ _ _ => 0) g d L M B) :
    after (sf_printedTq t P g h) d L = M ∧ peak (scratchFor P.negation) (sf_printedTq t P g h) d L = B := by
  unfold sf_printedTq
  rw [PhaseProductLowerer.lowerGate_congr _ eq _ h]
  exact ordinary hP t g h d hf

private theorem strip_walk (hP : P.Admissible) (t : ShorLoweringTree) (ctrl : Option ℕ) (φ : Angle)
    (a b : Reg) (g : Gate) (hg : macroArgs? g = some (ctrl, φ, a, b)) (h : (ofTreeShaved P t).GateWorkspaceOK g)
    (ha : regQubitSet a ⊆ L) (hb : regQubitSet b ⊆ L) (hc : ∀ i, ctrl = some i → i ∈ L)
    (d : Bool) (e : ℕ) :
    kW P.negation (if d then sf_printedTq t P g h else .adj (sf_printedTq t P g h)) L L (L.card + e) := by
  rw [sf_N9_printed_siteTq t P hP ctrl φ a b g hg h]
  have w := sf8_strip_LWT P t P.negation ctrl φ a b L ha hb hc
  cases d with
  | true => exact kW_mono (kW_of_LW w) (Nat.le_add_right _ _)
  | false => exact kW_mono (kW_of_LW (sf_C2_N4d w)) (Nat.le_add_right _ _)

private theorem site_space (H : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) (s : Site) :
    regQubitSet (siteRegister ctx s).active ⊆ L ∧ _root_.Disjoint L (regQubitSet (siteRegister ctx s).reserve) := by
  cases s with
  | step1 | step5 => exact ⟨H.work_live, H.work_res⟩
  | step2Enter | step2Exit => exact ⟨H.data_live, H.data_res⟩
  | _ => rw [sf_siteRegister_scratch _ _ rfl]; exact ⟨H.scratch_live, H.scratch_res⟩

private theorem provider_walk (hP : P.Admissible) (t : ShorLoweringTree)
    (H : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) (ch : Role → FourierChoice) (s : Site)
    (fit : (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)) (d : Bool) :
    let g := (ch (siteRole s)).circuit (ofTreeShaved P t) (siteRegister ctx s) h
    after g d L = L ∧ peak (scratchFor P.negation) g d L ≤ L.card + 2 := by
  let A : ArithmeticPolicy := ⟨ofTreeShaved P t, ch⟩
  let F := ofTreeShavedFacts P t
  obtain ⟨hr, hres⟩ := site_space H s
  obtain ⟨good, a, b⟩ := AqftPeak.PFact.site' (A := A) (F := F) (ctx := ctx) s fit.2 hr hres d
  obtain ⟨ha, hb⟩ := AqftPeak.lower_walk_aqft A F ctx hP (.qft s) h d L good
  have cap : ∀ n c, AqftPeak.roleTerm F n c ≤ 2 := by
    intro n c
    cases c with
    | exact | arithmeticCT => exact ReferenceAF.qftPeakOf_zeroWalk_le n
    | classic | directCT => exact Nat.zero_le _
  exact ⟨ha.trans a, (hb.trans b).le.trans (Nat.add_le_add_left (cap _ _) _)⟩

private theorem two_le_step (nm : NegationMethod) (n : ℕ) : 2 ≤ step3Peak nm n := by
  unfold step3Peak
  omega

section Steps

variable (hP : P.Admissible) (t : ShorLoweringTree)
    (H : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))

include hP H fits

private theorem site (s : Site) (hs : s ≠ .step4ComputeEnter)
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)) (d : Bool) :
    let g := lowered P t ch ctx (.qft s) h
    kW P.negation (if d then g else .adj g) L L (L.card + step3Peak P.negation ctx.scratch.width) := by
  have rel : ∀ c g, scratchRelease ctx c s g = g := by
    intro c g
    cases s <;> first | rfl | exact (hs rfl).elim
  obtain ⟨a, b⟩ := provider_walk hP t H ch s (fits s) h d
  dsimp only [lowered, j5LowerR]
  rw [rel]
  have hp := b.trans (Nat.add_le_add_left (two_le_step P.negation ctx.scratch.width) L.card)
  cases d <;> exact ⟨a, hp⟩

private theorem entry (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx .step4ComputeEnter)) :
    kW P.negation (lowered P t ch ctx (.qft .step4ComputeEnter) h) (L ∪ allocBits ctx.scratch 1) L
      (L.card + step3Peak P.negation ctx.scratch.width) := by
  refine kW_mono (B := L.card + 2) ?_ (Nat.add_le_add_left (two_le_step _ _) _)
  dsimp only [lowered, j5LowerR, siteRole]
  by_cases he : ch .scratch = .exact
  · let r := siteRegister ctx .step4ComputeEnter
    have er : r = ctx.scratch := sf_siteRegister_scratch _ _ rfl
    obtain ⟨hr, hs⟩ := site_space H .step4ComputeEnter
    have hw : 2 ≤ r.width := by rw [er]; exact scratch_wide ctx.hstep4
    obtain ⟨a, b⟩ := ordinary hP t (.QFT r) h true (SFactL.qft_prelive hw hr hs)
    rw [show allocBits r 1 = allocBits ctx.scratch 1 from congrArg (fun z => allocBits z 1) er] at a b
    rw [he]
    exact ⟨a, b.le.trans (Nat.add_le_add_left (ReferenceAF.qftPeakOf_zeroWalk_le _) _)⟩
  · obtain ⟨a, b⟩ := sf_r_release P ctx L H
    have hz : kW P.negation (.zeroDealloc ctx.scratch 1) (L ∪ allocBits ctx.scratch 1) L (L.card + 2) :=
      ⟨a, b.le.trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _)⟩
    have hd : kW P.negation ((ch .scratch).circuit (ofTreeShaved P t) (siteRegister ctx .step4ComputeEnter) h)
        L L (L.card + 2) := provider_walk hP t H ch .step4ComputeEnter (fits _) h true
    have hseq := join_walk hz hd
    cases hc : ch .scratch <;> rw [hc] at hseq <;> first | exact hseq | exact (he hc).elim

private theorem outer_steps (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let w := lowered P t ch ctx
    let B := L.card + step3Peak P.negation ctx.scratch.width
    kW P.negation (w (AqftPeak.step1Plan ctx) h.1) L L B ∧
    kW P.negation (w (AqftPeak.step2Plan ctx) h.2.1) L L B ∧
    kW P.negation (w (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) h.2.2.2.2) L L B := by
  let e := step3Peak P.negation ctx.scratch.width
  have hc : ∀ i, some ctx.ctrl = some i → i ∈ L := fun i h => by cases h; exact H.ctrl_mem
  have hh (d : Bool) :
      let g := sf_printedTq t P (H_reg ctx.work.active) h.1.1
      kW P.negation (if d then g else .adj g) L L (L.card + e) := by
    obtain ⟨a, b⟩ := fixed_atom hP t (H_reg ctx.work.active) h.1.1 (AF7bP.Hreg_fix _ _ _) d
      (SFactL.H_reg H.work_live d)
    cases d <;> exact ⟨a, b.le.trans (Nat.le_add_right _ _)⟩
  have h1 := strip_walk hP t (some ctx.ctrl) _ ctx.data.active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.1.2.1 H.data_active_live H.work_live hc true e
  have h2 := strip_walk hP t none _ ctx.work.active (ctx.data.grow 1).active _ (sf8_macro_u _ _ _ _)
    h.2.1.2.1 H.work_live H.data_live (fun _ h => by cases h) true e
  have h5 := strip_walk hP t (some ctx.ctrl) _ (ctx.data.grow 1).active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.2.2.2.2.2.1 H.data_live H.work_live hc false e
  have q1 := site hP t H ch fits .step1 (by decide) h.1.2.2 false
  have q2 := site hP t H ch fits .step2Enter (by decide) h.2.1.1 true
  have q2' := site hP t H ch fits .step2Exit (by decide) h.2.1.2.2 false
  have q5 : kW P.negation (.adj (.adj (lowered P t ch ctx (.qft .step5) h.2.2.2.2.2.2))) L L (L.card + e) :=
    site hP t H ch fits .step5 (by decide) h.2.2.2.2.2.2 true
  exact ⟨join_walk (hh true) (join_walk h1 q1), join_walk q2 (join_walk h2 q2'),
    join_reverse (join_reverse q5 h5) (hh false)⟩

private theorem comparator (h : (ofTreeShaved P t).GateWorkspaceOK ((AqftPeak.step4Plan ctx).erase ctx)) :
    kW P.negation (lowered P t ch ctx (AqftPeak.step4Plan ctx) h) (L ∪ allocBits ctx.scratch 1) L
      (L.card + step3Peak P.negation ctx.scratch.width) := by
  let e := step3Peak P.negation ctx.scratch.width
  have qe := entry hP t H ch fits h.1.1
  have qx := site hP t H ch fits .step4ComputeExit (by decide) h.1.2.2 false
  have qu := site hP t H ch fits .step4UncomputeExit (by decide) h.2.2.2.2.1 false
  have qv : kW P.negation (.adj (.adj (lowered P t ch ctx (.qft .step4UncomputeEnter) h.2.2.2.2.2.2))) L L
      (L.card + e) := site hP t H ch fits .step4UncomputeEnter (by decide) h.2.2.2.2.2.2 true
  have prod := strip_walk hP t none _ ctx.work.active ctx.scratch.active _ (sf8_macro_u _ _ _ _)
    h.1.2.1 H.work_live H.scratch_live (fun _ h => by cases h)
  have mul := join_walk qe (join_walk (prod true e) qx)
  have unmul := join_reverse (join_reverse qv (prod false e)) qu
  let diff := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow
  let D := sf_printedTq t P diff h.2.1
  obtain ⟨df, db⟩ := diff_factsL (Lw := ofTreeShaved P t) (need := AF.zeroWalk) (pc := fun _ _ _ _ => 0)
    (S := ctx.scratch) (ctx.data.grow 1) ctx.hstep4.data_can_grow (regSize ctx.work.active)
    H.data_live H.scratch_live H.data_res
  have hf := fixed_atom hP t diff h.2.1 (AF7bP.diff_fix _ _ _ _ _ _) true df
  have hb := fixed_atom hP t diff h.2.1 (AF7bP.diff_fix _ _ _ _ _ _) false db
  have cap : L.card + (1 + negationScratch P.negation ctx.scratch.width) ≤ L.card + e :=
    Nat.add_le_add_left (Nat.add_le_add_left (le_max_right _ _) 1) _
  have wf : kW P.negation D L L (L.card + e) := ⟨hf.1, hf.2.le.trans cap⟩
  have wb : kW P.negation (.adj D) L L (L.card + e) := ⟨hb.1, hb.2.le.trans cap⟩
  let sign := cmpLtNWSignQubit ctx.scratch
    (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))
  have live : (LowGate.CNOT sign ctx.flag).usedQubits ⊆ L := by
    simp only [LowGate.usedQubits, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨H.scratch_live (rd_sign_mem ctx.hstep4 _), H.flag_mem⟩
  have cn : kW P.negation (.CNOT sign ctx.flag) L L (L.card + e) := kW_of_LW (rd_prim _ rfl live _ _)
  exact join_walk mul (join_walk wf (join_walk cn (join_walk wb unmul)))

/-- Plain tree core: the Step-3 peak is both sufficient and attained. -/
theorem core_peak (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let g := j5AqftTreeCoreR P t ch ctx h
    after g true L = L ∧ peak (scratchFor P.negation) g true L =
      L.card + step3Peak P.negation ctx.scratch.width := by
  let w := lowered P t ch ctx
  let B := L.card + step3Peak P.negation ctx.scratch.width
  obtain ⟨w1, w2, w5⟩ := outer_steps hP t H ch fits h
  have w4 := comparator hP t H ch fits h.2.2.2.1
  have h3 := fixed_atom hP t (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) h.2.2.1
    (AF7bP.step3_fix _ _ _ _ _ _) true (step3_factL ctx.N ctx.hstep4 H)
  have w3 : kW P.negation (w (AqftPeak.step3Plan ctx) h.2.2.1) L (L ∪ allocBits ctx.scratch 1) B :=
    ⟨h3.1, h3.2.le⟩
  have up := join_walk w1 (join_walk w2 (join_walk w3 (join_walk w4 w5)))
  refine ⟨up.1, le_antisymm up.2 ?_⟩
  change B ≤ peak (scratchFor P.negation) (.seq (w (AqftPeak.step1Plan ctx) h.1)
    (.seq (w (AqftPeak.step2Plan ctx) h.2.1) (.seq (w (AqftPeak.step3Plan ctx) h.2.2.1)
      (.seq (w (AqftPeak.step4Plan ctx) h.2.2.2.1)
        (w (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) h.2.2.2.2))))) true L
  unfold w
  rw [peak_seq, w1.1, peak_seq, w2.1, peak_seq]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left h3.2.ge))

end Steps

/-! ## Whole plain runs -/

variable {inst : ShorOrderFindingInstance} {m : ℕ}

set_option maxRecDepth 8192 in
theorem measured_peak (hP : P.Admissible) (ch : Role → FourierChoice) (hw : scWorkspace P t inst m)
    (fits : ∀ j s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (scContext P t inst m j) s)) :
    let rl := scLayout P t inst m
    let B := scBase P t inst m
    let g := j5AqftTreeSemiclassical P t ch inst m hw
    g.after B = B ∧ g.peakQubitsFor P.negation B = B.card + step3Peak P.negation rl.scratch.width := by
  let F := ofTreeShaved P t
  let rl := scLayout P t inst m
  let B := scBase P t inst m
  let U := fun j => j5AqftTreeCoreR P t ch (scContext P t inst m j) (hw j)
  have H := Readout.mulSpace_baseSC (PhaseProductLowerer.Reference.referenceCircuitWorkspace F inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace F inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalLayout F inst m)
  have hU : ∀ j < regSize rl.x.active,
      MFact P (.unitary (U j)) B B (B.card + step3Peak P.negation rl.scratch.width) := by
    intro j _
    exact core_peak (ctx := scContext P t inst m j) hP t H ch (fits j) (hw j)
  have h := measuredCircuit_fact rl.data.active U (fun _ hq => H.data_active_live (mem_regQubitSet.mpr hq))
    H.ctrl_mem _ hU
  rw [ite_eq_right (PhaseProductLowerer.Reference.referenceX_pos F inst m).ne'] at h
  exact h

private theorem chain_peak (nm : NegationMethod) (A : ℕ → ℕ → LowGate) (B : Finset ℕ) (T : ℕ)
    (qs : List ℕ) (e : ℕ) (ha : ∀ i q, q ∈ qs → after (A i q) true B = B ∧
      peak (scratchFor nm) (A i q) true B = B.card + T) :
    after (lowSteps A e qs) true B = B ∧ peak (scratchFor nm) (lowSteps A e qs) true B =
      B.card + (if qs = [] then 0 else T) := by
  induction qs generalizing e with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    obtain ⟨a, b⟩ := ha e q List.mem_cons_self
    obtain ⟨c, d⟩ := ih (e + 1) (fun i r hr => ha i r (List.mem_cons_of_mem _ hr))
    simp only [lowSteps, after_seq, peak_seq, a, b, c, d, List.cons_ne_nil, ite_false, true_and]
    exact max_eq_left (Nat.add_le_add_left (by split <;> omega) _)

set_option maxRecDepth 8192 in
theorem coherent_peak (hP : P.Admissible) (ch : Role → FourierChoice) (hq : coQftWorkspace P t inst m)
    (hw : coWorkspace P t inst m)
    (fits : ∀ e q, q ∈ (coLayout P t inst m).x.active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (coContext P t inst m e q) s)) :
    let rl := coLayout P t inst m
    let B := ReferenceAF.baseSet (ofTreeShaved P t) inst m
    let g := j5AqftTreeCoherent P t ch inst m hq hw
    after g true B = B ∧ g.peakQubitsFor P.negation B = B.card + step3Peak P.negation rl.scratch.width := by
  let F := ofTreeShaved P t
  let rl := coLayout P t inst m
  let B := ReferenceAF.baseSet F inst m
  let T := step3Peak P.negation rl.scratch.width
  let Q := F.lowerGate (IQFT rl.x) hq
  let A := fun e q => if h : q ∈ rl.x.active.qubits then
    j5AqftTreeCoreR P t ch (coContext P t inst m e q) (hw e q h) else LowGate.id
  have ok := ReferenceAF.layoutOK F inst m
  have space := ReferenceAF.orderFindingSpaceLayout F inst m
  have hx : regQubitSet rl.x.active ⊆ B := fun _ h => mem_base_of (Or.inl h)
  have hne : rl.x.active.qubits ≠ [] := by
    have hpos : 0 < rl.x.active.qubits.length := PhaseProductLowerer.Reference.referenceX_pos F inst m
    exact List.ne_nil_of_length_pos hpos
  have hU : ∀ e q, q ∈ rl.x.active.qubits → after (A e q) true B = B ∧
      peak (scratchFor P.negation) (A e q) true B = B.card + T := by
    intro e q hm
    have H := mulSpace_base ok.modMul ok.step4Workspace space (mem_regQubitSet.mpr hm)
    unfold A
    rw [dite_eq_left hm]
    exact core_peak (ctx := coContext P t inst m e q) hP t H ch (fits e q hm) (hw e q hm)
  obtain ⟨as', ps⟩ := chain_peak P.negation A B T rl.x.active.qubits 0 hU
  rw [ite_eq_right hne] at ps
  have wh : WalkFact (scratchFor P.negation) B (hRegLow rl.x.active) 0 :=
    retainedHadamards_fact P.negation (fun _ h => hx (mem_regQubitSet.mpr h))
  have hi := initY1Low_fact (P := P) (y := rl.data.active) (L := B)
    (fun _ h => mem_base_of (Or.inr (Or.inl (mem_regQubitSet.mpr (List.mem_append_left _ h)))))
  have ai : after (initY1Low rl.data.active) true B = B := hi.1
  have pi : peak (scratchFor P.negation) (initY1Low rl.data.active) true B = B.card := hi.2
  have wq := (lowerIQFT_walk hP (ofTreeShavedFacts P t) hq hx (base_x_reserve ok.modMul ok.step4Workspace space)) true
  have aq : after Q true B = B := wq.1
  have pq : peak (scratchFor P.negation) Q true B ≤ B.card + T :=
    wq.2.1.le.trans (Nat.add_le_add_left ((ReferenceAF.qftPeakOf_zeroWalk_le rl.x.width).trans (two_le_step _ _)) _)
  change after (coherentCircuit rl.x.active rl.data.active A Q) true B = B ∧
    peak (scratchFor P.negation) (coherentCircuit rl.x.active rl.data.active A Q) true B = B.card + T
  constructor
  · rw [coherentCircuit, after_seq, (wh true).1, after_seq, ai, after_seq, as', aq]
  · rw [coherentCircuit, peak_seq, (wh true).1, peak_seq, ai, peak_seq, as', (wh true).2.1, pi, ps,
      max_eq_left pq, Nat.add_zero, max_eq_right (Nat.le_add_right _ _), max_eq_right (Nat.le_add_right _ _)]

end Hybrid.J5Aqft.TreePlain
