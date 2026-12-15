import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRoles

/-!
# Width-parametric walk of the mixed tree J5 driver multiplication (tree port of D4's core walk)

The macro fallback uses Q20's tree strip walk. Step 3 and the comparator difference
have no kicked nodes, so the ordinary lowerer walks apply by reduction.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft.TreeKickWalk

open Shor Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF17p
open Shor.AF.Quotient.PQ5 (sf_LW sf_LW_mono sf_C2_N4d sf8_Hreg_LW sf8_macro_c sf8_macro_u sf8_strip_LWT)

private theorem chain {m : NegationMethod} {a b : LowGate} {L M N : Finset ℕ} {B : ℕ}
    (ha : kW m a L M B) (hb : kW m b M N B) : kW m (.seq a b) L N B :=
  kW_mono (kW_seq ha hb) (max_le le_rfl le_rfl)

private theorem reverse_chain {m : NegationMethod} {a b : LowGate} {L : Finset ℕ} {B : ℕ}
    (hb : kW m (.adj b) L L B) (ha : kW m (.adj a) L L B) : kW m (.adj (.seq a b)) L L B :=
  chain hb ha

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {σ : KScopes} {p : KParams} {x : ExtReg} {ctx : ArithmeticContext}
  {f : Form} {L : Finset ℕ}

private theorem tree_site (t : ShorLoweringTree) {rl : Shor.Reference.ReferenceShorLayout} {c : ℕ}
    (C : J5Ctx P σ p rl f c L) (ctrl : Option ℕ) (φ : Angle) (a b : Reg) (G : Gate)
    (hG : macroArgs? G = some (ctrl, φ, a, b)) (h : (ofTreeShaved P t).GateWorkspaceOK G)
    (ha : regQubitSet a ⊆ L) (hb : regQubitSet b ⊆ L) (hc : ∀ i, ctrl = some i → i ∈ L)
    (hw : a.width < bigMstar ∧ b.width < bigMstar) :
    sf_LW P.negation (lowerGateK P t (ofTreeShaved P t) (j5Run σ p rl) 1 (j5Classifier rl) G h)
      L (j5Run σ p rl).lay.car.width := by
  cases G with
  | seq U V =>
    cases hs : (j5Classifier rl).site ctrl a b with
    | none =>
      simp only [lowerGateK, hG, hs]
      exact sf_LW_mono (sf8_strip_LWT P t P.negation ctrl φ a b L ha hb hc) (Nat.zero_le _)
    | some s =>
      simp only [lowerGateK, hG, hs]
      exact site_proof P C.adm t (ofTreeShaved P t) (j5Run σ p rl) s f (C.form s) rfl C.nb3
        C.fits C.hosted ctrl φ a b L ha hb (fun i e => ⟨hc i e, C.t_mem⟩) C.cat_sub C.carL (fun _ => hw)
  | _ => simp [macroArgs?] at hG

private theorem plain_walk (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (G : Gate) (h : (ofTreeShaved P t).GateWorkspaceOK G) (d : Bool) {M : Finset ℕ} {B : ℕ}
    (hf : SFactL (ofTreeShaved P t) AF.zeroWalk (fun _ _ _ _ => 0) G d L M B) :
    after ((ofTreeShaved P t).lowerGate G h) d L = M ∧
      peak (scratchFor P.negation) ((ofTreeShaved P t).lowerGate G h) d L = B := by
  let F := ofTreeShavedFacts P t
  obtain ⟨ha, hp⟩ := lower_walkL (ofTreeShaved P t) AF.zeroWalk F.peak.walk F.peak.cwalk hP G h d L hf.1
  exact ⟨ha.trans hf.2.1, hp.trans hf.2.2⟩

private theorem step3_walk (t : ShorLoweringTree) (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L)
    (h : (ofTreeShaved P t).GateWorkspaceOK (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag)) :
    let g := lowerGateK P t (ofTreeShaved P t) (j5Run σ p (layout x ctx)) 1 (j5Classifier (layout x ctx))
      (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) h
    after g true L = L ∪ allocBits ctx.scratch 1 ∧
      peak (scratchFor P.negation) g true L = L.card + step3Peak P.negation ctx.scratch.width :=
  plain_walk P t C.adm (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) h true
    (step3_factL ctx.N ctx.hstep4 C.mul)

private theorem difference_walk (t : ShorLoweringTree) (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L)
    (d : Bool) (h : (ofTreeShaved P t).GateWorkspaceOK
      (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)) :
    let g := lowerGateK P t (ofTreeShaved P t) (j5Run σ p (layout x ctx)) 1 (j5Classifier (layout x ctx))
      (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) h
    after g d L = L ∧ peak (scratchFor P.negation) g d L =
      L.card + (1 + negationScratch P.negation ctx.scratch.width) := by
  have hd := diff_factsL (Lw := ofTreeShaved P t) (need := AF.zeroWalk) (pc := fun _ _ _ _ => 0)
    (S := ctx.scratch) (ctx.data.grow 1) ctx.hstep4.data_can_grow (regSize ctx.work.active)
    C.mul.data_live C.mul.scratch_live C.mul.data_res
  cases d with
  | true => exact plain_walk P t C.adm _ h true hd.1
  | false => exact plain_walk P t C.adm _ h false hd.2

private theorem atom_bound {g : LowGate} {e car : ℕ} (ch : Role → FourierChoice)
    (h : sf_LW P.negation g L e) (he : e ≤ car) : kW P.negation g L L (L.card + coreExtra P t car ch ctx) :=
  kW_mono (kW_of_LW h) (Nat.add_le_add_left (he.trans ((le_max_left _ _).trans (le_max_right _ _))) _)

private theorem site_bound (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (s : Site) (hs : s ≠ .step4ComputeEnter)
    (fit : (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)) (d : Bool) :
    let g := lower P t σ p x ch ctx (.qft s) h
    kW P.negation (if d then g else .adj g) L L (L.card + coreExtra P t (j5Run σ p (layout x ctx)).lay.car.width ch ctx) := by
  obtain ⟨a, b⟩ := site_walk C ch s hs fit h d
  have hle : roleExtra P t (j5Run σ p (layout x ctx)).lay.car.width (siteRegister ctx s).width (ch (siteRole s)) ≤
      coreExtra P t (j5Run σ p (layout x ctx)).lay.car.width ch ctx := by
    rw [siteRegister_width]
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_right _ _)
    cases siteRole s with
    | work => exact le_max_left _ _
    | dataCarry => exact (le_max_left _ _).trans (le_max_right _ _)
    | scratch => exact (le_max_right _ _).trans (le_max_right _ _)
  have hp := b.le.trans (Nat.add_le_add_left hle L.card)
  cases d <;> exact ⟨a, hp⟩

private theorem steps125 (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let w := lower P t σ p x ch ctx
    let B := L.card + coreExtra P t (j5Run σ p (layout x ctx)).lay.car.width ch ctx
    kW P.negation (w (AqftPeak.step1Plan ctx) h.1) L L B ∧
    kW P.negation (w (AqftPeak.step2Plan ctx) h.2.1) L L B ∧
    kW P.negation (w (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) h.2.2.2.2) L L B := by
  let k := j5Run σ p (layout x ctx)
  let cls := j5Classifier (layout x ctx)
  have hc : ∀ c, some ctx.ctrl = some c → c ∈ L := fun c e => by cases e; exact C.mul.ctrl_mem
  have hh := sf8_Hreg_LW P t (ofTreeShaved P t) k 1 cls P.negation ctx.work.active L C.mul.work_live h.1.1
  have h1 := tree_site t C (some ctx.ctrl) _ ctx.data.active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.1.2.1 C.mul.data_active_live C.mul.work_live hc ⟨C.dataActW, C.workW.2⟩
  have h2 := tree_site t C none _ ctx.work.active (ctx.data.grow 1).active _ (sf8_macro_u _ _ _ _)
    h.2.1.2.1 C.mul.work_live C.mul.data_live (fun _ e => by cases e) ⟨C.workW.2, C.dataW⟩
  have h5 := tree_site t C (some ctx.ctrl) _ (ctx.data.grow 1).active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.2.2.2.2.2.1 C.mul.data_live C.mul.work_live hc ⟨C.dataW, C.workW.2⟩
  have q1 := site_bound C ch .step1 (by decide) (fits _) h.1.2.2 false
  have q2 := site_bound C ch .step2Enter (by decide) (fits _) h.2.1.1 true
  have q2' := site_bound C ch .step2Exit (by decide) (fits _) h.2.1.2.2 false
  have q5 := site_bound C ch .step5 (by decide) (fits _) h.2.2.2.2.2.2 true
  refine ⟨?_, ?_, ?_⟩
  · exact chain (atom_bound (ctx := ctx) ch hh (Nat.zero_le k.lay.car.width))
      (chain (atom_bound ch h1 le_rfl) q1)
  · exact chain q2 (chain (atom_bound ch h2 le_rfl) q2')
  · have q5' : kW P.negation (.adj (.adj (lower P t σ p x ch ctx (.qft .step5) h.2.2.2.2.2.2))) L L
        (L.card + coreExtra P t k.lay.car.width ch ctx) := q5
    exact reverse_chain (reverse_chain q5' (atom_bound ch (sf_C2_N4d h5) le_rfl))
      (atom_bound ch (sf_C2_N4d hh) (Nat.zero_le _))

private theorem step4_walk (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).GateWorkspaceOK ((AqftPeak.step4Plan ctx).erase ctx)) :
    kW P.negation (lower P t σ p x ch ctx (AqftPeak.step4Plan ctx) h) (L ∪ allocBits ctx.scratch 1) L
      (L.card + coreExtra P t (j5Run σ p (layout x ctx)).lay.car.width ch ctx) := by
  let k := j5Run σ p (layout x ctx)
  let cls := j5Classifier (layout x ctx)
  let B := L.card + coreExtra P t k.lay.car.width ch ctx
  have hstep : step3Peak P.negation ctx.scratch.width ≤ coreExtra P t k.lay.car.width ch ctx := le_max_left _ _
  have hentry := scratch_entry C ch (fits .step4ComputeEnter) h.1.1
  have hcap : max 1 (roleExtra P t k.lay.car.width ctx.scratch.width (ch .scratch)) ≤
      coreExtra P t k.lay.car.width ch ctx := by
    apply max_le
    · exact (Nat.le_add_right 1 _).trans hstep
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have qe := kW_mono hentry (Nat.add_le_add_left hcap L.card)
  have qx := site_bound C ch .step4ComputeExit (by decide) (fits _) h.1.2.2 false
  have qu := site_bound C ch .step4UncomputeExit (by decide) (fits _) h.2.2.2.2.1 false
  have qv : kW P.negation (.adj (.adj (lower P t σ p x ch ctx (.qft .step4UncomputeEnter) h.2.2.2.2.2.2))) L L B :=
    site_bound C ch .step4UncomputeEnter (by decide) (fits _) h.2.2.2.2.2.2 true
  have prod := tree_site t C none _ ctx.work.active ctx.scratch.active _ (sf8_macro_u _ _ _ _)
    h.1.2.1 C.mul.work_live C.mul.scratch_live (fun _ e => by cases e) ⟨C.workW.2, C.scrW.2⟩
  have mul := chain qe (chain (atom_bound ch prod le_rfl) qx)
  have unmul := reverse_chain (reverse_chain qv (atom_bound ch (sf_C2_N4d prod) le_rfl)) qu
  let diff := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow
  let D := lowerGateK P t (ofTreeShaved P t) k 1 cls diff h.2.1
  have hd := difference_walk t C
  have hdiff : L.card + (1 + negationScratch P.negation ctx.scratch.width) ≤ B :=
    Nat.add_le_add_left ((Nat.add_le_add_left (le_max_right _ _) 1).trans hstep) _
  have df : kW P.negation D L L B := ⟨(hd true h.2.1).1, (hd true h.2.1).2.le.trans hdiff⟩
  have db : kW P.negation (.adj D) L L B := ⟨(hd false h.2.1).1, (hd false h.2.1).2.le.trans hdiff⟩
  let sign := cmpLtNWSignQubit ctx.scratch
    (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))
  have hcn : (LowGate.CNOT sign ctx.flag).usedQubits ⊆ L := by
    simp only [LowGate.usedQubits, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨C.mul.scratch_live (rd_sign_mem ctx.hstep4 _), C.mul.flag_mem⟩
  have cn : kW P.negation (.CNOT sign ctx.flag) L L B :=
    kW_of_LW (rd_prim _ rfl hcn _ _)
  exact chain mul (chain df (chain cn (chain db unmul)))

/-- The actual mixed core returns to the input live set. Its bound is the maximum of
the Step-3 window, the macro carry window and the three chosen Fourier windows. -/
theorem core_walk (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    kW P.negation (j5AqftTreeCoreRK P t k (j5Classifier rl) ch ctx h) L L
      (L.card + coreExtra P t k.lay.car.width ch ctx) := by
  let k := j5Run σ p (layout x ctx)
  obtain ⟨w1, w2, w5⟩ := steps125 C ch fits h
  have w4 := step4_walk C ch fits h.2.2.2.1
  obtain ⟨a3, p3⟩ := step3_walk t C h.2.2.1
  have w3 : kW P.negation (lower P t σ p x ch ctx (AqftPeak.step3Plan ctx) h.2.2.1) L
      (L ∪ allocBits ctx.scratch 1) (L.card + coreExtra P t k.lay.car.width ch ctx) :=
    ⟨a3, p3.le.trans (Nat.add_le_add_left (le_max_left _ _) _)⟩
  exact chain w1 (chain w2 (chain w3 (chain w4 w5)))

/-- The mixed core is no higher than the all-kicked walk, without a numerical layout. -/
theorem core_walk_le (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    kW P.negation (j5AqftTreeCoreRK P t k (j5Classifier rl) ch ctx h) L L
      (L.card + max (step3Peak P.negation ctx.scratch.width) (2 + k.lay.car.width)) :=
  kW_mono (core_walk C ch fits h) (Nat.add_le_add_left (coreExtra_le _ _ _ _ _) _)

/-- An exact data transform at width at least two attains the full twiddle window.
Step 3 also attains its own window, so the upper bound is then exact. -/
theorem core_peak_exact_data (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate)
    (he : ch .dataCarry = .exact) (hw : 2 ≤ (ctx.data.grow 1).width) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    peak (scratchFor P.negation) (j5AqftTreeCoreRK P t k (j5Classifier rl) ch ctx h) true L =
      L.card + max (step3Peak P.negation ctx.scratch.width) (2 + k.lay.car.width) := by
  let k := j5Run σ p (layout x ctx)
  let w := lower P t σ p x ch ctx
  let pk := fun g => peak (scratchFor P.negation) g true L
  obtain ⟨w1, w2, _⟩ := steps125 C ch fits h
  have p2 : L.card + (2 + k.lay.car.width) ≤ pk (w (AqftPeak.step2Plan ctx) h.2.1) := by
    rw [← exact_data_peak C ch he hw h.2.1.1]
    exact (AF.Quotient.PQ5.sf_C2_N4e P.negation _ _ L).1
  have p3 : pk (w (AqftPeak.step3Plan ctx) h.2.2.1) = L.card + step3Peak P.negation ctx.scratch.width :=
    (step3_walk t C h.2.2.1).2
  refine le_antisymm (core_walk_le C ch fits h).2 ?_
  change L.card + max _ _ ≤ pk (.seq (w (AqftPeak.step1Plan ctx) h.1)
    (.seq (w (AqftPeak.step2Plan ctx) h.2.1) (.seq (w (AqftPeak.step3Plan ctx) h.2.2.1)
      (.seq (w (AqftPeak.step4Plan ctx) h.2.2.2.1)
        (w (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) h.2.2.2.2)))))
  unfold pk at p2 p3 ⊢
  unfold w at p2 p3 ⊢
  rw [peak_seq, w1.1, peak_seq, w2.1, peak_seq, p3, ← Nat.add_max_add_left]
  exact le_trans (max_le ((le_max_left _ _).trans (le_max_right _ _)) (p2.trans (le_max_left _ _)))
    (le_max_right _ _)

end Hybrid.J5Aqft.TreeKickWalk
