import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickRoles
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2S

/-!
# Width-parametric walk of the mixed J5 driver multiplication

Use the policy kick board's `J5Ctx` and actual `lowerGateK` walks for the atoms.
Approximation choices affect only the tagged sites, not the kick scope map.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft.KickWalk

open Shor Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF17p
open Shor.AF.Quotient.PQ5 (sf_LW sf_C2_N4d sf8_Hreg_LW sf8_macro_c sf8_macro_u)

private theorem chain {m : NegationMethod} {a b : LowGate} {L M N : Finset ℕ} {B : ℕ}
    (ha : kW m a L M B) (hb : kW m b M N B) : kW m (.seq a b) L N B :=
  kW_mono (kW_seq ha hb) (max_le le_rfl le_rfl)

private theorem reverse_chain {m : NegationMethod} {a b : LowGate} {L : Finset ℕ} {B : ℕ}
    (hb : kW m (.adj b) L L B) (ha : kW m (.adj a) L L B) : kW m (.adj (.seq a b)) L L B :=
  chain hb ha

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {x : ExtReg} {ctx : ArithmeticContext}
  {f : Form} {L : Finset ℕ}

private theorem atom_bound {g : LowGate} {e car : ℕ} (ch : Role → FourierChoice)
    (h : sf_LW P.negation g L e) (he : e ≤ car) : kW P.negation g L L (L.card + coreExtra P car ch ctx) :=
  kW_mono (kW_of_LW h) (Nat.add_le_add_left (he.trans ((le_max_left _ _).trans (le_max_right _ _))) _)

private theorem site_bound (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (s : Site) (hs : s ≠ .step4ComputeEnter)
    (fit : (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).QFTReserveOK (siteRegister ctx s)) (d : Bool) :
    let g := lower P σ p x ch ctx (.qft s) h
    kW P.negation (if d then g else .adj g) L L (L.card + coreExtra P (j5Run σ p (layout x ctx)).lay.car.width ch ctx) := by
  obtain ⟨a, b⟩ := site_walk C ch s hs fit h d
  have hle : roleExtra P (j5Run σ p (layout x ctx)).lay.car.width (siteRegister ctx s).width (ch (siteRole s)) ≤
      coreExtra P (j5Run σ p (layout x ctx)).lay.car.width ch ctx := by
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
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    let w := lower P σ p x ch ctx
    let B := L.card + coreExtra P (j5Run σ p (layout x ctx)).lay.car.width ch ctx
    kW P.negation (w (AqftPeak.step1Plan ctx) h.1) L L B ∧
    kW P.negation (w (AqftPeak.step2Plan ctx) h.2.1) L L B ∧
    kW P.negation (w (AqftPeak.step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) h.2.2.2.2) L L B := by
  let k := j5Run σ p (layout x ctx)
  let cls := j5Classifier (layout x ctx)
  have hc : ∀ c, some ctx.ctrl = some c → c ∈ L := fun c e => by cases e; exact C.mul.ctrl_mem
  have hh := sf8_Hreg_LW P .bands (ofPolicyShaved P) k 1 cls P.negation ctx.work.active L C.mul.work_live h.1.1
  have h1 := rd_site site_proof C (some ctx.ctrl) _ ctx.data.active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.1.2.1 C.mul.data_active_live C.mul.work_live hc ⟨C.dataActW, C.workW.2⟩
  have h2 := rd_site site_proof C none _ ctx.work.active (ctx.data.grow 1).active _ (sf8_macro_u _ _ _ _)
    h.2.1.2.1 C.mul.work_live C.mul.data_live (fun _ e => by cases e) ⟨C.workW.2, C.dataW⟩
  have h5 := rd_site site_proof C (some ctx.ctrl) _ (ctx.data.grow 1).active ctx.work.active _ (sf8_macro_c _ _ _ _ _)
    h.2.2.2.2.2.1 C.mul.data_live C.mul.work_live hc ⟨C.dataW, C.workW.2⟩
  have q1 := site_bound C ch .step1 (by decide) (fits _) h.1.2.2 false
  have q2 := site_bound C ch .step2Enter (by decide) (fits _) h.2.1.1 true
  have q2' := site_bound C ch .step2Exit (by decide) (fits _) h.2.1.2.2 false
  have q5 := site_bound C ch .step5 (by decide) (fits _) h.2.2.2.2.2.2 true
  refine ⟨?_, ?_, ?_⟩
  · exact chain (atom_bound (ctx := ctx) ch hh (Nat.zero_le k.lay.car.width))
      (chain (atom_bound ch h1 le_rfl) q1)
  · exact chain q2 (chain (atom_bound ch h2 le_rfl) q2')
  · have q5' : kW P.negation (.adj (.adj (lower P σ p x ch ctx (.qft .step5) h.2.2.2.2.2.2))) L L
        (L.card + coreExtra P k.lay.car.width ch ctx) := q5
    exact reverse_chain (reverse_chain q5' (atom_bound ch (sf_C2_N4d h5) le_rfl))
      (atom_bound ch (sf_C2_N4d hh) (Nat.zero_le _))

private theorem step4_walk (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).GateWorkspaceOK ((AqftPeak.step4Plan ctx).erase ctx)) :
    kW P.negation (lower P σ p x ch ctx (AqftPeak.step4Plan ctx) h) (L ∪ allocBits ctx.scratch 1) L
      (L.card + coreExtra P (j5Run σ p (layout x ctx)).lay.car.width ch ctx) := by
  let k := j5Run σ p (layout x ctx)
  let cls := j5Classifier (layout x ctx)
  let B := L.card + coreExtra P k.lay.car.width ch ctx
  have hstep : step3Peak P.negation ctx.scratch.width ≤ coreExtra P k.lay.car.width ch ctx := le_max_left _ _
  have hentry := scratch_entry C ch (fits .step4ComputeEnter) h.1.1
  have hcap : max 1 (roleExtra P k.lay.car.width ctx.scratch.width (ch .scratch)) ≤
      coreExtra P k.lay.car.width ch ctx := by
    apply max_le
    · exact (Nat.le_add_right 1 _).trans hstep
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have qe := kW_mono hentry (Nat.add_le_add_left hcap L.card)
  have qx := site_bound C ch .step4ComputeExit (by decide) (fits _) h.1.2.2 false
  have qu := site_bound C ch .step4UncomputeExit (by decide) (fits _) h.2.2.2.2.1 false
  have qv : kW P.negation (.adj (.adj (lower P σ p x ch ctx (.qft .step4UncomputeEnter) h.2.2.2.2.2.2))) L L B :=
    site_bound C ch .step4UncomputeEnter (by decide) (fits _) h.2.2.2.2.2.2 true
  have prod := rd_site site_proof C none _ ctx.work.active ctx.scratch.active _ (sf8_macro_u _ _ _ _)
    h.1.2.1 C.mul.work_live C.mul.scratch_live (fun _ e => by cases e) ⟨C.workW.2, C.scrW.2⟩
  have mul := chain qe (chain (atom_bound ch prod le_rfl) qx)
  have unmul := reverse_chain (reverse_chain qv (atom_bound ch (sf_C2_N4d prod) le_rfl)) qu
  let diff := cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow
  let D := lowerGateK P .bands (ofPolicyShaved P) k 1 cls diff h.2.1
  have hd := AF.LaneK.diff_proof P C.adm .bands k 1 cls (ctx.data.grow 1) ctx.work ctx.scratch
    ctx.hstep4.data_can_grow L C.mul.data_live C.mul.scratch_live C.mul.data_res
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
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    kW P.negation (j5AqftCoreRK P k (j5Classifier rl) ch ctx h) L L
      (L.card + coreExtra P k.lay.car.width ch ctx) := by
  let k := j5Run σ p (layout x ctx)
  obtain ⟨w1, w2, w5⟩ := steps125 C ch fits h
  have w4 := step4_walk C ch fits h.2.2.2.1
  obtain ⟨a3, p3⟩ := AF.LaneK.step3_proof P C.adm .bands k 1 (j5Classifier (layout x ctx)) ctx.N
    ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L ctx.hstep4 C.mul h.2.2.1
  have w3 : kW P.negation (lower P σ p x ch ctx (AqftPeak.step3Plan ctx) h.2.2.1) L
      (L ∪ allocBits ctx.scratch 1) (L.card + coreExtra P k.lay.car.width ch ctx) :=
    ⟨a3, p3.le.trans (Nat.add_le_add_left (le_max_left _ _) _)⟩
  exact chain w1 (chain w2 (chain w3 (chain w4 w5)))

/-- The mixed core is no higher than the all-kicked walk, without a numerical layout. -/
theorem core_walk_le (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    kW P.negation (j5AqftCoreRK P k (j5Classifier rl) ch ctx h) L L
      (L.card + max (step3Peak P.negation ctx.scratch.width) (2 + k.lay.car.width)) :=
  kW_mono (core_walk C ch fits h) (Nat.add_le_add_left (coreExtra_le _ _ _ _) _)

/-- An exact data transform at width at least two attains the full twiddle window.
Step 3 also attains its own window, so the upper bound is then exact. -/
theorem core_peak_exact_data (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister ctx s))
    (h : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
    (he : ch .dataCarry = .exact) (hw : 2 ≤ (ctx.data.grow 1).width) :
    let rl := layout x ctx
    let k := j5Run σ p rl
    peak (scratchFor P.negation) (j5AqftCoreRK P k (j5Classifier rl) ch ctx h) true L =
      L.card + max (step3Peak P.negation ctx.scratch.width) (2 + k.lay.car.width) := by
  let k := j5Run σ p (layout x ctx)
  let w := lower P σ p x ch ctx
  let pk := fun g => peak (scratchFor P.negation) g true L
  obtain ⟨w1, w2, _⟩ := steps125 C ch fits h
  have p2 : L.card + (2 + k.lay.car.width) ≤ pk (w (AqftPeak.step2Plan ctx) h.2.1) := by
    rw [← exact_data_peak C ch he hw h.2.1.1]
    exact (AF.Quotient.PQ5.sf_C2_N4e P.negation _ _ L).1
  have p3 : pk (w (AqftPeak.step3Plan ctx) h.2.2.1) = L.card + step3Peak P.negation ctx.scratch.width :=
    (AF.LaneK.step3_proof P C.adm .bands k 1 (j5Classifier (layout x ctx)) ctx.N
      ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L ctx.hstep4 C.mul h.2.2.1).2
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

end Hybrid.J5Aqft.KickWalk
