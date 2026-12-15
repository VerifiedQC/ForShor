import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardRound
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrectTree

/-!
# Tree J5 driver in kick form: Fourier-site walks (tree port of D4's role walk)

The driver replaces whole roles. Only a surviving exact QFT uses the kicked twiddle
window. Step 4 starts with one reserve bit still live, even for a nonexact scratch.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft.TreeKickWalk

open Shor Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF17p
open Shor.AF.Quotient.PQ5 (hmidT)

abbrev layout (x : ExtReg) (ctx : ArithmeticContext) : Shor.Reference.ReferenceShorLayout :=
  ⟨x, ctx.data, ctx.work, ctx.scratch, ctx.flag⟩

abbrev lower (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams) (x : ExtReg)
    (ch : Role → FourierChoice) (ctx : ArithmeticContext) :=
  j5LowerRKT P t (j5Run σ p (layout x ctx)) (j5Classifier (layout x ctx)) ⟨ofTreeShaved P t, ch⟩ ctx

/-- Exact sites use a kicked twiddle from width two. Other sites use their AF driver term. -/
def roleExtra (P : ShorLoweringPolicy) (t : ShorLoweringTree) (car n : ℕ) (choice : FourierChoice) : ℕ :=
  match choice with
  | .exact => if 2 ≤ n then 2 + car else 0
  | c => AqftPeak.roleTerm (ofTreeShavedFacts P t) n c

theorem roleExtra_approx (P : ShorLoweringPolicy) (t : ShorLoweringTree) (car n : ℕ) (choice : FourierChoice)
    (hne : choice ≠ .exact) : roleExtra P t car n choice ≤ 2 := by
  cases choice with
  | exact => exact (hne rfl).elim
  | classic | directCT => exact Nat.zero_le _
  | arithmeticCT => exact ReferenceAF.qftPeakOf_zeroWalk_le n

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {σ : KScopes} {p : KParams} {x : ExtReg} {ctx : ArithmeticContext}
  {f : Form} {L : Finset ℕ}

private theorem site_space (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (s : Site) :
    let r := siteRegister ctx s
    regQubitSet r.active ⊆ L ∧ _root_.Disjoint L (regQubitSet r.reserve) ∧
    _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (j5Run σ p (layout x ctx)).lay.car) ∧
    r.width < bigMstar ∧ (j5Classifier (layout x ctx)).qft r ≠ none := by
  dsimp only
  have hw : ∀ r : ExtReg, r.active = ctx.work.active ∨ r.active = (ctx.data.grow 1).active ∨
      r.active = ctx.scratch.active → (j5Classifier (layout x ctx)).qft r ≠ none := by
    intro r hr
    rcases hr with h | h | h <;> simp only [j5Classifier, h] <;> split_ifs <;> simp_all
  cases s with
  | step1 | step5 => exact ⟨C.mul.work_live, C.mul.work_res, C.carW, C.workW.2, hw _ (.inl rfl)⟩
  | step2Enter | step2Exit => exact ⟨C.mul.data_live, C.mul.data_res, C.carD, C.dataW, hw _ (.inr (.inl rfl))⟩
  | _ =>
    rw [sf_siteRegister_scratch _ _ rfl]
    exact ⟨C.mul.scratch_live, C.mul.scratch_res, C.carS, C.scrW.2, hw _ (.inr (.inr rfl))⟩

private theorem driver_walk (hP : P.Admissible) (ch : Role → FourierChoice) (s : Site)
    (fits : (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)) (d : Bool)
    (hr : regQubitSet (siteRegister ctx s).active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet (siteRegister ctx s).reserve)) :
    let g := (ch (siteRole s)).circuit (ofTreeShaved P t) (siteRegister ctx s) h
    after g d L = L ∧ peak (scratchFor P.negation) g d L =
      L.card + AqftPeak.roleTerm (ofTreeShavedFacts P t) (siteRegister ctx s).width (ch (siteRole s)) := by
  let A : ArithmeticPolicy := ⟨ofTreeShaved P t, ch⟩
  obtain ⟨good, a, b⟩ := AqftPeak.PFact.site' (A := A) (F := ofTreeShavedFacts P t) (ctx := ctx) s fits.2 hr hres d
  obtain ⟨ha, hb⟩ := AqftPeak.lower_walk_aqft A (ofTreeShavedFacts P t) ctx hP (.qft s) h d L good
  exact ⟨ha.trans a, hb.trans b⟩

/-- Every ordinary site in either direction, including both data-carry sites and the
three scratch sites after the release. The equality records an attained window. -/
theorem site_walk (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice) (s : Site)
    (hs : s ≠ .step4ComputeEnter) (fits : (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)) (d : Bool) :
    let g := lower P t σ p x ch ctx (.qft s) h
    after g d L = L ∧ peak (scratchFor P.negation) g d L = L.card +
      roleExtra P t (j5Run σ p (layout x ctx)).lay.car.width (siteRegister ctx s).width (ch (siteRole s)) := by
  obtain ⟨hr, hres, hcar, hw, hsome⟩ := site_space C s
  have rel : ∀ c g, scratchRelease ctx c s g = g := by
    intro c g
    cases s <;> first | rfl | exact (hs rfl).elim
  dsimp only [lower, j5LowerRKT]
  rw [rel]
  by_cases he : ch (siteRole s) = .exact
  · obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.mp hsome
    simp only [he, lowerGateK, hsc, roleExtra]
    obtain ⟨wf, a, b⟩ := qft_gen P t (ofTreeShaved P t) (hmidT P t) C.adm rfl C.adm
      (j5Run σ p (layout x ctx)) sc f (C.form sc) rfl C.nb3 C.fits _ h L hr hres C.cat_sub hcar hw
    cases d with
    | true => exact ⟨a, b⟩
    | false =>
      obtain ⟨ab, pb⟩ := backward_of_forward (anc := scratchFor P.negation) wf a
      exact ⟨ab, pb.trans b⟩
  · have hd := driver_walk C.adm ch s fits h d hr hres
    cases hc : ch (siteRole s) <;> rw [hc] at hd <;> first | exact hd | exact (he hc).elim

/-- On entry to Step 4 an exact kicked scratch QFT consumes the pre-live bit itself.
For a driver site `scratchRelease` consumes it before the chosen circuit runs. -/
theorem scratch_entry (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (fits : (ch .scratch).Fits (ofTreeShaved P t) (siteRegister ctx .step4ComputeEnter))
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx .step4ComputeEnter)) :
    kW P.negation (lower P t σ p x ch ctx (.qft .step4ComputeEnter) h) (L ∪ allocBits ctx.scratch 1) L
      (L.card + max 1 (roleExtra P t (j5Run σ p (layout x ctx)).lay.car.width ctx.scratch.width (ch .scratch))) := by
  obtain ⟨hr, hres, hcar, hw, hsome⟩ := site_space C .step4ComputeEnter
  have hreg := sf_siteRegister_scratch ctx .step4ComputeEnter rfl
  have h2 : 2 ≤ (siteRegister ctx .step4ComputeEnter).width := by rw [hreg]; exact C.scrW.1
  simp only [lower, j5LowerRKT, siteRole]
  by_cases he : ch .scratch = .exact
  · obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.mp hsome
    have heq := qftPre_gen P t (ofTreeShaved P t) (hmidT P t) C.adm rfl C.adm
      (j5Run σ p (layout x ctx)) sc f (C.form sc) rfl C.nb3 C.fits _ h L h2 hr hres C.cat_sub hcar hw
    have ha : allocBits (siteRegister ctx .step4ComputeEnter) 1 = allocBits ctx.scratch 1 := by rw [hreg]
    rw [ha] at heq
    have hs : 2 ≤ ctx.scratch.width := C.scrW.1
    simp only [he, scratchRelease, lowerGateK, hsc, roleExtra, ite_eq_left hs]
    exact kW_mono heq (Nat.add_le_add_left (le_max_right _ _) _)
  · obtain ⟨a, b⟩ := sf_r_release P ctx L C.mul
    have hd := driver_walk C.adm ch .step4ComputeEnter fits h true hr hres
    have hz : kW P.negation (.zeroDealloc ctx.scratch 1) (L ∪ allocBits ctx.scratch 1) L (L.card + 1) :=
      ⟨a, b.le⟩
    have ht := kW_seq hz (show kW P.negation ((ch .scratch).circuit (ofTreeShaved P t)
      (siteRegister ctx .step4ComputeEnter) h) L L
      (L.card + AqftPeak.roleTerm (ofTreeShavedFacts P t) ctx.scratch.width (ch .scratch)) from ⟨hd.1, hd.2.le⟩)
    rw [Nat.add_max_add_left] at ht
    cases hc : ch .scratch <;> rw [hc] at ht <;> first | exact ht | exact (he hc).elim

/-- Extra qubits over the live set, including the resident catalyst in the live set.
The macro sites and Step 3 remain, irrespective of the driver's choices. -/
def coreExtra (P : ShorLoweringPolicy) (t : ShorLoweringTree) (car : ℕ) (ch : Role → FourierChoice) (ctx : ArithmeticContext) : ℕ :=
  let term := fun r => roleExtra P t car (roleWidth ctx r) (ch r)
  max (step3Peak P.negation ctx.scratch.width) (max car (max (term .work) (max (term .dataCarry) (term .scratch))))

theorem coreExtra_le (P : ShorLoweringPolicy) (t : ShorLoweringTree) (car : ℕ) (ch : Role → FourierChoice) (ctx : ArithmeticContext) :
    coreExtra P t car ch ctx ≤ max (step3Peak P.negation ctx.scratch.width) (2 + car) := by
  have h (r : Role) : roleExtra P t car (roleWidth ctx r) (ch r) ≤ 2 + car := by
    by_cases he : ch r = .exact
    · rw [he, roleExtra]; split <;> omega
    · exact (roleExtra_approx _ _ _ _ _ he).trans (Nat.le_add_right _ _)
  exact max_le_max le_rfl (max_le (Nat.le_add_left _ _) (max_le (h _) (max_le (h _) (h _))))

theorem coreExtra_all_approx (P : ShorLoweringPolicy) (t : ShorLoweringTree) (car : ℕ) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hne : ∀ r, ch r ≠ .exact) :
    coreExtra P t car ch ctx = max (step3Peak P.negation ctx.scratch.width) car := by
  have h (r : Role) := roleExtra_approx P t car (roleWidth ctx r) _ (hne r)
  have hw := h .work
  have hd := h .dataCarry
  have hs := h .scratch
  unfold coreExtra step3Peak
  dsimp only
  omega

/-- In particular the data-carry QFT survives even when both other roles are approximated. -/
theorem exact_data_peak (C : J5Ctx P σ p (layout x ctx) f ctx.ctrl L) (ch : Role → FourierChoice)
    (he : ch .dataCarry = .exact) (hw : 2 ≤ (ctx.data.grow 1).width)
    (h : (ofTreeShaved P t).QFTReserveOK (siteRegister ctx .step2Enter)) :
    peak (scratchFor P.negation) (lower P t σ p x ch ctx (.qft .step2Enter) h) true L =
      L.card + (2 + (j5Run σ p (layout x ctx)).lay.car.width) := by
  have fits : (ch (siteRole .step2Enter)).Fits (ofTreeShaved P t) (siteRegister ctx .step2Enter) := by
    rw [siteRole, he]
    exact ⟨trivial, trivial⟩
  rw [(site_walk C ch .step2Enter (by decide) fits h true).2, siteRole, he, roleExtra,
    siteRegister_width, siteRole, roleWidth, ite_eq_left hw]

end Hybrid.J5Aqft.TreeKickWalk
