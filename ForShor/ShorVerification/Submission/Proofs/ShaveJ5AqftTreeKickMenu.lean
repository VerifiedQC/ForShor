import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickEligible
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRunPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTree
import ForShor.ShorVerification.Submission.OptIn

/-! # Unbanded tree J5 driver with one B2 form: menu conditions to run estimates and peaks -/

namespace Hybrid.J5Aqft.KickCert.TreeMenu

open Shor Shor.QubitCount ArithmeticAQFT PhaseProductLowerer TreeKickWalk TreePilot
open Shor.AF.KickLower Shor.AF.KickForm Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF17p
open Shor.AFSym.Driver (roleChoice toFourier)

/-- Compare the full map, including the B2r threshold and the absence of a kick. -/
def sameB2 (σ : KScopes) (f : Form) : Bool :=
  decide (f ≠ .b3) && KScope.all.all fun s => decide (σ s = some f)

theorem sameB2_iff (σ : KScopes) (f : Form) :
    sameB2 σ f = true ↔ f ≠ .b3 ∧ ∀ s, σ s = some f := by
  simp only [sameB2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hf, he⟩
    exact ⟨hf, fun s => he s (by cases s <;> simp [KScope.all])⟩
  · rintro ⟨hf, he⟩
    exact ⟨hf, fun s _ => he s⟩

/-- The actual menu tests only the approximated roles of the canonical driver. -/
theorem parameters {raw : Option AqftDriver} {a : AqftDriver} (ha : AqftDriver.canon raw = some a)
    (hp : OptIn.aqftParameter raw = true) (r : Role) : (roleChoice a r).ParameterOK := by
  unfold OptIn.aqftParameter OptIn.aqftRoles at hp
  rw [ha] at hp
  have choice (name : String) (c : AqftChoice) (hm : (name, c) ∈ a.roles) : (toFourier c).ParameterOK := by
    by_cases he : c.isExact = true
    · cases c <;> simp_all [AqftChoice.isExact, toFourier, FourierChoice.ParameterOK]
    have h : c.parameterOK = true := List.all_eq_true.mp hp (name, c)
      (List.mem_filter.mpr ⟨hm, by simpa using he⟩)
    cases c <;> simp_all [AqftChoice.parameterOK, toFourier, FourierChoice.ParameterOK, PositiveParameter] <;> omega
  cases r with
  | work => exact choice "work" a.work (by simp [AqftDriver.roles])
  | dataCarry => exact choice "dataCarry" a.dataCarry (by simp [AqftDriver.roles])
  | scratch => exact choice "scratch" a.scratch (by simp [AqftDriver.roles])

local notation "lvl" => Shor.Reference.m2048

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
  (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)

/-! The correctness API takes a total configuration. The peak API uses the real control at
each round and only asks for coherent workspaces on the active exponent. -/

theorem sc_context (j : ℕ) :
    let b := scBoard P t hP inst lvl (size2048 inst hN)
    configContext (b.cfg (regSize b.rl.x.active - 1 - j) b.first) = scContext P t inst lvl j := by
  intro b
  change Shor.IR.HRSHybrid.refContextL (ofTreeShaved P t) inst lvl
    (inst.a ^ (2 ^ (regSize b.rl.x.active - 1 - j)) % inst.N) (b.control b.first) = _
  rw [b.control_eq b.mem]
  rfl

theorem co_context (e q : ℕ) (hq : q ∈ (coLayout P t inst lvl).x.active.qubits) :
    let b := coBoard P t hP inst lvl (size2048 inst hN)
    configContext (b.cfg e q) = coContext P t inst lvl e q := by
  intro b
  change coContext P t inst lvl e (b.control q) = _
  rw [b.control_eq hq]

include hP hN in
theorem sc_workspace : scWorkspace P t inst lvl := by
  intro j
  rw [← sc_context P t hP inst hN j]
  exact Board.workspace _ _ _

include hP hN in
theorem co_workspace : coWorkspace P t inst lvl := by
  intro e q hq
  rw [← co_context P t hP inst hN e q hq]
  exact Board.workspace _ _ _

include hP hN in
theorem iqft_workspace : coQftWorkspace P t inst lvl :=
  (coBoard P t hP inst lvl (size2048 inst hN)).ws.2.2.2

include hP hN in
theorem sc_fits (ch : Role → FourierChoice) (hc : ∀ r, (ch r).ParameterOK) (j : ℕ) (s : Site) :
    (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (scContext P t inst lvl j) s) := by
  rw [← sc_context P t hP inst hN j]
  exact Board.fits _ ch hc _ _ s

include hP hN in
theorem co_fits (ch : Role → FourierChoice) (hc : ∀ r, (ch r).ParameterOK) (e q : ℕ)
    (hq : q ∈ (coLayout P t inst lvl).x.active.qubits) (s : Site) :
    (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (coContext P t inst lvl e q) s) := by
  rw [← co_context P t hP inst hN e q hq]
  exact Board.fits _ ch hc _ _ s

variable (σ : KScopes) (f : Form) (p : KParams) (a : AqftDriver)

/-- Error of the measured loop on the initialized attached ket, and the peak of the full
measured circuit including preparation. Only exact data carry supplies the equality below. -/
def Measured : Prop :=
  let ch := roleChoice a
  let L := scLive P t σ p inst lvl
  let g := j5AqftTreeSemiclassicalK P t σ p ch inst lvl (sc_workspace P t hP inst hN)
  let base := 8796 + catW f p.W
  let S := step3Peak P.negation 4398
  let R := carW f p.W
  let Q := g.peakQubitsFor P.negation L
  (scBoard P t hP inst lvl (size2048 inst hN)).Measured σ p ch ∧
    g.after L = L ∧ Q ≤ base + max S (2 + R) ∧
    ((∀ r, ch r ≠ .exact) → Q ≤ base + max S R) ∧
    (ch .dataCarry = .exact → Q = base + max S (2 + R))

/-- Error of the coherent multiplier chain on the attached valid span. The full walk also
includes preparation and the kicked exponent IQFT, which attains the lower bound. -/
def Coherent : Prop :=
  let ch := roleChoice a
  let L := coLive P t σ p inst lvl
  let g := j5AqftTreeCoherentK P t σ p ch inst lvl (iqft_workspace P t hP inst hN) (co_workspace P t hP inst hN)
  let X := Shor.Reference.referenceXWidth inst
  let base := X + 8795 + catW f p.W
  let S := step3Peak P.negation 4398
  let R := carW f p.W
  let Q := g.peakQubitsFor P.negation L
  (coBoard P t hP inst lvl (size2048 inst hN)).Coherent σ p ch ∧
    (X = 4095 ∨ X = 4096) ∧ after g true L = L ∧
    base + (2 + R) ≤ Q ∧ Q ≤ base + max S (2 + R) ∧
    (ch .dataCarry = .exact → Q = base + max S (2 + R)) ∧
    (P.negation = .oneQubit → Q = base + (2 + R))

variable {raw : Option AqftDriver} (ha : AqftDriver.canon raw = some a)
  (hp : OptIn.aqftParameter raw = true) (hs : sameB2 σ f = true) (hw : 4 ≤ p.W ∧ p.W ≤ 64)

include ha hp hs hw

theorem measured : Measured P t hP inst hN σ f p a := by
  obtain ⟨hf, hσ⟩ := (sameB2_iff σ f).mp hs
  have hc := parameters ha hp
  have fits := sc_fits P t hP inst hN (roleChoice a) hc
  obtain ⟨hmul, ht, hcar, hd, hwork, hscr, hcard, _, _⟩ := setupSC_proofTq t P hP σ p hw.1 hw.2 inst hN
  let rl := scLayout P t inst lvl
  let L := scLive P t σ p inst lvl
  have C : J5Ctx P σ p rl f (scControl P t inst lvl) L :=
    J5Ctx.mk' hP hσ hf hw.1 hmul ht Finset.subset_union_right hcar hd hwork hscr
  obtain ⟨_, _, hcatW, hcarW⟩ := j5Run_lay σ p rl f hσ hf hw.1 .gadget
  have live : L.card = 8796 + catW f p.W := hcard.trans (congrArg (8796 + ·) hcatW)
  have width : rl.scratch.width = 4398 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width (ofTreeShaved P t) inst lvl).trans
      (reference_widths_2048 hN).2.2.1
  unfold Measured
  dsimp only
  refine ⟨Board.measured _ _ _ _ hP hw hc, ?_⟩
  rw [← live, ← width, ← hcarW]
  exact j5AqftTreeK_semiclassical_peak (roleChoice a) (sc_workspace P t hP inst hN) fits C

theorem coherent : Coherent P t hP inst hN σ f p a := by
  obtain ⟨hf, hσ⟩ := (sameB2_iff σ f).mp hs
  have hc := parameters ha hp
  let rl := coLayout P t inst lvl
  let L := coLive P t σ p inst lvl
  let k := j5TreeCoherentRun P t σ p inst lvl
  have fits := co_fits P t hP inst hN (roleChoice a) hc
  obtain ⟨hmul, ht, hcar, hd, hwork, hscr, hx, hr, hxw, _, hcard⟩ :=
    setupCoh_proofTq t P hP σ p hw.1 hw.2 inst hN
  have apart : _root_.Disjoint (L ∪ regQubitSet (rl.data.grow 1).reserve ∪ regQubitSet rl.work.reserve ∪
      regQubitSet rl.scratch.reserve) (regQubitSet k.lay.car) := by
    refine Finset.disjoint_of_subset_left ?_ hcar
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hq with hq | hq
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    · exact Finset.mem_union_right _ hq
  have xcar : _root_.Disjoint (regQubitSet rl.x.reserve) (regQubitSet k.lay.car) := by
    refine Finset.disjoint_of_subset_left ?_ hcar
    intro q hq
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have C : ∀ q ∈ rl.x.active.qubits, J5Ctx P σ p rl f q L := fun q hq =>
    J5Ctx.mk' hP hσ hf hw.1 (hmul q hq) ht Finset.subset_union_right apart hd hwork hscr
  obtain ⟨_, _, hcatW, hcarW⟩ := j5Run_lay σ p rl f hσ hf hw.1 .gadget
  have live : L.card = Shor.Reference.referenceXWidth inst + 8795 + catW f p.W :=
    hcard.trans (congrArg (Shor.Reference.referenceXWidth inst + 8795 + ·) hcatW)
  have width : rl.scratch.width = 4398 :=
    (ReferenceAF.scratch_width (ofTreeShaved P t) inst lvl).trans (reference_widths_2048 hN).2.2.1
  have hq := iqft_workspace P t hP inst hN
  have ws := co_workspace P t hP inst hN
  obtain ⟨up, lo, eq⟩ := coherent_walk (roleChoice a) hq ws fits C hx hr xcar hxw
  unfold Coherent
  dsimp only
  refine ⟨Board.coherent _ _ _ _ hP hw hc, (reference_widths_2048 hN).2.2.2, up.1, ?_⟩
  rw [← live, ← width, ← hcarW]
  exact ⟨lo, up.2, eq, coherent_peak_oneQubit (roleChoice a) hq ws fits C hx hr xcar hxw⟩

end Hybrid.J5Aqft.KickCert.TreeMenu
