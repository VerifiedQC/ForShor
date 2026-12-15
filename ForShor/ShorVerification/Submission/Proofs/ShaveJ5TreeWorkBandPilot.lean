import ForShor.ShorVerification.Submission.Proofs.ShaveJ5TreeWorkBand
import ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel

/-! # Guarded work-35 / scratch-40 measured tree fixture. No printer or pricing changes. -/

namespace Hybrid.J5Aqft.KickCert.TreeWorkBand

open Shor Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.SF16 TreePilot TreeKickWalk
open Shor.Model (inst2048 inst2048_is2048Bit)

def workDesign : FullRunDesign :=
  { work := some ⟨.rossSelinger, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩ }

/-- One precise family and allowance. In particular there can be no scratch band or other override. -/
def workOnly : FullRunDesign → Bool
  | ⟨.reference, none, some ⟨.rossSelinger, .approximate ⟨25, 5, _, _, _⟩⟩, none, none, none, none,
      none, none, none, none, none, none, none, none, none⟩ => true
  | _ => false

/-- A sufficient applicability check on resolved menu values, the entire cut list and the
supplied gradient. It neither resolves the cuts nor asserts a price or a serialized-IR identity. -/
def covered (c : TreeCell) (resolved : BandMerge.Cuts) (p : KParams) : Bool :=
  c.overflow == .shave && c.readout == .semiclassical && c.comparator == .scratch &&
    c.primitive == .rossSelinger && c.leaf == .uniform && workOnly c.fullRun &&
    (HybridApproxCT.canon c.approxCT).isNone && decide (c.policy.policy.negation = .oneQubit) &&
    decide (c.aqft = some driver) && TreeMenu.sameB2 (TreeMenu.scopes c) .b2u &&
    decide (resolved = cuts) && p.W == 47 && p.g == 0

theorem fields (c : TreeCell) (resolved : BandMerge.Cuts) (p : KParams) (h : covered c resolved p = true) :
    c.overflow = .shave ∧ c.readout = .semiclassical ∧ c.comparator = .scratch ∧
    c.primitive = .rossSelinger ∧ c.leaf = .uniform ∧ c.fullRun = workDesign ∧
    HybridApproxCT.canon c.approxCT = none ∧ c.policy.policy.negation = .oneQubit ∧
    c.aqft = some driver ∧ TreeMenu.sameB2 (TreeMenu.scopes c) .b2u = true ∧
    resolved = cuts ∧ p = gradient := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hr⟩, hc⟩, hp⟩, hl⟩, hd⟩, hz⟩, hn⟩, ha⟩, hs⟩, hcut⟩, hw⟩, hg⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hz, hn, ha, hs, hcut, ?_⟩
  · generalize c.overflow = v at ho ⊢
    cases v <;> first | rfl | contradiction
  · generalize c.readout = v at hr ⊢
    cases v <;> first | rfl | contradiction
  · generalize c.comparator = v at hc ⊢
    cases v <;> first | rfl | contradiction
  · generalize c.primitive = v at hp ⊢
    cases v <;> first | rfl | contradiction
  · generalize c.leaf = v at hl ⊢
    cases v <;> first | rfl | contradiction
  · generalize c.fullRun = d at hd ⊢
    unfold workOnly at hd
    split at hd <;> first | rfl | contradiction
  · cases p
    simp only [beq_iff_eq] at hw hg
    exact congrArg₂ KParams.mk hw hg

local notation "lvl" => Shor.Reference.m2048

def board (c : TreeCell) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :=
  scBoard c.policy.policy c.policy.tree c.policy.policy_admissible inst lvl (size2048 inst hN)

/-- Both reference schedule lengths are allowed. The two work calls per multiplication
are paid for once, via `work35`, inside the factor two in `Estimate`. -/
theorem guarded (c : TreeCell) (resolved : BandMerge.Cuts) (p : KParams) (h : covered c resolved p = true)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let b := board c inst hN
    let σ := TreeMenu.scopes c
    let L := scLive c.policy.policy c.policy.tree σ p inst lvl
    let g := run b σ p .gadget
    resolved = cuts ∧ p = gradient ∧
      (rounds b = 4095 ∨ rounds b = 4096) ∧ g.measureCount = rounds b ∧ ‖input b σ p‖ = 1 ∧
      Estimate b σ p ∧ g.after L = L ∧ g.peakQubitsFor c.policy.policy.negation L = 8886 := by
  obtain ⟨_, _, _, _, _, _, _, hn, _, hs, hcut, rfl⟩ := fields c resolved p h
  let P := c.policy.policy
  let t := c.policy.tree
  let b := board c inst hN
  let σ := TreeMenu.scopes c
  have hp : 4 ≤ gradient.W ∧ gradient.W ≤ 64 := by decide
  obtain ⟨_, hw, _, hx⟩ := reference_widths_2048 hN
  have work : b.rl.work.width = 2347 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (ofTreeShaved P t) inst lvl).trans hw
  have width : rounds b = Shor.Reference.referenceXWidth inst :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_x_width (ofTreeShaved P t) inst lvl
  have hr : rounds b = 4095 ∨ rounds b = 4096 := width.symm ▸ hx
  have base := TreeMenu.measured P t c.policy.policy_admissible inst hN σ .b2u gradient combined
    (raw := some combined) rfl rfl hs hp
  have unit : ‖input b σ gradient‖ = 1 :=
    sf_n3_runState_norm_oneTq t (qs := Model.qs) P σ gradient hp inst lvl (size2048 inst hN)
  refine ⟨hcut, rfl, hr, count b σ gradient .gadget, unit,
    estimate b σ gradient hp work.le (by omega) base.1, ?_⟩
  rw [show run b σ gradient .gadget = _ from
    run_eq P t c.policy.policy_admissible inst hN σ gradient]
  refine ⟨base.2.1, (base.2.2.2.2 rfl).trans ?_⟩
  change 8796 + (47 - 3) + max (step3Peak c.policy.policy.negation 4398) (2 + (47 - 3)) = 8886
  rw [hn]
  rfl

/-- The original B20fit tree declaration, tied to `TreeBandCells.mixedCell .shave` by the check. -/
def fixture : TreeCell :=
  { overflow := .shave, readout := .semiclassical, leaf := .uniform, comparator := .scratch,
    aqft := some driver, fullRun := workDesign }

theorem applies : covered fixture cuts gradient = true := rfl

/-- The benchmark instance has 4095 rounds. The gradient is supplied; the ledger below is
the actual tree RKB measurement circuit in ledger mode, not a printed site count. -/
theorem work35_scratch40 :
    let b := board fixture inst2048 inst2048_is2048Bit
    let σ := TreeMenu.scopes fixture
    let L := scLive fixture.policy.policy fixture.policy.tree σ gradient inst2048 lvl
    let g := run b σ gradient .gadget
    g.measureCount = 4095 ∧ ‖input b σ gradient‖ = 1 ∧
      distance b σ gradient ≤ 2 * (epsOf gradient (ledgerUnitsM (run b σ gradient .ledger)) +
        (4095 : ℝ) * ((4 * ctBound 4398 40 : ℚ) + stepErr 1600 (Shor.Reference.referencePrecision lvl)) +
        ((1 / 4000 : ℚ) : ℝ)) ∧ g.after L = L ∧ g.peakQubitsFor .oneQubit L = 8886 := by
  let b := board fixture inst2048 inst2048_is2048Bit
  let F := ofTreeShaved fixture.policy.policy fixture.policy.tree
  have hx : Shor.Reference.referenceXWidth inst2048 = 4095 := by decide +kernel
  have hr : rounds b = 4095 := (PhaseProductLowerer.Reference.allocateReferenceLayout_x_width F inst2048 lvl).trans hx
  have hs : b.rl.scratch.width = 4398 :=
    (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width F inst2048 lvl).trans
      (reference_widths_2048 inst2048_is2048Bit).2.2.1
  obtain ⟨_, _, _, countEq, unit, err, restore, peak⟩ := guarded fixture cuts gradient applies inst2048 inst2048_is2048Bit
  refine ⟨countEq.trans hr, unit, ?_, restore, peak⟩
  unfold Estimate at err
  rw [hr, hs] at err
  exact err

end Hybrid.J5Aqft.KickCert.TreeWorkBand
