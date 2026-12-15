import ForShor.ShorVerification.Submission.ShaveJ5AqftTreeLabelGuard
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCells

/-! # The executable T-20jk guard certifies the actual resolved tree, including overrides -/

namespace Hybrid.J5Aqft.KickCert.TreeMenu

open Shor Shor.AF.KickLower ArithmeticAQFT TreeKickWalk
open Shor.AFSym.Driver (roleChoice)

private theorem reference_of_guard (d : FullRunDesign) (hd : t20jkReference d = true) :
    d = FullRunDesign.reference := by
  unfold t20jkReference at hd
  split at hd <;> first | rfl | contradiction

/-- Reflect all fields used by the printer, with no equality test on the tree submission. -/
structure CoveredFields (c : TreeCell) : Prop where
  shave : c.overflow = .shave
  measured : c.readout = .semiclassical
  scratch : c.comparator = .scratch
  primitive : c.primitive = .rossSelinger
  leaf : c.leaf = .uniform
  design : c.fullRun = FullRunDesign.reference
  negation : c.policy.policy.negation = .oneQubit
  driver : c.aqft = some { scratch := .directCT 40 }
  noCut : HybridApproxCT.canon c.approxCT = none

theorem covered_fields (c : TreeCell) (h : t20jkCovered c = true) : CoveredFields c := by
  simp only [t20jkCovered, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ho, hr⟩, hc⟩, hp⟩, hl⟩, hd⟩, hn⟩, ha⟩, hz⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, reference_of_guard _ hd, hn, ha, hz⟩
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

/-- The driver selected by `treeShaveDriverDoc`, with the omission branch unreachable here. -/
def resolvedDriver (c : TreeCell) : AqftDriver := (AqftDriver.canon c.aqft).getD {}

theorem covered_roles (c : TreeCell) (h : t20jkCovered c = true) :
    AqftDriver.canon c.aqft = some (resolvedDriver c) ∧
    roleChoice (resolvedDriver c) .work = .exact ∧
    roleChoice (resolvedDriver c) .dataCarry = .exact ∧
    roleChoice (resolvedDriver c) .scratch = .directCT 40 ∧
    ∀ s, KScopes.ofDecl false c.primitive c.leaf c.fullRun s = some .b2u := by
  have H := covered_fields c h
  unfold resolvedDriver
  rw [H.driver, H.primitive, H.leaf, H.design]
  exact ⟨rfl, rfl, rfl, rfl, fun s => by cases s <;> rfl⟩

theorem covered_eligible (c : TreeCell) (h : t20jkCovered c = true) :
    Eligible c (resolvedDriver c) .b2u := by
  have H := covered_fields c h
  obtain ⟨ha, _, _, _, hf⟩ := covered_roles c h
  refine ⟨H.shave, H.scratch, ?_, ?_, ha, ?_, (sameB2_iff _ _).mpr ⟨by decide, hf⟩⟩
  · rw [H.design]; rfl
  · rw [H.design]; rfl
  · rw [H.driver]; rfl

private theorem uniform_count (w : ℕ) (hw : 4 ≤ w) :
    8796 + (w - 3) + max 3 (2 + (w - 3)) = 8792 + 2 * w := by omega

/-- The measured peak for every tree cell admitted by the executable configuration guard. -/
theorem t20jk_covered_peak (c : TreeCell) (hc : t20jkCovered c = true)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    let P := c.policy.policy
    let t := c.policy.tree
    let m := Reference.m2048
    let L := scLive P t (scopes c) p inst m
    let g := j5AqftTreeSemiclassicalK P t (scopes c) p (roleChoice (resolvedDriver c)) inst m
      (sc_workspace P t c.policy.policy_admissible inst hN)
    g.after L = L ∧ g.peakQubitsFor P.negation L = 8792 + 2 * p.W := by
  have H := covered_eligible c hc
  have run := measured c.policy.policy c.policy.tree c.policy.policy_admissible inst hN (scopes c)
    .b2u p (resolvedDriver c) H.driver H.parameter H.constant hw
  have exactData := (covered_roles c hc).2.2.1
  refine ⟨run.2.1, (run.2.2.2.2 exactData).trans ?_⟩
  rw [(covered_fields c hc).negation]
  exact uniform_count p.W hw.1

/-- The printer's complete numeric test binds both Q fields to the actual circuit's total peak. -/
theorem t20jk_printed_peak (c : TreeCell) (eligible : Bool) (p : KParams) (q : ℕ) (labQ : Option ℕ)
    (h : t20jkPeakAllowed c eligible p.W q labQ = true)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let P := c.policy.policy
    let t := c.policy.tree
    let m := Reference.m2048
    let L := scLive P t (scopes c) p inst m
    let g := j5AqftTreeSemiclassicalK P t (scopes c) p (roleChoice (resolvedDriver c)) inst m
      (sc_workspace P t c.policy.policy_admissible inst hN)
    labQ = some q ∧ q = 8792 + 2 * p.W ∧ g.after L = L ∧ g.peakQubitsFor P.negation L = q := by
  simp only [t20jkPeakAllowed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hc⟩, hlo⟩, hhi⟩, hq⟩, hl⟩ := h
  obtain ⟨restore, peak⟩ := t20jk_covered_peak c hc inst hN p ⟨hlo, hhi⟩
  exact ⟨hl, hq, restore, peak.trans hq.symm⟩

end Hybrid.J5Aqft.KickCert.TreeMenu
