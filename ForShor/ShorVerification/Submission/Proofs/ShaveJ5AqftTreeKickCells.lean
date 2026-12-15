import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickMenu
import ForShor.ShorVerification.Submission.TreePolicyMainShared

/-! # Applying the tree driver estimates to resolved menu values -/

namespace Hybrid.J5Aqft.KickCert.TreeMenu

open Shor Shor.AF.KickLower Shor.AF.KickForm Shor.AF.KickCert

/-- Use the full-board scopes, not the standalone product's form. -/
def scopes (c : TreeCell) := KScopes.ofDecl false c.primitive c.leaf c.fullRun

/-- Applicability to a menu cell already admitted by the submission rules. In particular,
the unbanded tree kick core does not describe a separate approximate-family rewrite. -/
structure Eligible (c : TreeCell) (a : AqftDriver) (f : Form) : Prop where
  shave : c.overflow = .shave
  scratch : c.comparator = .scratch
  reference : c.fullRun.multiplier = .reference
  unbanded : ShaveRule.approxFamilies c.fullRun = []
  driver : AqftDriver.canon c.aqft = some a
  parameter : OptIn.aqftParameter c.aqft = true
  constant : sameB2 (scopes c) f = true

/-- Readout-specific estimate and peak. Admissibility comes from the tree submission. -/
theorem cell (c : TreeCell) (a : AqftDriver) (f : Form) (hc : Eligible c a f)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    match c.readout with
    | .semiclassical => Measured c.policy.policy c.policy.tree c.policy.policy_admissible inst hN (scopes c) f p a
    | .coherent => Coherent c.policy.policy c.policy.tree c.policy.policy_admissible inst hN (scopes c) f p a := by
  cases c.readout with
  | semiclassical =>
    exact measured _ _ _ _ _ _ _ _ _ hc.driver hc.parameter hc.constant hw
  | coherent =>
    exact coherent _ _ _ _ _ _ _ _ _ hc.driver hc.parameter hc.constant hw

/-- In particular, a reference design with a uniform or CMA leaf passes the full-map test.
This also covers a declared CMA threshold at which no register kick is used. -/
theorem leaf_constant {l : PhaseLeaf} {f : Form} (hl : LeafForm l f) :
    sameB2 (KScopes.ofDecl false .rossSelinger l .reference) f = true := by
  obtain ⟨hs, hf⟩ := Shor.AF.SF17p.leafScopes_form hl
  exact (sameB2_iff _ _).mpr ⟨hf, hs⟩

end Hybrid.J5Aqft.KickCert.TreeMenu
