import ProviderInstances
import ScratchFreeConfig

/-!
# The provider core without scratch (lemma 16 over a provider)

On a `ScratchFreeConfig` (no scratch register, no `CmpLtNWWorkspace`) the provider core is
`S.sfCore sf profile`: the core of any ghost configuration (the core never names the scratch
register, `sfCore_eq` is `rfl` for every ghost). `sfCore_eval` is `core_eval` proved once
over a provider: an exact provider implements the scratch-free specification `sf.approxSpec` on the
scratch-free input code. The obligation is `S.Exact` at the ghost contexts (which do not depend on
the ghost); the policy and balanced instances discharge it from `sf.Pools` and `sf.SitesFit`
(`policy_sfCore_eval`, `balanced_sfCore_eval`), and `sf.core = (policyProvider …).sfCore` by `rfl`.
-/

namespace Hybrid

open Shor ArithmeticAQFT

namespace SiteProvider

variable {η : ℝ} (sf : ScratchFreeConfig η)

/-- The provider core on a scratch-free configuration. -/
def sfCore (S : SiteProvider) (profile : sf.Profile) : LowGate :=
  S.core (sf.withGhost (sf.ghostAbove ∅)) profile

theorem sfCore_eq (S : SiteProvider) (profile : sf.Profile) (g : sf.GhostScratch) :
    S.sfCore sf profile = S.core (sf.withGhost g) profile := rfl

set_option maxRecDepth 8192 in
/-- **Exactness without scratch, over a provider.** -/
theorem sfCore_eval (S : SiteProvider) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hS : ∀ g : sf.GhostScratch, S.Exact (sf.ghostCtx g) pl)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs) (S.sfCore sf profile) ψ = sf.approxSpec ψ := by
  let A := Frame.lfoot (S.sfCore sf profile) ∪ sf.specFoot
  let g := sf.ghostAbove A
  have hfr : ∀ q ∈ g.scratch.ownedQubits, q ∉ A ∧ q ∉ sf.named := fun _ h => sf.ghostAbove_fresh h
  refine Frame.eq_of_clean g.scratch.ownedQubits sf.BasisInput
    (Model.evalLG (S.sfCore sf profile)).toLinearMap sf.approxSpec
    (fun q hq b hb => sf.basisInput_flipBit (hfr q hq).2 hb)
    (fun q hq ψ => Frame.evalLG_comm _ (fun h => (hfr q hq).1 (Finset.mem_union_left _ h)) ψ)
    (fun q hq ψ => sf.approxSpec_comm (fun h => (hfr q hq).1 (Finset.mem_union_right _ h))
      (hfr q hq).2 ψ)
    (fun b hb hcl => ?_) ψ hψ
  have hk := coreInput_ket ((sf.coreBasisInput_iff g b).mpr ⟨hb, hcl⟩)
  have hiso := sf.ghostAbove_iso A
  have hcapg := sf.ghostAbove_P₀Capacity hcap A
  rw [sf.approxSpec_eq_approxGate g hcapg hiso hk]
  exact core_eval (sf.withGhost g) profile pl hpl (hS g) hiso hcapg hk

end SiteProvider

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η) {L : PhaseProductLowerer} {pl : PolicyPools}

/-- The scratch-free policy core is the policy provider's. -/
theorem core_eq_provider (profile : sf.Profile) (r : sf.Phases L pl) :
    sf.core L profile pl r =
      (policyProvider L pl (r.toPolicy (sf.ghostAbove ∅))).sfCore sf profile := rfl

set_option maxRecDepth 8192 in
/-- `core_eval` recovered from `SiteProvider.sfCore_eval`, same premises. -/
theorem policy_sfCore_eval (hP : L.policy.Admissible) (profile : sf.Profile) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) (r : sf.Phases L pl) (hcap : sf.LeafCapacity) {ψ : Model.State}
    (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs) (sf.core L profile pl r) ψ = sf.approxSpec ψ := by
  rw [core_eq_provider]
  exact SiteProvider.sfCore_eval sf _ profile pl hpl
    (fun g => policyProvider_exact hP ((sf.pools_iff g).mp hpl) ((sf.sitesFit_iff g).mp hfit)
      (r.toPolicy g)
      (coreLayout_admitted (sf.withGhost g) profile).odd) hcap hψ

set_option maxRecDepth 8192 in
/-- **The balanced-aware core without scratch**: it implements `sf.approxSpec`, same premises. -/
theorem balanced_sfCore_eval (R : Balanced.Rule) (hP : L.policy.Admissible) (profile : sf.Profile)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl) (hcap : sf.LeafCapacity)
    {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    LowerGateClass.evalL (qs := Model.qs)
      ((balancedProvider L R pl (r.toPolicy (sf.ghostAbove ∅))).sfCore sf profile) ψ =
      sf.approxSpec ψ :=
  SiteProvider.sfCore_eval sf _ profile pl hpl
    (fun g => balancedProvider_exact R hP ((sf.pools_iff g).mp hpl) ((sf.sitesFit_iff g).mp hfit)
      (r.toPolicy g)
      (coreLayout_admitted (sf.withGhost g) profile).odd) hcap hψ

end ScratchFreeConfig

#print axioms SiteProvider.sfCore_eval
#print axioms ScratchFreeConfig.core_eq_provider
#print axioms ScratchFreeConfig.policy_sfCore_eval
#print axioms ScratchFreeConfig.balanced_sfCore_eval

end Hybrid
