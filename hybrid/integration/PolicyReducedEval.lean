import PolicyEval
import PolicyReduced

namespace Hybrid
open Shor ArithmeticAQFT

/-- The policy-taking core on the scratch-free state space: it never touches the scratch register, and with the
scratch reinserted as zeros it implements `cfg.approxGate` on the core input code. Every phase product is the
submission policy's; the readiness witness is the empty-band `P₀`. -/
theorem hybridCoreWith_reduced_intertwines (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits)
    (hψ : insertZeroState (configContext cfg).scratch.ownedQubits ψ ∈
      coreInputCode (configContext cfg)) :
    let removed := (configContext cfg).scratch.ownedQubits
    let core := hybridCoreWith L cfg profile pl r
    Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        Model.qs.eval cfg.approxGate (insertZeroState removed ψ) :=
  hybridCoreWith_reduced_intertwines_of_eval L F cfg profile pl r hpl
    (fun _ h => hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap h)
    P₀Lowerer P₀_admissible iso (gateWorkspaceOK_P₀ cfg hcap) ψ hψ

#print axioms hybridCoreWith_reduced_intertwines

end Hybrid
