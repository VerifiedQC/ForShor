import Hybrid.PolicyMiddle
import Hybrid.PolicyRoot
import HybridCore

namespace Hybrid
open Shor ArithmeticAQFT

/-- The three Step 1/2/5 roots as the submission policy's own lowered phase products on the pools `pl`
(the policy analogue of `CorePhases`). -/
structure PolicyPhases (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools) where
  load : PolicyRoot L ctx.data.active ctx.work.active (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) pl
  subtract : PolicyRoot L ctx.work.active (ctx.data.grow 1).active none
    (step2Coefficient ctx.N ctx.data ctx.work) pl
  unload : PolicyRoot L (ctx.data.grow 1).active ctx.work.active (some ctx.ctrl)
    (step5Coefficient (coreK5 ctx) ctx.N) pl

/-- The policy-taking hybrid core: `hybridCoreFor` with every phase product, roots and middles, supplied by `L`
on the fixed pools `pl`. -/
def hybridCoreWithFor (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) : LowGate :=
  policyStep1 (policyMiddle L pl) ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.load ;;
  policyStep2 (policyMiddle L pl) ctx.N ctx.data ctx.work ctx.hworkspace r.subtract ;;
  Step3.step3 (policyMiddle L pl) s ctx.N ;;
  streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx) ;;
  policyStep5 (policyMiddle L pl) (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.unload

def hybridCoreWith (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) : LowGate :=
  hybridCoreWithFor L (configContext cfg) (coreStep3Layout cfg profile) pl r

end Hybrid
