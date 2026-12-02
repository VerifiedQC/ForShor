import Hybrid.PolicyMiddle
import Hybrid.PolicyRoot
import HybridCore

namespace Hybrid
open Shor ArithmeticAQFT

/-- The three Step 1/2/5 roots as the submission policy's own lowered phase products on the pools `pl`
(the policy analogue of `CorePhases`). -/
structure PolicyPhases (P : ShorLoweringPolicy) (ctx : ArithmeticContext) (pl : PolicyPools) where
  load : PolicyRoot P ctx.data.active ctx.work.active (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) pl
  subtract : PolicyRoot P ctx.work.active (ctx.data.grow 1).active none
    (step2Coefficient ctx.N ctx.data ctx.work) pl
  unload : PolicyRoot P (ctx.data.grow 1).active ctx.work.active (some ctx.ctrl)
    (step5Coefficient (coreK5 ctx) ctx.N) pl

/-- The policy-taking hybrid core: `hybridCoreFor` with every phase product, roots and middles, supplied by `P`
on the fixed pools `pl`. -/
def hybridCoreWithFor (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases P ctx pl) : LowGate :=
  policyStep1 (policyMiddle P pl) ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.load ;;
  policyStep2 (policyMiddle P pl) ctx.N ctx.data ctx.work ctx.hworkspace r.subtract ;;
  Step3.step3 (policyMiddle P pl) s ctx.N ;;
  streamedComparator (policyMiddle P pl) (coreLayout ctx) (oddPart ctx) ;;
  policyStep5 (policyMiddle P pl) (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace r.unload

def hybridCoreWith (P : ShorLoweringPolicy) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases P (configContext cfg) pl) : LowGate :=
  hybridCoreWithFor P (configContext cfg) (coreStep3Layout cfg profile) pl r

end Hybrid
