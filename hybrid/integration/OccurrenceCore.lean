import HybridCore
import Hybrid.ChosenSteps

namespace Hybrid
open Shor ArithmeticAQFT

/-- Independent caller choices for every distinct Fourier region and direct
product occurrence. Each resolver itself retains arbitrary certified policy
selection by its exact ordered operands and rational coefficient. -/
structure CorePolicies where
  ct1 : CTResolver
  ct2 : CTResolver
  ct5 : CTResolver
  compare3 : CTResolver
  subtract3 : CTResolver
  phase3 : CTResolver
  accumulator4 : CTResolver
  scaled4 : CTResolver
  ordinary4 : CTResolver
  first4 : CTResolver
  second4 : CTResolver
  high4 : CTResolver

def CorePolicies.step3 (p : CorePolicies) : Step3Choices :=
  ⟨p.compare3.middle,p.subtract3.middle,p.phase3.middle⟩
def CorePolicies.step4 (p : CorePolicies) : TransferChoices :=
  ⟨p.accumulator4.middle,p.scaled4.middle,p.ordinary4.middle,
   p.first4.middle,p.second4.middle,p.high4.middle⟩

theorem CorePolicies.step3_exact (p : CorePolicies) : p.step3.Exact :=
  ⟨p.compare3.middle_exact,p.subtract3.middle_exact,p.phase3.middle_exact⟩
theorem CorePolicies.step4_exact (p : CorePolicies) : p.step4.Exact :=
  ⟨p.accumulator4.middle_exact,p.scaled4.middle_exact,p.ordinary4.middle_exact,
   p.first4.middle_exact,p.second4.middle_exact,p.high4.middle_exact⟩

def occurrenceCoreFor (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (policies : CorePolicies) (p : CorePhases ctx) : LowGate :=
  retainedStep1 policies.ct1.middle ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.load ;;
  retainedStep2 policies.ct2.middle ctx.N ctx.data ctx.work ctx.hworkspace p.subtract ;;
  policies.step3.circuit s ctx.N ;;
  chosenComparator policies.step4 (coreLayout ctx) (oddPart ctx) ;;
  retainedStep5 policies.ct5.middle (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.unload

def occurrenceCore {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (policies : CorePolicies)
    (p : CorePhases (configContext cfg)) : LowGate :=
  occurrenceCoreFor (configContext cfg) (coreStep3Layout cfg profile) policies p

theorem occurrenceCore_same {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (policies : CorePolicies)
    (p : CorePhases (configContext cfg)) (m : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) m) :
    Same (occurrenceCore cfg profile policies p) (hybridCore cfg profile m p) := by
  let ctx := configContext cfg
  have f1 := (ct_same policies.ct1.middle m policies.ct1.middle_exact hm 1 (by decide) ctx.work.active).adj
  have f2 := ct_same policies.ct2.middle m policies.ct2.middle_exact hm 1 (by decide) (ctx.data.grow 1).active
  have f5 := (ct_same policies.ct5.middle m policies.ct5.middle_exact hm 1 (by decide) ctx.work.active).adj
  have h1 := (Same.refl (retainedHadamards ctx.work.active.qubits)).seq ((Same.refl p.load.circuit).seq f1)
  have h2 := f2.seq ((Same.refl p.subtract.circuit).seq f2.adj)
  have h3 := policies.step3.same_reference policies.step3_exact m hm (coreStep3Layout cfg profile) ctx.N
  have h4 := chosenComparator_same policies.step4 policies.step4_exact (coreLayout ctx) (oddPart ctx)
    (coreLayout_admitted cfg profile).odd m hm
  have h5 := ((Same.refl (retainedHadamards ctx.work.active.qubits)).seq ((Same.refl p.unload.circuit).seq f5)).adj
  exact h1.seq (h2.seq (h3.seq (h4.seq h5)))

theorem occurrenceCore_eval {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (policies : CorePolicies)
    (p : CorePhases (configContext cfg)) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM (occurrenceCore cfg profile policies p) ψ = Model.qs.eval cfg.approxGate ψ := by
  rw [occurrenceCore_same cfg profile policies p policies.ct1.middle policies.ct1.middle_exact ψ]
  exact hybridCore_eval cfg profile policies.ct1.middle policies.ct1.middle_exact p L hp iso hw hψ

#print axioms CorePolicies.step3_exact
#print axioms CorePolicies.step4_exact
#print axioms occurrenceCore_same
#print axioms occurrenceCore_eval
end Hybrid
