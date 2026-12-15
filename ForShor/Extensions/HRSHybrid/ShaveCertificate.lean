import ForShor.Extensions.HRSHybrid.Verify
import Hybrid.AFProvider
import CoherentHybrid
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed

/-!
# The ancilla-free HRS-PP-hybrid circuits and their certificate statements (package P-AF13)

`forshor_policy_submission` prints, for `.shave` with the HRS-PP-hybrid comparator, the AF hybrid
(`HRSHybrid/ShaveTemplates.lean`): every core is `(afProvider (ofPolicyShaved P) ctx).coreFor ctx` on the
reference layout of the ancilla-free lowerer (`refContextL`), and the whole circuit is the hybrid's
`coherentCircuit` (coherent readout, exponent IQFT through the lowerer) or `measuredCircuit` (one recycled
control). `HRSHybrid/ShaveTests.lean` checks the printed templates against exactly these circuits.

**What is proved for them:** the core only. P-AF9's `afCore_eval` (the core is the configuration's
`approxGate` on the core input code) and `afProvider_exact`, and the 4,399 core peak. The hybrid's
whole-circuit theorems (`coherentCircuit_success`, `measuredCircuit_success`) hold for **any** multiplier
family within a per-step error on the hybrid's code, but their inputs are scratch-free
(`ScratchFreeConfig`, whose `core_eval` goes through a ghost scratch register and a frame argument).
The AF core lives on a context **with** a scratch register (`ArithmeticContext.scratch`, which the AF
core never names). Two steps are therefore missing:
1. the per-step error of the AF core on the scratch-free code: a frame lemma that the AF core does not
   touch the scratch, then P-AF9's `afCore_eval` and `approxSpec_error_of`;
2. the layout facts of the hybrid (`CoherentLayout`, `CleanStart`, the Step-3 layout) at the
   reference layout of the AF lowerer.

The statements (P-AF13):
* `afCoreAt P inst m c ctrl`: the printed core (the Step-3 layout decided as the tests do);
* `afCoherentHybrid`, `afMeasuredHybrid`: the printed circuits;
* `AFHybridCoherentCorrectStmt P`, `AFHybridMeasuredCorrectStmt P`: they meet the reference program's
  declared bound for odd moduli (the hybrid's comparator needs `N` odd).
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference

/-- The AF core of the printed hybrid at multiplier `c` and control `ctrl` (`ShaveTests.afCore`). -/
def afCoreAt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) : LowGate :=
  let ctx := refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (Hybrid.AFProvider.afProvider (PhaseProductLowerer.ofPolicyShaved P) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The printed coherent AF hybrid**: exponent Hadamards, `initY1`, the AF core per exponent qubit, the
inverse exponent QFT through the lowerer. -/
def afCoherentHybrid (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x) :
    LowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afCoreAt P inst m (inst.a ^ (2 ^ e) % inst.N) q) (LowGate.adj (Lw.lowerQFT Lay.x hq))

/-- **The printed measured AF hybrid**: `initY1`, then `referenceXWidth` rounds on the reference control. -/
def afMeasuredHybrid (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afCoreAt P inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl) ctrl rounds

/-- **Statement (P-AF13, measured).** The measured AF hybrid meets the reference bound, odd `N`. -/
def AFHybridMeasuredCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ referenceXWidth inst)
            ((afMeasuredHybrid P inst m).eval
              (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (P-AF13, coherent).** The coherent AF hybrid meets the reference bound, odd `N`. -/
def AFHybridCoherentCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        ∀ hq : (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK
          (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active)
            (C := afCoherentHybrid P inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

end ShaveCert
end HRSHybrid
end IR
end Shor
