import ForShor.Extensions.HRSHybrid.ShaveCertificate
import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.ShorVerification.Submission.ShaveKickBoards

/-!
# The ancilla-free HRS-PP-hybrid in kick form (K1 §1.5; lane K)

`afProviderK` is `Hybrid.AFProvider.afProvider` with every phase product of a kicked scope in kick form:

| slot | scope |
|---|---|
| `qft1`, `qft5` (work), `qft2` (dataCarry) | `qftWork`, `qftData` |
| `cmpWide`, `cmpCarry`, `cmpAccum`, `cmpLow`, `cmpScaled` | `qftComparator` |
| `site3` (P3) | `hybridSite` |
| `site4` (P4a-c) | `step4` |
| `load` (R1, controlled), `subtract` (R2), `unload` (R5, controlled) | `step1`, `step2`, `step5` |

A slot whose scope is not kicked is `afProvider`'s. The transient is a fresh qubit above the reference layout (no
hosting theorem on the hybrid: +1, B2B3 §3b). With every scope off, the core is `afCoreAt` gate by gate (cell R3).
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveKick

open Hybrid Hybrid.AFProvider ArithmeticAQFT Reference AF AF.KickLower AF.KickBoards

/-- The kick-form middle of a scope, or `afMiddle L`. -/
def middleK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope) :
    Middle :=
  match k.σ s with
  | none => afMiddle L
  | some f => fun x z θ => opsLow (k.real f) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z)

/-- A root in the scope `s` (controlled when `ctrl` is set), or `afProvider`'s. -/
def rootK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) : LowGate :=
  match k.σ s with
  | none => match ctrl with
    | none => AF.lowerPhaseProdUsingAF L phi x z
    | some c => AF.lowerCPhaseProdUsingAF L c phi x z
  | some f =>
      let g := opsLow (k.real f) (usingOps P t (f.config k.p (if ctrl.isSome then k.lay.t else k.lay.tIdle)) ctrl phi x z)
      if ctrl.isSome then k.tWindow g else g

/-- **The ancilla-free hybrid's site provider in kick form.** -/
def afProviderK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun)
    (ctx : ArithmeticContext) : SiteProvider where
  qft1 := scaledCT (middleK P t L k .qftWork) 1
  qft2 := scaledCT (middleK P t L k .qftData) 1
  qft5 := scaledCT (middleK P t L k .qftWork) 1
  cmpWide := scaledCT (middleK P t L k .qftComparator) 1
  cmpCarry := scaledCT (middleK P t L k .qftComparator) 1
  cmpAccum := scaledCT (middleK P t L k .qftComparator) 1
  cmpLow := scaledCT (middleK P t L k .qftComparator) 1
  cmpScaled := scaledCT (middleK P t L k .qftComparator)
  site3 := middleK P t L k .hybridSite
  site4 := middleK P t L k .step4
  load := rootK P t L k .step1 (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) ctx.data.active ctx.work.active
  subtract := rootK P t L k .step2 none (step2Coefficient ctx.N ctx.data ctx.work) ctx.work.active (dataCarry ctx)
  unload := rootK P t L k .step5 (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) (dataCarry ctx)
    ctx.work.active

/-- The hybrid run: catalyst and carries above the reference layout, the transient fresh above them. -/
def hybridRun (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (mode : KMode := .gadget) : KRun :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m
  { p := p, lay := runLayout σ p (layoutTop RL) none, σ := σ, mode := mode }

/-- The printed core in kick form (`ShaveCert.afCoreAt` with `afProviderK`). -/
def afCoreAtK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m c ctrl : ℕ) (mode : KMode := .gadget) : LowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (afProviderK P .bands Lw (hybridRun P σ p inst m mode) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The measured AF hybrid in kick form.** -/
def afMeasuredHybridK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (mode : KMode := .gadget) : MLowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afCoreAtK P σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl mode) ctrl rounds

/-- **The coherent AF hybrid in kick form**: the exponent inverse QFT in the `qftExponent` scope. -/
def afCoherentHybridK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (hq : (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x)
    (mode : KMode := .gadget) : LowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afCoreAtK P σ p inst m (inst.a ^ (2 ^ e) % inst.N) q mode)
    (LowGate.adj (lowerQFTK P .bands Lw (hybridRun P σ p inst m mode) .qftExponent Lay.x hq))

end ShaveKick
end HRSHybrid
end IR
end Shor
