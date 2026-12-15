import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid
import ProviderStep3Flag
import ForShor.Extensions.HRSHybrid.ShavePrinted

/-!
# The ancilla-free HRS-PP-hybrid with the flag-carry Step 3 (`submittedHybridStep3 := .flagCarry`)

The circuits of `ShaveCertificate.lean` / `ShaveCoherentPeak.lean` / `ShaveTreeHybrid.lean` with every core the
**flag-carry core** of the AF provider, `(afProvider Lw ctx).coreForFlag ctx s` (`hybrid/integration/ProviderStep3Flag.lean`:
`coreFor` with Step 3 replaced by `Step3.step3FlagG`; the `comparator` member `cmpWide` at `flagWordOf ctx =
dataCarry ++ [flag]`, two transforms of width d+2 instead of four, one phase gradient, no CNOT, the Step-3 helper
never addressed). `coreForFlag` is generic in the `SiteProvider`, so the AF provider plugs in unchanged.

Everything is stated once for a lowerer `Lw` (`…L`) and instantiated at the policy lowerer `ofPolicyShaved P` and the
tree lowerer `ofTreeShaved P t`:

* `afFlagCoreAtL Lw inst m c ctrl`: the printed flag core (the Step-3 layout decided as `afCoreAt` decides it);
* `afFlagCoherentHybridL`, `afFlagMeasuredHybridL`: the printed circuits;
* `AFFlagPeak2048Stmt`: the measured core's peak, **4,399** at 2048 (the flag core's peak is the core's:
  `coreFlag_peak_eq_core_peak`);
* `AFFlagHybridMeasuredCorrectStmtL`, `AFFlagHybridCoherentCorrectStmtL`: P-AF13's statements for the flag circuits;
* `AFFlagHybridCoherentPeak2048StmtL`: P-AF14's statement (**8,495** at `xW = 4,095`) for the flag circuit.

Proofs: `Proofs/ShaveFlag.lean` (ports of P-AF9 / P-AF13 / P-AF14, by hand). Templates: `ShaveFlagTemplates.lean`;
cells: `ShaveFlagTests.lean`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount

/-- The AF flag-carry core of the printed hybrid through `Lw`, multiplier `c`, control `ctrl`. -/
def afFlagCoreAtL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) : LowGate :=
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (Hybrid.AFProvider.afProvider Lw ctx).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The printed coherent AF flag hybrid** through `Lw`. -/
def afFlagCoherentHybridL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x) : LowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afFlagCoreAtL Lw inst m (inst.a ^ (2 ^ e) % inst.N) q) (LowGate.adj (Lw.lowerQFT Lay.x hq))

/-- **The printed measured AF flag hybrid** through `Lw`. -/
def afFlagMeasuredHybridL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afFlagCoreAtL Lw inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl) ctrl rounds

/-- The coherent hybrid's live set through `Lw` (`coherentLiveAt` / `coherentLiveAtTree` at their lowerers). -/
def coherentLiveAtL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let ctx := refContextL Lw inst m 1 (Lay.x.active.qubits.headD 0)
  regQubitSet Lay.x.active ∪ regQubitSet Lay.data.active ∪ regQubitSet Lay.work.active ∪
    {Lay.flag, dataTop ctx, step4Helper ctx}

theorem coherentLiveAt_eq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    coherentLiveAt P inst m = coherentLiveAtL (PhaseProductLowerer.ofPolicyShaved P) inst m := rfl

theorem coherentLiveAtTree_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance)
    (m : ℕ) : coherentLiveAtTree P t inst m = coherentLiveAtL (PhaseProductLowerer.ofTreeShaved P t) inst m := rfl

/-- **Statement (measured core peak, flag-carry).** At data width 2048 and work width 2347 the AF flag core peaks
at **4,399** (Ross–Selinger; the MF engine's measured ancilla, 4,400, is not modelled). -/
def AFFlagPeak2048Stmt (L : PhaseProductLowerer) : Prop :=
  ∀ {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)),
    (configContext cfg).data.width = 2048 → (configContext cfg).work.width = 2347 →
    FullControlIsolated (configContext cfg) →
    ((Hybrid.AFProvider.afProvider L (configContext cfg)).coreFlag cfg profile).peakQubitsFor L.policy.negation
      (hybridBase (configContext cfg)) = 4399

/-- **Statement (measured, flag-carry).** The measured AF flag hybrid through `Lw` meets the reference bound,
odd `N` (P-AF13's form). -/
def AFFlagHybridMeasuredCorrectStmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ referenceXWidth inst)
            ((afFlagMeasuredHybridL Lw inst m).eval
              (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (coherent, flag-carry).** The coherent AF flag hybrid through `Lw` meets the reference bound,
odd `N` (P-AF13's form). -/
def AFFlagHybridCoherentCorrectStmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afFlagCoherentHybridL Lw inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (coherent peak, flag-carry).** At every odd 2048-bit modulus the printed coherent AF flag hybrid
returns to its live set and peaks at `xW + 4,398 + 2` (8,495 at `xW = 4,095`; P-AF14's form). -/
def AFFlagHybridCoherentPeak2048StmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m2048).x,
      (coherentLiveAtL Lw inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afFlagCoherentHybridL Lw inst m2048 hq) true (coherentLiveAtL Lw inst m2048) =
          coherentLiveAtL Lw inst m2048 ∧
        (afFlagCoherentHybridL Lw inst m2048 hq).peakQubitsFor Lw.policy.negation (coherentLiveAtL Lw inst m2048) =
          referenceXWidth inst + 4398 + 2

/-! ## The policy board and the tree -/

/-- The printed flag core, policy lowerer. -/
abbrev afFlagCoreAt (P : ShorLoweringPolicy) := afFlagCoreAtL (PhaseProductLowerer.ofPolicyShaved P)
/-- The printed coherent flag hybrid, policy lowerer. -/
abbrev afFlagCoherentHybrid (P : ShorLoweringPolicy) := afFlagCoherentHybridL (PhaseProductLowerer.ofPolicyShaved P)
/-- The printed measured flag hybrid, policy lowerer. -/
abbrev afFlagMeasuredHybrid (P : ShorLoweringPolicy) := afFlagMeasuredHybridL (PhaseProductLowerer.ofPolicyShaved P)
/-- The printed flag core, tree lowerer. -/
abbrev afTreeFlagCoreAt (P : ShorLoweringPolicy) (t : ShorLoweringTree) :=
  afFlagCoreAtL (PhaseProductLowerer.ofTreeShaved P t)
/-- The printed coherent flag hybrid, tree lowerer. -/
abbrev afTreeFlagCoherentHybrid (P : ShorLoweringPolicy) (t : ShorLoweringTree) :=
  afFlagCoherentHybridL (PhaseProductLowerer.ofTreeShaved P t)
/-- The printed measured flag hybrid, tree lowerer. -/
abbrev afTreeFlagMeasuredHybrid (P : ShorLoweringPolicy) (t : ShorLoweringTree) :=
  afFlagMeasuredHybridL (PhaseProductLowerer.ofTreeShaved P t)

/-- P-AF13's measured statement for the flag circuit, policy lowerer. -/
def AFFlagHybridMeasuredCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridMeasuredCorrectStmtL (PhaseProductLowerer.ofPolicyShaved P)
/-- P-AF13's coherent statement for the flag circuit, policy lowerer. -/
def AFFlagHybridCoherentCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridCoherentCorrectStmtL (PhaseProductLowerer.ofPolicyShaved P)
/-- P-AF14's statement for the flag circuit, policy lowerer. -/
def AFFlagHybridCoherentPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridCoherentPeak2048StmtL (PhaseProductLowerer.ofPolicyShaved P)
/-- P-AF13's measured statement for the flag circuit, tree lowerer. -/
def AFTreeFlagHybridMeasuredCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridMeasuredCorrectStmtL (PhaseProductLowerer.ofTreeShaved P t)
/-- P-AF13's coherent statement for the flag circuit, tree lowerer. -/
def AFTreeFlagHybridCoherentCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridCoherentCorrectStmtL (PhaseProductLowerer.ofTreeShaved P t)
/-- P-AF14's statement for the flag circuit, tree lowerer. -/
def AFTreeFlagHybridCoherentPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridCoherentPeak2048StmtL (PhaseProductLowerer.ofTreeShaved P t)

/-! ## At the printed circuits (round-18 form: no `hq` premise; the measured circuit's own peak) -/

/-- The printed coherent hybrid's exponent-QFT reserve proof through any lowerer (`afHybrid_hq`'s argument). -/
theorem afHybrid_hqL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x :=
  ⟨(PhaseProductLowerer.Reference.allocatedReferenceWorkspaceLargeEnough _ inst m).exponent_large_enough⟩

/-- The measured circuit's live base through `Lw` (`measuredBaseAt` / `measuredBaseAtTree` at their lowerers). -/
def measuredBaseAtL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  hybridBase (refContextL Lw inst m 1 (PhaseProductLowerer.Reference.referenceControl Lw inst m))

/-- **Statement (coherent, flag-carry, printed circuit).** -/
def AFFlagHybridCoherentCorrectPrintedStmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afFlagCoherentHybridL Lw inst m (afHybrid_hqL Lw inst m))
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (coherent peak, flag-carry, printed circuit).** -/
def AFFlagHybridCoherentPeak2048PrintedStmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      (coherentLiveAtL Lw inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afFlagCoherentHybridL Lw inst m2048 (afHybrid_hqL Lw inst m2048)) true (coherentLiveAtL Lw inst m2048) =
          coherentLiveAtL Lw inst m2048 ∧
        (afFlagCoherentHybridL Lw inst m2048 (afHybrid_hqL Lw inst m2048)).peakQubitsFor Lw.policy.negation
            (coherentLiveAtL Lw inst m2048) = referenceXWidth inst + 4398 + 2

/-- **Statement (measured peak, flag-carry, printed circuit).** The printed measured AF flag hybrid returns to its base
and peaks at 4,399 at every 2048-bit modulus (`AFHybridMeasuredPeak2048Stmt`'s form). -/
def AFFlagHybridMeasuredPeak2048StmtL (Lw : PhaseProductLowerer) : Prop :=
  Lw.policy.Admissible → ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    (measuredBaseAtL Lw inst m2048).card = 4399 ∧
      MLowGate.after (afFlagMeasuredHybridL Lw inst m2048) (measuredBaseAtL Lw inst m2048) = measuredBaseAtL Lw inst m2048 ∧
      (afFlagMeasuredHybridL Lw inst m2048).peakQubitsFor Lw.policy.negation (measuredBaseAtL Lw inst m2048) = 4399

def AFFlagHybridCoherentCorrectPrintedStmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridCoherentCorrectPrintedStmtL (PhaseProductLowerer.ofPolicyShaved P)
def AFFlagHybridCoherentPeak2048PrintedStmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridCoherentPeak2048PrintedStmtL (PhaseProductLowerer.ofPolicyShaved P)
def AFFlagHybridMeasuredPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  AFFlagHybridMeasuredPeak2048StmtL (PhaseProductLowerer.ofPolicyShaved P)
def AFTreeFlagHybridCoherentCorrectPrintedStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridCoherentCorrectPrintedStmtL (PhaseProductLowerer.ofTreeShaved P t)
def AFTreeFlagHybridCoherentPeak2048PrintedStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridCoherentPeak2048PrintedStmtL (PhaseProductLowerer.ofTreeShaved P t)
def AFTreeFlagHybridMeasuredPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  AFFlagHybridMeasuredPeak2048StmtL (PhaseProductLowerer.ofTreeShaved P t)

end ShaveCert
end HRSHybrid
end IR
end Shor
