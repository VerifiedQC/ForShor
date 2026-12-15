import ForShor.Extensions.HRSHybrid.ShaveFlag
import AqftDriver
import ForShor.ShorVerification.Framework.ComparatorChoice

/-!
# The ancilla-free HRS-PP-hybrid with approximate CT cuts (`submittedHybridApproxCT`)

`.grow` offers, beside `.hrsPPHybrid`, a cutoff per retained transform (`HybridApproxCT`): `t1`, `t2`, `t5`
(Steps 1, 2, 5) each `truncated t` (`approxCTWith (policyMiddle P pl) t`), `leadingBit t`
(`lowerPlan (leadingPlan r t)`) or `classic m` (`lowerPlan (truncPlan r m)`), and the four `a = 1` comparator
members `wide`, `carry`, `accum`, `low` truncated at `t` (`withCmp`). The `a = −M` member stays exact.

**The AF construction** (`afCutProvider L ctx a`): the AF provider (`Hybrid.AFProvider.afProvider`) with the same
`withQFT` / `withCmp` surgery, every truncated transform's retained products the AF middle
(`approxCTWith (afMiddle L) t`: the AF product of the two high-bit views at each split). `leadingBit` and `classic`
are ApproxQFT's direct-`CPhase` plans: they hold no workspace under either mode, so they are the same circuits as at
`.grow`. The core is `coreFor` or, with the flag-carry Step 3, `coreForFlag` (`afCutCoreFor`).

* `cutBound`, `memberBound`, `cutAllowance ctx a flag` (the stacked allowance: `ε1 + 2 ε2 + ε3 + ε4 + ε5`,
  `ε3 = 4 εW + 2 εD` or, flag-carry, `2 εW + 2 εD`, `ε4 = 4 εA + 2 εL`), and its closed form in the widths
  `cutAllowanceW a flag d w`;
* circuits `afCutCoreAtL`, `afCutCoherentHybridL`, `afCutMeasuredHybridL` (generic in the lowerer `Lw`);
* statements: `AFCutPeak2048Stmt` (the measured core still peaks at **4,399**: every AF transform, cut or not, walks
  at `+0`), `AFCutHybridMeasuredStmtL` / `AFCutHybridCoherentStmtL` (the whole circuit's success with the cut
  allowance added to each round's error), `AFCutHybridCoherentPeak2048StmtL` (**8,495**).

Proofs: `Proofs/ShaveCut.lean` (by hand). Templates: `ShaveCutTemplates.lean`; cells: `ShaveCutTests.lean`.
-/

namespace Hybrid
namespace AFCut

open Shor ArithmeticAQFT ArithmeticAQFT.Submission Hybrid.AFProvider

/-- A `work`/`data` transform under a cut, over the AF middle. -/
def afCutSlot (L : PhaseProductLowerer) : Option _root_.Shor.HybridCut → QFTSlot
  | none => scaledCT (afMiddle L) 1
  | some (.truncated t) => approxCTWith (afMiddle L) t
  | some (.leadingBit t) => aqftSlot t
  | some (.classic m) => classicSlot m

/-- A comparator member under a cut (truncated only), over the AF middle. -/
def afMemberSlot (L : PhaseProductLowerer) : Option ℕ → QFTSlot
  | none => scaledCT (afMiddle L) 1
  | some t => approxCTWith (afMiddle L) t

/-- **The AF provider with the declared cuts.** -/
def afCutProvider (L : PhaseProductLowerer) (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) : SiteProvider :=
  ((afProvider L ctx).withQFT (afCutSlot L a.t1) (afCutSlot L a.t2) (afCutSlot L a.t5)).withCmp
    (afMemberSlot L a.wide) (afMemberSlot L a.carry) (afMemberSlot L a.accum) (afMemberSlot L a.low)

/-- The cut core: `coreFor`, or `coreForFlag` under the flag-carry Step 3. -/
def afCutCoreFor (L : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  if flag then (afCutProvider L ctx a).coreForFlag ctx s else (afCutProvider L ctx a).coreFor ctx s

/-- The uncut AF core of the same Step 3 (the reference of the cut error). -/
def afExactCoreFor (L : PhaseProductLowerer) (flag : Bool) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  if flag then (afProvider L ctx).coreForFlag ctx s else (afProvider L ctx).coreFor ctx s

/-- The error grade of one cut transform on `n` qubits (ApproxQFT's certified bounds). -/
def cutBound : Option _root_.Shor.HybridCut → ℕ → ℚ
  | none, _ => 0
  | some (.truncated t), n => ctBound n t
  | some (.leadingBit t), n => ctBound n t
  | some (.classic m), n => truncBound n m

/-- The error grade of one cut comparator member on `n` qubits. -/
def memberBound : Option ℕ → ℕ → ℚ
  | none, _ => 0
  | some t, n => ctBound n t

/-- **The stacked allowance** of the cuts at a context (`coreFor_error_stacked` / `coreForFlag_error_stacked` with
the member grades of `stage3_withCmp_error` / `stage3Flag_withCmp_error` and `stage4_withCmp_error`). -/
def cutAllowance (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : ℚ :=
  cutBound a.t1 (regSize ctx.work.active) + 2 * cutBound a.t2 (regSize (dataCarry ctx)) +
    (if flag then 2 * memberBound a.wide (regSize (flagWordOf ctx)) + 2 * memberBound a.carry (regSize (dataCarry ctx))
     else 4 * memberBound a.wide (regSize (wideOf ctx)) + 2 * memberBound a.carry (regSize (dataCarry ctx))) +
    (4 * memberBound a.accum (regSize (coreLayout ctx).accum) + 2 * 0 +
      2 * memberBound a.low (regSize (coreLayout ctx).lowWork)) +
    cutBound a.t5 (regSize ctx.work.active)

/-- The allowance in closed form, data width `d`, work width `w`, odd modulus. -/
def cutAllowanceW (a : _root_.Shor.HybridApproxCT) (flag : Bool) (d w : ℕ) : ℚ :=
  cutBound a.t1 w + 2 * cutBound a.t2 (d + 1) +
    ((if flag then 2 else 4) * memberBound a.wide (d + 2) + 2 * memberBound a.carry (d + 1)) +
    (4 * memberBound a.accum (d + 1) + 2 * memberBound a.low w) + cutBound a.t5 w

end AFCut
end Hybrid

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount Hybrid.AFCut

/-- The printed AF cut core through `Lw` (the Step-3 layout decided as `afCoreAt` decides it). -/
def afCutCoreAtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance)
    (m c ctrl : ℕ) : LowGate :=
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    afCutCoreFor Lw a flag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The printed coherent AF cut hybrid** through `Lw`. -/
def afCutCoherentHybridL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x) : LowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afCutCoreAtL Lw a flag inst m (inst.a ^ (2 ^ e) % inst.N) q) (LowGate.adj (Lw.lowerQFT Lay.x hq))

/-- **The printed measured AF cut hybrid** through `Lw`. -/
def afCutMeasuredHybridL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afCutCoreAtL Lw a flag inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl) ctrl rounds

/-- The cut allowance at the reference layout of `Lw` (data and work widths of the layout). -/
def cutAllowanceRef (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance)
    (m : ℕ) : ℚ :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  cutAllowanceW a flag Lay.data.width Lay.work.width

/-- **Statement (measured core peak, cuts).** At data width 2048 and work width 2347 the AF cut core peaks at
**4,399**, whatever the cuts and the Step 3. -/
def AFCutPeak2048Stmt (L : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  ∀ {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)),
    (configContext cfg).data.width = 2048 → (configContext cfg).work.width = 2347 →
    FullControlIsolated (configContext cfg) →
    (afCutCoreFor L a flag (configContext cfg) (coreStep3Layout cfg profile)).peakQubitsFor L.policy.negation
      (hybridBase (configContext cfg)) = 4399

/-- **Statement (measured, cuts).** The measured AF cut hybrid through `Lw` succeeds with probability at least the
reference bound's raw form, each of its `log₂(2N²)` rounds charged `√(2·1600·η) + A` (`A = cutAllowanceRef`), odd
`N`. -/
def AFCutHybridMeasuredStmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * ((Nat.log2 (2 * inst.N ^ 2) : ℝ) *
              (Real.sqrt (2 * (1600 * referencePrecision m)) + (cutAllowanceRef Lw a flag inst m : ℝ))) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ referenceXWidth inst)
            ((afCutMeasuredHybridL Lw a flag inst m).eval
              (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (coherent, cuts).** The coherent AF cut hybrid through `Lw`, same charge per exponent qubit. -/
def AFCutHybridCoherentStmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x,
        κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * ((Nat.log2 (2 * inst.N ^ 2) : ℝ) *
              (Real.sqrt (2 * (1600 * referencePrecision m)) + (cutAllowanceRef Lw a flag inst m : ℝ))) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afCutCoherentHybridL Lw a flag inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (coherent peak, cuts).** 8,495 at `xW = 4,095`, whatever the cuts and the Step 3. -/
def AFCutHybridCoherentPeak2048StmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m2048).x,
      (coherentLiveAtL Lw inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afCutCoherentHybridL Lw a flag inst m2048 hq) true (coherentLiveAtL Lw inst m2048) =
          coherentLiveAtL Lw inst m2048 ∧
        (afCutCoherentHybridL Lw a flag inst m2048 hq).peakQubitsFor Lw.policy.negation
            (coherentLiveAtL Lw inst m2048) =
          referenceXWidth inst + 4398 + 2

/-! ## At the printed circuits (no `hq` premise; the measured circuit's own peak) -/

/-- **Statement (coherent, cuts, printed circuit).** -/
def AFCutHybridCoherentPrintedStmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * ((Nat.log2 (2 * inst.N ^ 2) : ℝ) *
              (Real.sqrt (2 * (1600 * referencePrecision m)) + (cutAllowanceRef Lw a flag inst m : ℝ))) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afCutCoherentHybridL Lw a flag inst m (afHybrid_hqL Lw inst m))
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (coherent peak, cuts, printed circuit).** -/
def AFCutHybridCoherentPeak2048PrintedStmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) :
    Prop :=
  Lw.policy.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      (coherentLiveAtL Lw inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afCutCoherentHybridL Lw a flag inst m2048 (afHybrid_hqL Lw inst m2048)) true (coherentLiveAtL Lw inst m2048) =
          coherentLiveAtL Lw inst m2048 ∧
        (afCutCoherentHybridL Lw a flag inst m2048 (afHybrid_hqL Lw inst m2048)).peakQubitsFor Lw.policy.negation
            (coherentLiveAtL Lw inst m2048) = referenceXWidth inst + 4398 + 2

/-- **Statement (measured peak, cuts, printed circuit).** 4,399 at every 2048-bit modulus. -/
def AFCutHybridMeasuredPeak2048StmtL (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible → ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    (measuredBaseAtL Lw inst m2048).card = 4399 ∧
      MLowGate.after (afCutMeasuredHybridL Lw a flag inst m2048) (measuredBaseAtL Lw inst m2048) = measuredBaseAtL Lw inst m2048 ∧
      (afCutMeasuredHybridL Lw a flag inst m2048).peakQubitsFor Lw.policy.negation (measuredBaseAtL Lw inst m2048) = 4399

end ShaveCert
end HRSHybrid
end IR
end Shor
