import ForShor.ShorVerification.Submission.ShaveKickTreeCert
import ForShor.Extensions.HRSHybrid.ShaveCut

/-!
# The cut and flag-carry AF hybrids in kick form: circuits and certificate statements (lane K, #17h)

Lane B's cut hybrid (`Hybrid.AFCut.afCutProvider`: the AF provider with the declared `HybridApproxCT` cuts, and the
flag-carry Step 3 when `flag`) and flag hybrid (`ShaveCert.afFlagCoreAtL`) with every phase product of a kicked scope in
kick form, through any printed lowerer `Lw` (the policy board: `ofPolicyShaved P`, tree `.bands`; the tree:
`ofTreeShaved P t`, tree `t`).
* A cut slot keeps its kind: `none` and `.truncated` are Cooley–Tukey transforms over the kick-form middle
  (`middleK`), so their twiddles are kicked; `.leadingBit` (`aqftSlot`) and `.classic` (`classicSlot`) are rotation
  plans with no phase product and stay as printed. Comparator members are `.truncated`-like (`middleK .qftComparator`).
* `cutRunL`: the catalyst and carries above `Lw`'s reference layout, the transient fresh above them (`hybridRun`'s).
* Statements, each lane B's with the kick run: correctness loses `2 ε` (`ε` the ledger of the same circuit) and starts
  from `runState` (`KickSizeOK`, odd `N`); the 2048 peaks add the resident catalyst, `catW + carW + 1` (measured) and
  `catW + carW + 2` (coherent), as the uncut hybrid's (`HybridMeasured/CoherentKickPeak2048Stmt`).
With every scope off the circuits are lane B's printed ones gate by gate (cells, `Emit/Tests/ShaveKickCut.lean`).
`Prop` definitions only.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveKick

open Hybrid Hybrid.AFProvider Hybrid.AFCut ArithmeticAQFT ArithmeticAQFT.Submission Reference AF AF.KickLower
  AF.KickBoards

/-- The run of a cut or flag hybrid through `Lw`. -/
def cutRunL (Lw : PhaseProductLowerer) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (mode : KMode := .gadget) : KRun :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  { p := p, lay := runLayout σ p (layoutTop RL) none, σ := σ, mode := mode }

/-- A `work`/`data` transform under a cut, kick-form middle where the transform has phase products. -/
def afCutSlotK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope) :
    Option _root_.Shor.HybridCut → QFTSlot
  | none => scaledCT (middleK P t L k s) 1
  | some (.truncated c) => approxCTWith (middleK P t L k s) c
  | some (.leadingBit c) => aqftSlot c
  | some (.classic m) => classicSlot m

/-- A comparator member under a cut, kick-form middle. -/
def afMemberSlotK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) :
    Option ℕ → QFTSlot
  | none => scaledCT (middleK P t L k .qftComparator) 1
  | some c => approxCTWith (middleK P t L k .qftComparator) c

/-- **The AF provider with the declared cuts, in kick form.** -/
def afCutProviderK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun)
    (ctx : ArithmeticContext) (a : _root_.Shor.HybridApproxCT) : SiteProvider :=
  ((afProviderK P t L k ctx).withQFT (afCutSlotK P t L k .qftWork a.t1) (afCutSlotK P t L k .qftData a.t2)
      (afCutSlotK P t L k .qftWork a.t5)).withCmp
    (afMemberSlotK P t L k a.wide) (afMemberSlotK P t L k a.carry) (afMemberSlotK P t L k a.accum)
    (afMemberSlotK P t L k a.low)

/-- The cut core in kick form at a reference context (`ShaveCert.afCutCoreAtL`'s Step-3 decision). -/
def afCutCoreAtLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (mode : KMode := .gadget) : LowGate :=
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    if flag then (afCutProviderK P t Lw (cutRunL Lw σ p inst m mode) ctx a).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
    else (afCutProviderK P t Lw (cutRunL Lw σ p inst m mode) ctx a).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- The flag-carry core in kick form (`ShaveCert.afFlagCoreAtL`). -/
def afFlagCoreAtLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) (mode : KMode := .gadget) : LowGate :=
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (afProviderK P t Lw (cutRunL Lw σ p inst m mode) ctx).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- A measured hybrid of cores `core c ctrl` through `Lw` (`afCutMeasuredHybridL`'s shape). -/
def measuredOfL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) (core : ℕ → ℕ → LowGate) :
    MLowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active (fun j => core (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl) ctrl rounds

/-- A coherent hybrid of cores `core c q` through `Lw`, the exponent inverse QFT in the `qftExponent` scope. -/
def coherentOfLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x) (mode : KMode)
    (core : ℕ → ℕ → LowGate) : LowGate :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active (fun e q => core (inst.a ^ (2 ^ e) % inst.N) q)
    (LowGate.adj (lowerQFTK P t Lw (cutRunL Lw σ p inst m mode) .qftExponent Lay.x hq))

/-- **The measured cut hybrid in kick form.** -/
def afCutMeasuredHybridLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance) (m : ℕ)
    (mode : KMode := .gadget) : MLowGate :=
  measuredOfL Lw inst m (fun c ctrl => afCutCoreAtLK P t Lw σ p a flag inst m c ctrl mode)

/-- **The coherent cut hybrid in kick form.** -/
def afCutCoherentHybridLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x)
    (mode : KMode := .gadget) : LowGate :=
  coherentOfLK P t Lw σ p inst m hq mode (fun c q => afCutCoreAtLK P t Lw σ p a flag inst m c q mode)

/-- **The measured flag hybrid in kick form.** -/
def afFlagMeasuredHybridLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode := .gadget) : MLowGate :=
  measuredOfL Lw inst m (fun c ctrl => afFlagCoreAtLK P t Lw σ p inst m c ctrl mode)

/-- **The coherent flag hybrid in kick form.** -/
def afFlagCoherentHybridLK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes)
    (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x)
    (mode : KMode := .gadget) : LowGate :=
  coherentOfLK P t Lw σ p inst m hq mode (fun c q => afFlagCoreAtLK P t Lw σ p inst m c q mode)

end ShaveKick
end HRSHybrid
end IR

namespace AF
namespace KickCert

open KickForm KickLower KickBoards PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid
  IR.HRSHybrid.ShaveCert Hybrid.AFCut

/-- The cut bound of lane B's statements (per round: `√(2·1600·η) + A`). -/
noncomputable def cutBoundRef (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ) : ℝ :=
  κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
    2 * ((Nat.log2 (2 * inst.N ^ 2) : ℝ) *
      (Real.sqrt (2 * (1600 * Reference.referencePrecision m)) + (cutAllowanceRef Lw a flag inst m : ℝ)))

/-- **Statement (measured cut hybrid, kick form).** -/
def CutHybridMeasuredKickCorrectStmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
        cutBoundRef Lw a flag inst m - 2 * epsOf p (ledgerUnitsM (afCutMeasuredHybridLK P t Lw σ p a flag inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
            ((afCutMeasuredHybridLK P t Lw σ p a flag inst m).eval
              (MState.init (runState Model.qs (cutRunL Lw σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (coherent cut hybrid, kick form).** -/
def CutHybridCoherentKickCorrectStmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
      ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x,
        cutBoundRef Lw a flag inst m - 2 * epsOf p (ledgerUnits (afCutCoherentHybridLK P t Lw σ p a flag inst m hq .ledger)) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afCutCoherentHybridLK P t Lw σ p a flag inst m hq)
            (ψ := runState Model.qs (cutRunL Lw σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (measured flag hybrid, kick form).** -/
def FlagHybridMeasuredKickCorrectStmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) :
    Prop :=
  Lw.policy.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
        Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnitsM (afFlagMeasuredHybridLK P t Lw σ p inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
            ((afFlagMeasuredHybridLK P t Lw σ p inst m).eval
              (MState.init (runState Model.qs (cutRunL Lw σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (coherent flag hybrid, kick form).** -/
def FlagHybridCoherentKickCorrectStmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) :
    Prop :=
  Lw.policy.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
      ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x,
        Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnits (afFlagCoherentHybridLK P t Lw σ p inst m hq .ledger)) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m).x.active)
            (C := afFlagCoherentHybridLK P t Lw σ p inst m hq)
            (ψ := runState Model.qs (cutRunL Lw σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- **Statement (measured cut hybrid peak at 2048, kick form).** -/
def CutHybridMeasuredKickPeak2048StmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      (afCutMeasuredHybridLK P t Lw (leafScopes l) p a flag inst Reference.m2048).peakQubitsFor Lw.policy.negation
          (measuredBaseAtL Lw inst Reference.m2048 ∪
            regQubitSet (cutRunL Lw (leafScopes l) p inst Reference.m2048).lay.cat) =
        4399 + catW f p.W + carW f p.W + 1

/-- **Statement (coherent cut hybrid peak at 2048, kick form).** -/
def CutHybridCoherentKickPeak2048StmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  Lw.policy.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
    ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048).x,
      (afCutCoherentHybridLK P t Lw (leafScopes l) p a flag inst Reference.m2048 hq).peakQubitsFor Lw.policy.negation
          (coherentLiveAtL Lw inst Reference.m2048 ∪
            regQubitSet (cutRunL Lw (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2

/-- **Statement (measured flag hybrid peak at 2048, kick form).** -/
def FlagHybridMeasuredKickPeak2048StmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) :
    Prop :=
  Lw.policy.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      (afFlagMeasuredHybridLK P t Lw (leafScopes l) p inst Reference.m2048).peakQubitsFor Lw.policy.negation
          (measuredBaseAtL Lw inst Reference.m2048 ∪
            regQubitSet (cutRunL Lw (leafScopes l) p inst Reference.m2048).lay.cat) =
        4399 + catW f p.W + carW f p.W + 1

/-- **Statement (coherent flag hybrid peak at 2048, kick form).** -/
def FlagHybridCoherentKickPeak2048StmtL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) :
    Prop :=
  Lw.policy.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
    ∀ hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048).x,
      (afFlagCoherentHybridLK P t Lw (leafScopes l) p inst Reference.m2048 hq).peakQubitsFor Lw.policy.negation
          (coherentLiveAtL Lw inst Reference.m2048 ∪
            regQubitSet (cutRunL Lw (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2

/-! ## The policy board and the tree -/

/-- The cut statements on the policy board (`ofPolicyShaved P`, tree `.bands`) and the tree (`ofTreeShaved P t`). -/
def CutHybridKickStmts (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) : Prop :=
  CutHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) a flag ∧
  CutHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) a flag ∧
  CutHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag ∧
  CutHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P) a flag

def TreeCutHybridKickStmts (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) : Prop :=
  CutHybridMeasuredKickCorrectStmtL P t (ofTreeShaved P t) a flag ∧
  CutHybridCoherentKickCorrectStmtL P t (ofTreeShaved P t) a flag ∧
  CutHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) a flag ∧
  CutHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t) a flag

def FlagHybridKickStmts (P : ShorLoweringPolicy) : Prop :=
  FlagHybridMeasuredKickCorrectStmtL P .bands (ofPolicyShaved P) ∧
  FlagHybridCoherentKickCorrectStmtL P .bands (ofPolicyShaved P) ∧
  FlagHybridMeasuredKickPeak2048StmtL P .bands (ofPolicyShaved P) ∧
  FlagHybridCoherentKickPeak2048StmtL P .bands (ofPolicyShaved P)

def TreeFlagHybridKickStmts (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  FlagHybridMeasuredKickCorrectStmtL P t (ofTreeShaved P t) ∧
  FlagHybridCoherentKickCorrectStmtL P t (ofTreeShaved P t) ∧
  FlagHybridMeasuredKickPeak2048StmtL P t (ofTreeShaved P t) ∧
  FlagHybridCoherentKickPeak2048StmtL P t (ofTreeShaved P t)

end KickCert
end AF
end Shor
