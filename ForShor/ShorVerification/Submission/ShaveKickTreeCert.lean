import ForShor.ShorVerification.Submission.ShaveKickCert
import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid

/-!
# The tree boards in kick form: circuits and certificate statements (lane K, #27k and the tree J5)

`.grow` offers kick leaves and `catalyticB2` on the tree boards (`ofTreeShaved P t`). These are the tree twins of
`ShaveKickBoards` / `IR.HRSHybrid.ShaveKick` / `ShaveKickCert`:
* J5: `j5TreeCoherentK` (with `KickBoards.j5TreeSemiclassicalK`) and the runs;
* the AF hybrid: `treeHybridRun`, `afTreeCoreAtK`, `afTreeMeasuredHybridK`, `afTreeCoherentHybridK` (the tree's
  `afProviderK P t`);
* statements: `J5Tree{Semiclassical,Coherent}KickCorrectStmt`, `TreeHybrid{Measured,Coherent}KickCorrectStmt`, and the
  2048 peaks, each the policy-board statement with `ofTreeShaved P t` (the non-kick tree peaks equal the policy ones:
  `j5TreeCoherentPeak2048`, `tree_peak`). `Prop` definitions only; cells in `Emit/Tests/ShaveKickTree.lean`.
-/

namespace Shor
namespace AF
namespace KickBoards

open KickLower PhaseProductLowerer

/-- **The tree's coherent J5 circuit in kick form**, given the lowering workspace of the upstream gate. -/
def j5TreeCoherentK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    {inst : ShorOrderFindingInstance} {m : ℕ} (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) (mode : KMode := .gadget) : LowGate :=
  let L := ofTreeShaved P t
  let RL := ReferenceAF.allocateLayout L inst m
  lowerGateK P t L (j5Run σ p RL mode) 1 (j5Classifier RL) h.gate hws

def j5TreeSemiclassicalRun (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) : KRun :=
  j5Run σ p (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)

def j5TreeCoherentRun (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) : KRun :=
  j5Run σ p (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m)

end KickBoards
end AF

namespace IR
namespace HRSHybrid
namespace ShaveKick

open Hybrid Hybrid.AFProvider ArithmeticAQFT Reference AF AF.KickLower AF.KickBoards

/-- The tree hybrid run: catalyst and carries above the tree's reference layout, the transient fresh above them. -/
def treeHybridRun (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode := .gadget) : KRun :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m
  { p := p, lay := runLayout σ p (layoutTop RL) none, σ := σ, mode := mode }

/-- The tree's printed core in kick form (`ShaveCert.afTreeCoreAt` with `afProviderK P t`). -/
def afTreeCoreAtK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) (mode : KMode := .gadget) : LowGate :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (afProviderK P t Lw (treeHybridRun P t σ p inst m mode) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The measured tree AF hybrid in kick form.** -/
def afTreeMeasuredHybridK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode := .gadget) : MLowGate :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl mode) ctrl rounds

/-- **The coherent tree AF hybrid in kick form**: the exponent inverse QFT in the `qftExponent` scope. -/
def afTreeCoherentHybridK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hq : (PhaseProductLowerer.ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).x)
    (mode : KMode := .gadget) : LowGate :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afTreeCoreAtK P t σ p inst m (inst.a ^ (2 ^ e) % inst.N) q mode)
    (LowGate.adj (lowerQFTK P t Lw (treeHybridRun P t σ p inst m mode) .qftExponent Lay.x hq))

end ShaveKick
end HRSHybrid
end IR

namespace AF
namespace KickCert

open KickForm KickLower KickBoards PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- (tree `t`)  **Statement (J5, semiclassical, kick form).** -/
def J5TreeSemiclassicalKickCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, KickSizeOK inst m →
        let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m
        Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnitsM (j5TreeSemiclassicalK P t σ p inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active)
            ((j5TreeSemiclassicalK P t σ p inst m).eval
              (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis)))))

/-- (tree `t`)  **Statement (J5, coherent, kick form).** For every AF layout and lowering workspace of the upstream gate. -/
def J5TreeCoherentKickCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance), KickSizeOK inst m → ∀ (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst m)
        (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnits (j5TreeCoherentK P t σ p h hws .ledger)) ≤
          probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (ReferenceAF.x (ofTreeShaved P t) inst m).active) (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (ReferenceAF.x (ofTreeShaved P t) inst m).active)
            (C := j5TreeCoherentK P t σ p h hws)
            (ψ := runState qs (j5TreeCoherentRun P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))

/-- (tree `t`)  **Statement (the AF hybrid, measured, kick form).** Odd moduli (the hybrid's comparator). -/
def TreeHybridMeasuredKickCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnitsM (afTreeMeasuredHybridK P t σ p inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
            ((afTreeMeasuredHybridK P t σ p inst m).eval
              (MState.init (runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- (tree `t`)  **Statement (the AF hybrid, coherent, kick form).** -/
def TreeHybridCoherentKickCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
      ∀ hq : (ofTreeShaved P t).QFTReserveOK
          (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x,
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnits (afTreeCoherentHybridK P t σ p inst m hq .ledger)) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            (C := afTreeCoherentHybridK P t σ p inst m hq)
            (ψ := runState Model.qs (treeHybridRun P t σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))

/-! ## Peaks at 2048 (P-AF17) -/

/-- (tree `t`)  **Statement (J5 semiclassical, 2048, one-qubit negation).** -/
def J5TreeSemiclassicalKickPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let L := ofTreeShaved P t
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
      let k := j5Run (leafScopes l) p RL
      (j5TreeSemiclassicalK P t (leafScopes l) p inst Reference.m2048).peakQubitsFor P.negation
          (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
            RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat) =
        8796 + catW f p.W + max 3 (2 + carW f p.W)

/-- (tree `t`)  **Statement (J5 coherent, 2048, one-qubit negation).** -/
def J5TreeCoherentKickPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance), Is2048Bit inst.N →
    ∀ (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
      (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate),
      (j5TreeCoherentK P t (leafScopes l) p h hws).peakQubitsFor P.negation
          (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
            regQubitSet (j5TreeCoherentRun P t (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 8795 + catW f p.W + max 3 (2 + carW f p.W)

/-- (tree `t`)  The measured hybrid's base (`hybridBase` of the printed context, as P-AF14's measured peak). -/
def measuredBaseKTree (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lw := ofTreeShaved P t
  hybridBase (refContextL Lw inst m 1 (PhaseProductLowerer.Reference.referenceControl Lw inst m))

/-- (tree `t`)  **Statement (the AF hybrid, measured, 2048).** The controlled sites hold the fresh transient. -/
def TreeHybridMeasuredKickPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      (afTreeMeasuredHybridK P t (leafScopes l) p inst Reference.m2048).peakQubitsFor P.negation
          (measuredBaseKTree P t inst Reference.m2048 ∪
            regQubitSet (treeHybridRun P t (leafScopes l) p inst Reference.m2048).lay.cat) =
        4399 + catW f p.W + carW f p.W + 1

/-- (tree `t`)  **Statement (the AF hybrid, coherent, 2048).** From P-AF14's live set plus the catalyst: the exponent inverse
QFT's twiddle window (2 extension bits and the carries) is the peak. -/
def TreeHybridCoherentKickPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
    ∀ hq : (ofTreeShaved P t).QFTReserveOK
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x,
      (afTreeCoherentHybridK P t (leafScopes l) p inst Reference.m2048 hq).peakQubitsFor P.negation
          (IR.HRSHybrid.ShaveCert.coherentLiveAtTree P t inst Reference.m2048 ∪
            regQubitSet (treeHybridRun P t (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2

end KickCert
end AF
end Shor
