import ForShor.ShorVerification.Implementation.AF.KickCert
import ForShor.ShorVerification.Submission.ShaveKickBoards
import ForShor.Extensions.HRSHybrid.ShaveKick
import ForShor.Extensions.HRSHybrid.ShaveCoherentPeak
import ForShor.Emit.Reflect.AFKickDoc
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The whole-circuit kick certificates and peaks (K5: P-AF16, P-AF17; lane K)

`Prop` definitions only. For every kick-form board configuration:

* **correctness (P-AF16; restated for P-AF16r: `KickSizeOK` (T1), the transient on the scratch (T5)):** the circuit, started on the all-zero ket with the catalyst in its gradient state
  (`runState`), meets the reference program's declared bound **minus `2 ε`**, where `ε` is the run's rounding
  ledger in radians (`epsOf p (ledger units of the ledger-mode circuit)`: every kick the circuit executes, counted by
  the same board function in `KMode.ledger`). With no kick (`σ ≡ none`) or AF-B3 only, `ε = 0`, which is P-AF12 /
  P-AF13's certificate. The catalyst's preparation is not in Lean (the state is assumed exact; its cost is priced);
* **qubits (P-AF17):** the board-convention peak at 2048, counted from the board's base registers plus the
  resident catalyst. Carries and a fresh transient are live only inside their windows (`KickLower.inWindow`), so the
  figures follow BUILD_SCOPE §1b's window rule. The statements fix the forms and leave `W` free.

| board | correctness | peak at 2048 (catalyst `c`, carries `r`) |
|---|---|---|
| PP (AfPp2048) | `ProdApproxStmt` (product level) | `PPKick2048Stmt`: `ppKick`'s `Q` (4,152 b2u; 4,162 cma 25e-5) |
| J5 semiclassical | `J5SemiclassicalKickCorrectStmt` | `J5SemiclassicalKickPeak2048Stmt`: `8796 + c + max 3 (2 + r)` |
| J5 coherent | `J5CoherentKickCorrectStmt` | `J5CoherentKickPeak2048Stmt`: `xW + 8795 + c + max 3 (2 + r)` |
| hybrid measured | `HybridMeasuredKickCorrectStmt` (odd `N`) | `HybridMeasuredKickPeak2048Stmt`: `4399 + c + r + 1` |
| hybrid coherent | `HybridCoherentKickCorrectStmt` (odd `N`) | `HybridCoherentKickPeak2048Stmt`: `xW + 4398 + c + r + 2` |

At the published parameters these are 12,980 / 12,984 (b = 47 / W = 47), 8,888 / 8,892 (48), 4,492 / 4,496 (49) and
8,587 / 8,591 (49) (B2B3 §3b).
-/

namespace Shor
namespace AF
namespace KickCert

open KickForm KickLower KickBoards PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- The catalyst state of a run on the basis state `b`: the gradient when some scope is AF-B2r, its low `W − 3`
qubits when the run kicks AF-B2u only, the bare ket otherwise. -/
noncomputable def runState (qs : QSemantics) [RegEncoding qs.Basis] (k : KRun) (b : qs.Basis) : qs.State :=
  if k.σ.anyB2r then Kick.gradient qs k.p.W k.lay.cat b
  else if KScope.all.any (fun s => k.σ s == some .b2u) then Kick.gradientLow qs k.p.W k.lay.cat b
  else qs.ket b

/-- The gradient a run may use (every form, every scope assignment: `σ` is free). -/
def ScopesOK (_σ : KScopes) (p : KParams) : Prop := 4 ≤ p.W ∧ p.W ≤ 64

/-- T1 at the board level: every register of the run is narrower than AF-B2u's threshold `2^30` (2048 bits: by far). -/
def KickSizeOK (inst : ShorOrderFindingInstance) (m : ℕ) : Prop := inst.N < 2 ^ 2 ^ 20 ∧ m < 2 ^ 2 ^ 20

/-- **Statement (P-AF16r, T5: the transient's host).** Every qubit of the Step-3/4 scratch is outside the support of
Steps 1, 2 and 5, and Steps 3 and 4 return the scratch (zero, with its spare qubit) on every basis state where the
comparator's preconditions hold. So the scratch's first qubit (`KickBoards.scratchHost`) is clean at every controlled
site of the upstream (and so of the printed) circuit on its whole support. The flag is not (T5; `lanes/K/t5`). -/
def ScratchHostStmt : Prop :=
  ∀ (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag), ModMulCoreLayout data work flag ctrl →
    ctrl ∉ scratch.ownedQubits →
      (∀ q ∈ scratch.ownedQubits,
        q ∉ (step1 c N ctrl data work hw).qubitSupport ∧ q ∉ (step2 N data work hw).qubitSupport ∧
          q ∉ (step5 (step5Constant c N) N ctrl data work hw).qubitSupport) ∧
      ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (b : qs.Basis),
        (data.grow 1).FreshFor 1 b → work.FreshFor 1 b → RegEncoding.toNat scratch.active b = 0 →
        scratch.FreshFor 1 b →
          ∃ b' : qs.Basis,
            qs.eval (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4) (qs.ket b) =
              qs.ket b' ∧
            RegEncoding.toNat scratch.active b' = 0 ∧ scratch.FreshFor 1 b' ∧ (data.grow 1).FreshFor 1 b' ∧
            work.FreshFor 1 b'

/-! ## Correctness (P-AF16) -/

/-- **Statement (J5, semiclassical, kick form).** -/
def J5SemiclassicalKickCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, KickSizeOK inst m →
        let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
        Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnitsM (j5SemiclassicalK P σ p inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active)
            ((j5SemiclassicalK P σ p inst m).eval
              (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis)))))

/-- **Statement (J5, coherent, kick form).** For every AF layout and lowering workspace of the upstream gate. -/
def J5CoherentKickCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance), KickSizeOK inst m → ∀ (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m)
        (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnits (j5CoherentK P σ p h hws .ledger)) ≤
          probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active) (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
            (C := j5CoherentK P σ p h hws)
            (ψ := runState qs (j5CoherentRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))

/-- **Statement (the AF hybrid, measured, kick form).** Odd moduli (the hybrid's comparator). -/
def HybridMeasuredKickCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnitsM (afMeasuredHybridK P σ p inst m .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
            ((afMeasuredHybridK P σ p inst m).eval
              (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (the AF hybrid, coherent, kick form).** -/
def HybridCoherentKickCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 → KickSizeOK inst m →
      ∀ hq : (ofPolicyShaved P).QFTReserveOK
          (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x,
        Reference.referenceSuccessProbabilityAt m inst.N - 2 * epsOf p (ledgerUnits (afCoherentHybridK P σ p inst m hq .ledger)) ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            (C := afCoherentHybridK P σ p inst m hq)
            (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis)))

/-! ## Peaks at 2048 (P-AF17) -/

/-- The scopes of a `uniform` (AF-B2u) or `cma` (AF-B2r) leaf with no full-run design: every scope kicked. -/
def leafScopes (l : PhaseLeaf) : KScopes := KScopes.ofDecl false .rossSelinger l {}

/-- **Statement (PP board, AfPp2048).** At two 2048-bit operands, the printed choice's circuit peaks at its `Q`. -/
def PPKick2048Stmt : Prop :=
  ∀ (prim : PrimitiveSynthesis) (l : PhaseLeaf) (k : KickDoc.PPKick) (p : KParams),
    KickDoc.ppKick PolicySubmission.Policies.AfPp2048.policy.policy .bands prim l 2048 = some k →
    k.p = some p →
      (lowerPhaseProductK PolicySubmission.Policies.AfPp2048.policy.policy .bands (k.form.realisation p k.lay)
          (k.form.config p k.lay.t) (1 / 3) (ExtReg.ofReg (Reg.interval 0 2048))
          (ExtReg.ofReg (Reg.interval 2048 2048))).peakQubitsFor
          PolicySubmission.Policies.AfPp2048.policy.policy.negation
          (regQubitSet (Reg.interval 0 4096) ∪ regQubitSet k.lay.cat) = k.Q

/-- The carries and catalyst widths of a form at `W` (`runLayout`). -/
def catW (f : Form) (W : ℕ) : ℕ := match f with | .b2r _ => W | .b2u => W - 3 | .b3 => 0
def carW (f : Form) (W : ℕ) : ℕ := match f with | .b2r _ => W - 2 | .b2u => W - 3 | .b3 => 0

/-- The leaves the full-board peaks are stated for, and their form. -/
def LeafForm (l : PhaseLeaf) (f : Form) : Prop :=
  (l = .uniform ∧ f = .b2u) ∨ (∃ c k r, l = .cma c k r ∧ f = .b2r (k.getD 0))

/-- **Statement (J5 semiclassical, 2048, one-qubit negation).** -/
def J5SemiclassicalKickPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let L := ofPolicyShaved P
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
      let k := j5Run (leafScopes l) p RL
      (j5SemiclassicalK P (leafScopes l) p inst Reference.m2048).peakQubitsFor P.negation
          (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
            RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat) =
        8796 + catW f p.W + max 3 (2 + carW f p.W)

/-- **Statement (J5 coherent, 2048, one-qubit negation).** -/
def J5CoherentKickPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance), Is2048Bit inst.N →
    ∀ (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
      (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate),
      (j5CoherentK P (leafScopes l) p h hws).peakQubitsFor P.negation
          (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
            regQubitSet (j5CoherentRun P (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 8795 + catW f p.W + max 3 (2 + carW f p.W)

/-- The measured hybrid's base (`hybridBase` of the printed context, as P-AF14's measured peak). -/
def measuredBaseK (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lw := ofPolicyShaved P
  hybridBase (refContextL Lw inst m 1 (PhaseProductLowerer.Reference.referenceControl Lw inst m))

/-- **Statement (the AF hybrid, measured, 2048).** The controlled sites hold the fresh transient. -/
def HybridMeasuredKickPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      (afMeasuredHybridK P (leafScopes l) p inst Reference.m2048).peakQubitsFor P.negation
          (measuredBaseK P inst Reference.m2048 ∪
            regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat) =
        4399 + catW f p.W + carW f p.W + 1

/-- **Statement (the AF hybrid, coherent, 2048).** From P-AF14's live set plus the catalyst: the exponent inverse
QFT's twiddle window (2 extension bits and the carries) is the peak. -/
def HybridCoherentKickPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (l : PhaseLeaf) (f : Form) (p : KParams), LeafForm l f → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
    ∀ hq : (ofPolicyShaved P).QFTReserveOK
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x,
      (afCoherentHybridK P (leafScopes l) p inst Reference.m2048 hq).peakQubitsFor P.negation
          (IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 ∪
            regQubitSet (hybridRun P (leafScopes l) p inst Reference.m2048).lay.cat) =
        Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2

end KickCert
end AF
end Shor
