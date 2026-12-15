import ForShor.ShorVerification.Implementation.AF.Quotient.Ops
import ForShor.ShorVerification.Implementation.AF.Quotient.KickQ
import ForShor.ShorVerification.Submission.ShaveKickBoards
import ForShor.ShorVerification.Implementation.Reference.Standard.Statement

/-!
# The quotient-stream board as a Lean circuit: surgery on J5's certified lowered circuit (lane Q, Q-G)

A lowered semiclassical round of J5 is the lowering of `CmodMulInPlaceCore`, `U1 ;; (U2 ;; (U3 ;; (U4 ;; U5)))`. The
lowering keeps `;;`, so the round is a `LowGate.seq` chain of the five lowered steps. The quotient-stream board is
that circuit with Steps 3 and 4 of **every** round replaced by the W1 lists `toLow (step3 ++ step4)`, on the layout's
`dataCarry`, `work` and `flag`, with `valid`, `greater` and `index` at `F, F+1, F+2, …`. Two consequences:
* Steps 1, 2 and 5, their QFTs and every phase product are J5's own gates, in plain form (`j5Semiclassical`) or in
  kick form (`j5SemiclassicalK`, lane K). Nothing is re-lowered, and no workspace proof is needed.
* The scratch register is no longer touched. It stays in J5's layout but is idle; the peak is taken over the qubits
  the circuit uses.
* Step 4's clean qubits (`valid`, `greater`, the index) sit in `zeroExtend` / `zeroDealloc` windows
  (`KickLower.inWindow`): they are live only while Step 4 runs, as the carries are only inside a kick. The printed
  round has the same windows (`AFSym.Quotient.step4Windowed`).

Cells: `Emit/Tests/ShaveQuotientCircuit.lean`. They check that every round has the five-step shape, that the
printed quotient documents' measured schedules agree with these circuits (policy and tree), and the kick form.
Statements (P-Q4, P-Q5): `QuotientSemiclassicalCorrectStmt`, `QuotientPeak2048Stmt` and their kick and tree twins.
-/

namespace Shor
namespace AF
namespace Quotient

open PhaseProductLowerer

/-- A lowered round's five steps, if it has the shape `U1 ;; (U2 ;; (U3 ;; (U4 ;; U5)))`. -/
def roundSplit : LowGate → Option (LowGate × LowGate × LowGate × LowGate × LowGate)
  | .seq u1 (.seq u2 (.seq u3 (.seq u4 u5))) => some (u1, u2, u3, u4, u5)
  | _ => none

/-- Steps 3 and 4 of one lowered round replaced by `w`. A round without the shape is left as is; the cells check
that there is none. -/
def replace34 (w u : LowGate) : LowGate :=
  match roundSplit u with
  | some (u1, u2, _, _, u5) => .seq u1 (.seq u2 (.seq w u5))
  | none => u

/-- `replace34` on every round of a lowered semiclassical schedule
(`readoutRounds`: `… ;; (H c ;; (U j ;; (ffPhase c j ;; …)))`). -/
def qSurgery (w : LowGate) : MLowGate → MLowGate
  | .seq a (.seq (.unitary h) (.seq (.unitary u) (.seq (.ffPhase c j) b))) =>
      .seq (qSurgery w a) (.seq (.unitary h) (.seq (.unitary (replace34 w u)) (.seq (.ffPhase c j) b)))
  | .seq a b => .seq (qSurgery w a) (qSurgery w b)
  | g => g

/-- The number of rounds `qSurgery` rewrites, and how many of them have the five-step shape. -/
def roundCount : MLowGate → ℕ × ℕ
  | .seq a (.seq (.unitary _) (.seq (.unitary u) (.seq (.ffPhase _ _) _))) =>
      let r := roundCount a
      (r.1 + 1, r.2 + (if (roundSplit u).isSome then 1 else 0))
  | .seq a b => let r := roundCount a; let s := roundCount b; (r.1 + s.1, r.2 + s.2)
  | _ => (0, 0)

/-- The W1 Steps 3–4 on a layout: `dataCarry`, `work`, `flag`, and `valid, greater, index` from `F`. -/
def w1On (N : ℕ) (dataCarry work : List ℕ) (flag F : ℕ) : List QOp :=
  step3 N dataCarry work flag ++
    step4 N dataCarry work flag F (F + 1) ((List.range (indexWidth work.length)).map (· + (F + 2)))

/-- **W1 as gates**: Step 3, then Step 4 inside the windows of `valid`, `greater` and the index. -/
def w1Low (N : ℕ) (dataCarry work : List ℕ) (flag F : ℕ) : LowGate :=
  let ib := indexWidth work.length
  .seq (toLow (step3 N dataCarry work flag))
    (KickLower.inWindow (Reg.interval F 1) (KickLower.inWindow (Reg.interval (F + 1) 1)
      (KickLower.inWindow (Reg.interval (F + 2) ib)
        (toLow (step4 N dataCarry work flag F (F + 1) ((List.range ib).map (· + (F + 2))))))))

/-- W1 on the AF reference layout of `L` at `(inst, m)`. -/
def w1Ref (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) : LowGate :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  w1Low inst.N (RL.data.grow 1).active.qubits RL.work.active.qubits RL.flag F

/-- **The quotient-stream semiclassical board** (policy): J5's certified semiclassical circuit with Steps 3–4 = W1. -/
def quotientSemiclassical (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m F : ℕ) : MLowGate :=
  qSurgery (w1Ref (ofPolicyShaved P) inst m F) (ReferenceAF.j5Semiclassical P inst m)

/-- The tree board: the same surgery on the tree's J5 circuit (`ofTreeShaved P t`). -/
def quotientTreeSemiclassical (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance)
    (m F : ℕ) : MLowGate :=
  qSurgery (w1Ref (ofTreeShaved P t) inst m F) (ReferenceAF.j5TreeSemiclassical P t inst m)

/-- **The quotient-stream board in kick form** (lane K's scopes on Steps 1, 2, 5 and the data/work QFTs). -/
def quotientSemiclassicalK (P : ShorLoweringPolicy) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (mode : KickLower.KMode := .gadget) : MLowGate :=
  qSurgery (w1Ref (ofPolicyShaved P) inst m F) (KickBoards.j5SemiclassicalK P σ p inst m mode)

def quotientTreeSemiclassicalK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KickLower.KScopes)
    (p : KickLower.KParams) (inst : ShorOrderFindingInstance) (m F : ℕ) (mode : KickLower.KMode := .gadget) : MLowGate :=
  qSurgery (w1Ref (ofTreeShaved P t) inst m F) (KickBoards.j5TreeSemiclassicalK P t σ p inst m mode)

/-- The quotient board's base set: control, `dataCarry`, work, flag (no scratch). -/
def quotientBaseSet (c : ℕ) (y work : ExtReg) (flag : ℕ) : Finset ℕ :=
  {c} ∪ regQubitSet (y.grow 1).active ∪ regQubitSet work.active ∪ {flag}

/-! ## Statements (P-Q4; Props only) -/

/-- **Statement (P-Q4).** The quotient-stream board's order-finding success bound, as `J5SemiclassicalCorrectStmt`.
The persistent W1 qubits lie above the layout (`F` past every qubit `j5Semiclassical` uses) and start at zero. -/
def QuotientSemiclassicalCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance) (F : ℕ), inst.N % 2 = 1 →
        (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch.ownedQubits ++
            [(PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).flag], q < F) →
        _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            (ord inst.a inst.N inst.coprime)
            (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            ((quotientSemiclassical P inst m F).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))

/-- **Statement (P-Q4, tree).** The tree board's success bound, as `QuotientSemiclassicalCorrectStmt` through
`ofTreeShaved P t`. -/
def QuotientTreeSemiclassicalCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance) (F : ℕ), inst.N % 2 = 1 →
        (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.ownedQubits ++
            (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch.ownedQubits ++
            [(PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).flag], q < F) →
        _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            (ord inst.a inst.N inst.coprime)
            (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            ((quotientTreeSemiclassical P t inst m F).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))

/-- The qubits the W1 persistent registers must avoid: every qubit of J5's semiclassical layout. -/
def layoutQubits (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : List ℕ :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  RL.data.ownedQubits ++ RL.work.ownedQubits ++ RL.x.ownedQubits ++ RL.scratch.ownedQubits ++ [RL.flag]

/-- **Statement (P-Q4).** The quotient-stream board's peak at n = 2048: 4,412 = 1 + 2,049 + 2,347 + 1 + 14 over the
base {control, dataCarry, work, flag}, every policy whose J5 sites peak at +0 (the AF lowerer) and every odd 2048-bit N. -/
def QuotientPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
    (∀ q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048, q < F) →
    (quotientSemiclassical P inst _root_.Shor.Reference.m2048 F).peakQubitsFor (ofPolicyShaved P).policy.negation
      (quotientBaseSet (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048)
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048).flag) = 4412

/-- **Statement (P-Q4, tree).** The tree board's peak at n = 2048: 4,412, as `QuotientPeak2048Stmt`. -/
def QuotientTreePeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible → ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
    (∀ q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048, q < F) →
    (quotientTreeSemiclassical P t inst _root_.Shor.Reference.m2048 F).peakQubitsFor (ofTreeShaved P t).policy.negation
      (quotientBaseSet (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst _root_.Shor.Reference.m2048)
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048).flag) = 4412

/-- The four kick-form quotient-stream profiles: catalytic data and/or work families (AF-B2r, automatic threshold). -/
def kickProfiles : List _root_.Shor.FullRunDesign :=
  [.quotientCatalytic, .quotientBandedDataCatalyticWork, .quotientFallbackDataCatalyticWork, .quotientStep2Fallback]

/-- A profile's kick scopes under the template's primitive and leaf: only its catalytic families are kicked. -/
def profileScopes (d : _root_.Shor.FullRunDesign) : KickLower.KScopes :=
  KickLower.KScopes.ofDecl false .rossSelinger .defaultLeaf d

/-- **Statement (P-Q5).** The kick-form quotient board's peak at n = 2048 is `kickQ2048 W` over the base
{control, dataCarry, work, flag} and the catalyst: each kick profile, every gradient `4 ≤ W ≤ 64`, every odd
2048-bit N, with W1's qubits from `F` above the layout and the catalyst-class qubits. -/
def QuotientSemiclassicalKickPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ d ∈ kickProfiles, ∀ (p : KickLower.KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
      let L := ofPolicyShaved P
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst _root_.Shor.Reference.m2048
      let k := KickBoards.j5Run (profileScopes d) p RL
      (∀ q ∈ layoutQubits L inst _root_.Shor.Reference.m2048 ++ k.lay.cat.qubits ++ k.lay.car.qubits, q < F) →
      (quotientSemiclassicalK P (profileScopes d) p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation
          (quotientBaseSet (PhaseProductLowerer.Reference.referenceControl L inst _root_.Shor.Reference.m2048)
            RL.data RL.work RL.flag ∪ regQubitSet k.lay.cat) = kickQ2048 p.W

/-- **Statement (P-Q5, tree).** The same through the tree lowerer. -/
def QuotientTreeSemiclassicalKickPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible → P.negation = .oneQubit →
    ∀ d ∈ kickProfiles, ∀ (p : KickLower.KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
      let L := ofTreeShaved P t
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst _root_.Shor.Reference.m2048
      let k := KickBoards.j5Run (profileScopes d) p RL
      (∀ q ∈ layoutQubits L inst _root_.Shor.Reference.m2048 ++ k.lay.cat.qubits ++ k.lay.car.qubits, q < F) →
      (quotientTreeSemiclassicalK P t (profileScopes d) p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation
          (quotientBaseSet (PhaseProductLowerer.Reference.referenceControl L inst _root_.Shor.Reference.m2048)
            RL.data RL.work RL.flag ∪ regQubitSet k.lay.cat) = kickQ2048 p.W

end Quotient
end AF
end Shor
