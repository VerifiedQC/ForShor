import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Plan
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec.Cleanliness

/-!
# Phase-Product Plan Readiness

`PhaseLoweringReady`: the semantic precondition required to execute a
phase-product lowering plan on a state. Lowering plans contain primitive low
gates and recursive phase-product calls; primitive gates need no semantic
precondition, while recursive nodes require the step's static facts
(`SignedStepOK`), a clean recursive workspace before the child plan runs, and
then readiness for that child plan.
`QFT/Proofs/Lowering/PlanSemantics.lean` uses this definition directly, to
define its own `QFTLoweringReady`.

`PhaseLoweringPlan.Valid` is the state-independent part: every recursive step's
static facts hold. It is what readiness at the zero state amounts to.

The tree route's `signedVia`/`cSignedVia` nodes (run the child on registers that read the
same values) are never produced by the width-keyed planner, so they are never `Valid`; their
readiness asks for the child's readiness and for the two register pairs to agree. The ancilla-free
route's `CNOT`/`Toffoli`/`signedBy`/`cSignedBy` nodes are never `Valid` either; `CNOT`/`Toffoli` are
ready on every state and `signedBy`/`cSignedBy` on none (their readiness is the per-call one). A tree
chooses its tables per call, not by width, so it is checked against the readiness of
`Spec/OffersReadiness.lean`, which asks only that the table be one the policy offers.
-/

namespace Shor
open Gate
open Operations

/-- The static facts a recursive step relies on: the policy chose its table at
this node's width, the table shrinks the operands, the layout is valid, and
every chunk can grow to the width the step needs. The plan does not carry these; the planner's output satisfies
them under the workspace condition (`Policy.signedPlanOf_valid`). -/
def SignedStepOK (P : ShorLoweringPolicy) (x z : ExtReg) (T : ToomCookTable)
    (layout : Gate.PhaseProductLayout x z T.k) : Prop :=
  P.choose (phaseInputSize x z) = some T ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z ∧
    layout.Valid ∧ (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops)

/-- The controlled step's static facts: the uncontrolled ones, and the control
qubit is outside every child register. -/
def CSignedStepOK (P : ShorLoweringPolicy) (ctrl : ℕ) (x z : ExtReg) (T : ToomCookTable)
    (layout : Gate.PhaseProductLayout x z T.k) : Prop :=
  SignedStepOK P x z T layout ∧ layout.ControlDisjoint ctrl

/-- Every recursive step of the plan satisfies its static facts, and every base
case is one where the policy stops. -/
def PhaseLoweringPlan.Valid
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : Prop := by
  induction plan with
  | id initSize => exact True
  | seq left right validLeft validRight => exact validLeft ∧ validRight
  | H initSize qbit => exact True
  | X initSize qbit => exact True
  | ShiftL initSize r n => exact True
  | ShiftR initSize r n => exact True
  | Negate initSize r => exact True
  | AddScaled initSize dst src negSrc shift => exact True
  | zeroExtend initSize r n => exact True
  | signExtend initSize r n => exact True
  | zeroDealloc initSize r n => exact True
  | signDealloc initSize r n => exact True
  | RadixReverse initSize r m => exact True
  | signedBase phi x z => exact P.Stops (phaseInputSize x z) (fun T => nextSignedWidthBy P.widthRule x z T.ops)
  | signedStep phi x z T layout child validChild =>
      exact SignedStepOK P x z T layout ∧ validChild
  | cSignedBase ctrl phi x z => exact P.Stops (phaseInputSize x z) (fun T => nextSignedWidthBy P.widthRule x z T.ops)
  | cSignedStep ctrl phi x z T layout child validChild =>
      exact CSignedStepOK P ctrl x z T layout ∧ validChild
  | signedVia phi x z x' z' child validChild => exact False
  | cSignedVia ctrl phi x z x' z' child validChild => exact False
  | CNOT initSize c t => exact False
  | Toffoli initSize c₁ c₂ t => exact False
  | signedBy phi x z G child validChild => exact False
  | cSignedBy ctrl phi x z G child validChild => exact False

/-- Semantic precondition required to execute a phase-product lowering plan on a state. -/
noncomputable def PhaseLoweringReady
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) :
    qs.State → Prop := by
  induction plan with
  | id initSize => exact fun _ => True
  | seq left right readyLeft readyRight =>
      exact fun ψ => readyLeft ψ ∧
        readyRight (LowerGateClass.evalL (qs := qs) (lowerGateRec left) ψ)
  | H initSize qbit => exact fun _ => True
  | X initSize qbit => exact fun _ => True
  | ShiftL initSize r n => exact fun _ => True
  | ShiftR initSize r n => exact fun _ => True
  | Negate initSize r => exact fun _ => True
  | AddScaled initSize dst src negSrc shift => exact fun _ => True
  | zeroExtend initSize r n => exact fun _ => True
  | signExtend initSize r n => exact fun _ => True
  | zeroDealloc initSize r n => exact fun _ => True
  | signDealloc initSize r n => exact fun _ => True
  | RadixReverse initSize r m => exact fun _ => True
  | signedBase phi x z => exact fun _ => True
  | signedStep phi x z T layout child readyChild =>
      exact fun ψ =>
        SignedStepOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        readyChild ψ
  | cSignedBase ctrl phi x z => exact fun _ => True
  | cSignedStep ctrl phi x z T layout child readyChild =>
      exact fun ψ =>
        CSignedStepOK P ctrl x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        readyChild ψ
  | signedVia phi x z x' z' child readyChild =>
      exact fun ψ =>
        readyChild ψ ∧
        CleanClosure (fun b : qs.Basis => extToInt x' b = extToInt x b ∧ extToInt z' b = extToInt z b) ψ
  | cSignedVia ctrl phi x z x' z' child readyChild =>
      exact fun ψ =>
        readyChild ψ ∧
        CleanClosure (fun b : qs.Basis => extToInt x' b = extToInt x b ∧ extToInt z' b = extToInt z b) ψ
  | CNOT initSize c t => exact fun _ => True
  | Toffoli initSize c₁ c₂ t => exact fun _ => True
  | signedBy phi x z G child readyChild => exact fun _ => False
  | cSignedBy ctrl phi x z G child readyChild => exact fun _ => False

end Shor
