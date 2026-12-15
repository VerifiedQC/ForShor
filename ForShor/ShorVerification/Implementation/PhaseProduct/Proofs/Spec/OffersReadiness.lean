import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec.Readiness

/-!
# Readiness for plans that choose their table per call

`PhaseLoweringReady` (`Spec/Readiness.lean`) asks of every recursive step that the policy
*chose* its table at that step's width (`P.choose (phaseInputSize x z) = some T`). The
width-keyed planner meets that by construction. A tree (`ShorLoweringTree`) chooses a table
per call, so two calls of one width may use different tables, and a tree plan does not meet
it.

The correctness proof only ever uses that fact to learn that the table is admissible, which
holds for every table the policy offers (`ShorLoweringPolicy.Admissible.of_offers`). This file
states the same readiness with `P.Offers T` in place of the choice:

| | asks of a recursive step |
|---|---|
| `SignedStepOK` (upstream) | the policy chose `T` at this width, and the shape facts |
| `SignedStepOffersOK` | `T` is one of the policy's tables, and the same shape facts |
| `signedBy` / `cSignedBy` (ancilla-free route) | the child is ready, and the child's gate acts as the product on the state |

`PhaseLoweringReady.offers` shows that every plan ready in the upstream sense is ready in this
one, so every policy result transfers. Nothing upstream is restated: the width-keyed
planner, `PhaseLoweringPlan.Valid` and everything that reads them are unchanged.
-/

namespace Shor
open Gate
open Operations

/-- `SignedStepOK` with `P.Offers T` in place of the width-keyed choice. -/
def SignedStepOffersOK (P : ShorLoweringPolicy) (x z : ExtReg) (T : ToomCookTable)
    (layout : Gate.PhaseProductLayout x z T.k) : Prop :=
  P.Offers T ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z ∧
    layout.Valid ∧ (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy P.widthRule x z T.ops)

/-- `CSignedStepOK` with `P.Offers T` in place of the width-keyed choice. -/
def CSignedStepOffersOK (P : ShorLoweringPolicy) (ctrl : ℕ) (x z : ExtReg) (T : ToomCookTable)
    (layout : Gate.PhaseProductLayout x z T.k) : Prop :=
  SignedStepOffersOK P x z T layout ∧ layout.ControlDisjoint ctrl

/-- A table the policy chose is a table it offers. -/
theorem SignedStepOK.offers {P : ShorLoweringPolicy} {x z : ExtReg} {T : ToomCookTable}
    {layout : Gate.PhaseProductLayout x z T.k} (h : SignedStepOK P x z T layout) :
    SignedStepOffersOK P x z T layout :=
  ⟨ShorLoweringPolicy.offers_of_choose h.1, h.2⟩

/-- The controlled form of `SignedStepOK.offers`. -/
theorem CSignedStepOK.offers {P : ShorLoweringPolicy} {ctrl : ℕ} {x z : ExtReg}
    {T : ToomCookTable} {layout : Gate.PhaseProductLayout x z T.k}
    (h : CSignedStepOK P ctrl x z T layout) : CSignedStepOffersOK P ctrl x z T layout :=
  ⟨SignedStepOK.offers h.1, h.2⟩

/-- `PhaseLoweringReady` with `SignedStepOffersOK` at every recursive step. -/
noncomputable def PhaseLoweringOffersReady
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
        SignedStepOffersOK P x z T layout ∧
        CleanWorkspaceState qs (initSignedLayoutState layout) (neededWidthsBy P.widthRule x z T.ops) ψ ∧
        readyChild ψ
  | cSignedBase ctrl phi x z => exact fun _ => True
  | cSignedStep ctrl phi x z T layout child readyChild =>
      exact fun ψ =>
        CSignedStepOffersOK P ctrl x z T layout ∧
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
  | signedBy phi x z G child readyChild =>
      exact fun ψ => readyChild ψ ∧ qs.eval G ψ = qs.eval (Gate.SignedPhaseProd phi x z) ψ
  | cSignedBy ctrl phi x z G child readyChild =>
      exact fun ψ => readyChild ψ ∧ qs.eval G ψ = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ

/-- **Bridge.** A plan ready in the upstream sense (every table chosen by width) is ready in
the per-call sense. Every readiness theorem about the width-keyed planner therefore holds for
`PhaseLoweringOffersReady` as well. -/
theorem PhaseLoweringReady.offers
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    [LowerGateClass qs]
    {P : ShorLoweringPolicy}
    {initSize : ℕ}
    {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) :
    ∀ ψ : qs.State, PhaseLoweringReady qs plan ψ → PhaseLoweringOffersReady qs plan ψ := by
  induction plan with
  | id initSize => intro _ _; trivial
  | seq left right ihLeft ihRight =>
      intro ψ h
      exact ⟨ihLeft ψ h.1, ihRight _ h.2⟩
  | H initSize qbit => intro _ _; trivial
  | X initSize qbit => intro _ _; trivial
  | ShiftL initSize r n => intro _ _; trivial
  | ShiftR initSize r n => intro _ _; trivial
  | Negate initSize r => intro _ _; trivial
  | AddScaled initSize dst src negSrc shift => intro _ _; trivial
  | zeroExtend initSize r n => intro _ _; trivial
  | signExtend initSize r n => intro _ _; trivial
  | zeroDealloc initSize r n => intro _ _; trivial
  | signDealloc initSize r n => intro _ _; trivial
  | RadixReverse initSize r m => intro _ _; trivial
  | signedBase phi x z => intro _ _; trivial
  | signedStep phi x z T layout child ihChild =>
      intro ψ h
      exact ⟨SignedStepOK.offers h.1, h.2.1, ihChild ψ h.2.2⟩
  | cSignedBase ctrl phi x z => intro _ _; trivial
  | cSignedStep ctrl phi x z T layout child ihChild =>
      intro ψ h
      exact ⟨CSignedStepOK.offers h.1, h.2.1, ihChild ψ h.2.2⟩
  | signedVia phi x z x' z' child ihChild =>
      intro ψ h
      exact ⟨ihChild ψ h.1, h.2⟩
  | cSignedVia ctrl phi x z x' z' child ihChild =>
      intro ψ h
      exact ⟨ihChild ψ h.1, h.2⟩
  | CNOT initSize c t => intro _ _; trivial
  | Toffoli initSize c₁ c₂ t => intro _ _; trivial
  | signedBy phi x z G child ihChild => intro _ h; exact False.elim h
  | cSignedBy ctrl phi x z G child ihChild => intro _ h; exact False.elim h

end Shor
