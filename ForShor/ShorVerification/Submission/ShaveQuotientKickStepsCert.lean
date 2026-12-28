import ForShor.ShorVerification.Submission.ShaveQuotientKickCert

/-!
# P-Q5s: the quotient board with a kick leaf or primitive (lane Q; statements only)

Owner ruling 2026-12-13 (PREAUDIT_DL18 M1, group 4): a quotient-stream profile beside a kick-form leaf or primitive.
The board is still `AF.Quotient.quotientSemiclassicalK`, now with the declaration's own scopes
(`KickLower.KScopes.ofDecl false prim l d`): Steps 1 and 5, and Step 2 unless overridden, take the leaf's or primitive's form
(`stepsForm`), as does every non-catalytic family, and catalytic families are AF-B2r at the automatic threshold.

* **Correctness** (`QuotientSemiclassicalKickCorrectAnyStmt`, and the tree's): P-Q5 C1 without `familiesOnly`, for
  every scope set.
* **Peak** (`QuotientSemiclassicalKickStepsPeak2048Stmt`, and the tree's): Steps 1 and 5 are controlled, so a
  kicked Step 1 or 5 runs the transient, hosted on the scratch's first qubit (`KickBoards.j5Run`). The quotient
  board's base set has no scratch, so the transient adds one qubit. The law is `kickStepsQ2048 σ W`:
  `4,399 + catalyst + max 14 (2 + carries)`, with catalyst and carries from `runLayout`.
  - From the base set, the catalyst and the transient, the peak **is** the law.
  - From the printed base set and the catalyst, the transient not yet live, the peak is **at most** the law.
-/

namespace Shor
namespace AF
namespace Quotient

open KickLower KickBoards KickCert PhaseProductLowerer

/-- The five quotient-stream designs (`FullRunDesign.qualified`). -/
def quotientDesigns : List FullRunDesign :=
  [.quotientExact, .quotientCatalytic, .quotientBandedDataCatalyticWork, .quotientFallbackDataCatalyticWork,
    .quotientStep2Fallback]

/-- The form a declaration's leaf or primitive puts on the full board's steps, when this certificate covers it:
`KickForm.formOf`, except AF-B3. An `adaptiveB3` primitive kicks the full run in AF-B3 (`KScopes.ofDecl_b3_full`),
a form the quotient-stream step statements here do not cover, so `none` keeps it out of them. -/
def stepsForm (prim : PrimitiveSynthesis) (l : PhaseLeaf) : Option KickForm.Form :=
  match KickForm.formOf (PhaseLeaf.effectivePrimitive prim l) l with
  | some .b3 => none
  | f => f

/-- The run's catalyst width (`runLayout`): `W` with an AF-B2r scope, else `W − 3`. -/
def stepsCat (σ : KScopes) (W : ℕ) : ℕ := if σ.anyB2r then W else W - 3

/-- The run's carry width (`runLayout`): `W − 2` with an AF-B2r scope, else `W − 3`. -/
def stepsCar (σ : KScopes) (W : ℕ) : ℕ := if σ.anyB2r then W - 2 else W - 3

/-- The law at n = 2048: the base 4,398, the transient, the catalyst, and the larger of Step 4's window (14) and a
kicked twiddle's (2 extension bits and the carries). -/
def kickStepsQ2048 (σ : KScopes) (W : ℕ) : ℕ := 4399 + stepsCat σ W + max 14 (2 + stepsCar σ W)

/-- **Statement (P-Q5s, policy correctness).** `QuotientSemiclassicalKickCorrectStmt` for every scope set. -/
def QuotientSemiclassicalKickCorrectAnyStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance) (F : ℕ), inst.N % 2 = 1 → KickSizeOK inst m →
        let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
        W1Above (ofPolicyShaved P) (j5Run σ p RL) inst m F →
        _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnitsM (quotientSemiclassicalK P σ p inst m F .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active)
            ((quotientSemiclassicalK P σ p inst m F).eval
              (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis)))))

/-- **Statement (P-Q5s, tree correctness).** `QuotientTreeSemiclassicalKickCorrectStmt` for every scope set. -/
def QuotientTreeSemiclassicalKickCorrectAnyStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ (inst : ShorOrderFindingInstance) (F : ℕ), inst.N % 2 = 1 → KickSizeOK inst m →
        let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m
        W1Above (ofTreeShaved P t) (j5Run σ p RL) inst m F →
        _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N -
            2 * epsOf p (ledgerUnitsM (quotientTreeSemiclassicalK P t σ p inst m F .ledger)) ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active)
            ((quotientTreeSemiclassicalK P t σ p inst m F).eval
              (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis)))))

/-- **Statement (P-Q5s, policy peak).** For each quotient design beside a kick leaf or primitive, every gradient
`4 ≤ W ≤ 64`, every odd 2048-bit N, with W1's qubits from `F` above the layout and the catalyst-class qubits:
- the printed board's peak over the base set and the catalyst is at most `kickStepsQ2048 σ W`;
- with the transient live from the start, the peak is exactly that. -/
def QuotientSemiclassicalKickStepsPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (prim : PrimitiveSynthesis) (l : PhaseLeaf) (f : KickForm.Form), stepsForm prim l = some f →
    ∀ d ∈ quotientDesigns, ∀ (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
      let L := ofPolicyShaved P
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst _root_.Shor.Reference.m2048
      let σ := KScopes.ofDecl false prim l d
      let k := j5Run σ p RL
      let L0 := quotientBaseSet (PhaseProductLowerer.Reference.referenceControl L inst _root_.Shor.Reference.m2048)
        RL.data RL.work RL.flag ∪ regQubitSet k.lay.cat
      (∀ q ∈ layoutQubits L inst _root_.Shor.Reference.m2048 ++ k.lay.cat.qubits ++ k.lay.car.qubits, q < F) →
      (quotientSemiclassicalK P σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation L0 ≤
          kickStepsQ2048 σ p.W ∧
        (quotientSemiclassicalK P σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation
          (insert k.lay.t L0) = kickStepsQ2048 σ p.W

/-- **Statement (P-Q5s, tree peak).** The same through the tree lowerer. -/
def QuotientTreeSemiclassicalKickStepsPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (prim : PrimitiveSynthesis) (l : PhaseLeaf) (f : KickForm.Form), stepsForm prim l = some f →
    ∀ d ∈ quotientDesigns, ∀ (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ (inst : ShorOrderFindingInstance) (F : ℕ), _root_.Shor.Is2048Bit inst.N → inst.N % 2 = 1 →
      let L := ofTreeShaved P t
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst _root_.Shor.Reference.m2048
      let σ := KScopes.ofDecl false prim l d
      let k := j5Run σ p RL
      let L0 := quotientBaseSet (PhaseProductLowerer.Reference.referenceControl L inst _root_.Shor.Reference.m2048)
        RL.data RL.work RL.flag ∪ regQubitSet k.lay.cat
      (∀ q ∈ layoutQubits L inst _root_.Shor.Reference.m2048 ++ k.lay.cat.qubits ++ k.lay.car.qubits, q < F) →
      (quotientTreeSemiclassicalK P t σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation L0 ≤
          kickStepsQ2048 σ p.W ∧
        (quotientTreeSemiclassicalK P t σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation
          (insert k.lay.t L0) = kickStepsQ2048 σ p.W

end Quotient
end AF
end Shor
