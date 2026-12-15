import ForShor.ShorVerification.Implementation.AF.Quotient.Circuit
import ForShor.ShorVerification.Submission.ShaveKickCert

/-!
# P-Q5: the kick-form quotient board's certificates (lane Q; statements only)

The quotient-stream board with its catalytic families' twiddles in kick form (`AF.Quotient.quotientSemiclassicalK`),
stated in lane K's restated interface (P-AF16r, `ShaveKickCert`): the run starts from the catalyst's state
(`runState`), the scopes and gradient are `ScopesOK`, the instance is `KickSizeOK`, and the success bound loses
`2 ε` with `ε = epsOf p` of the circuit's own rounding ledger (`.ledger` mode, `ledgerUnitsM`). The peak statements are
`QuotientSemiclassicalKickPeak2048Stmt` / `QuotientTreeSemiclassicalKickPeak2048Stmt` (`Quotient/Circuit.lean`).

These statements kick only the families (`familiesOnly`): Steps 1, 2 and 5 stay in plain AF form, so no kicked site
is controlled and the transient (`KickBoards.scratchHost`) is never used. A kick leaf or primitive beside a
quotient-stream profile (Steps 1 and 5 kicked, Step 2 unless overridden) is P-Q5s's (`ShaveQuotientKickStepsCert`). W1's persistent clean
qubits lie above every qubit of the layout and of the run's catalyst class.
-/

namespace Shor
namespace AF
namespace Quotient

open KickLower KickBoards KickCert PhaseProductLowerer

/-- The scopes kick at most the data and work families. -/
def familiesOnly (σ : KScopes) : Prop :=
  ∀ s, s ≠ .qftData → s ≠ .qftWork → σ s = none

/-- W1's qubits from `F` lie above the layout and the run's catalyst-class qubits. -/
def W1Above (L : PhaseProductLowerer) (k : KRun) (inst : ShorOrderFindingInstance) (m F : ℕ) : Prop :=
  ∀ q ∈ layoutQubits L inst m ++ k.lay.cat.qubits ++ k.lay.car.qubits, q < F

/-- **Statement (P-Q5, policy).** -/
def QuotientSemiclassicalKickCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p → familiesOnly σ →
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

/-- **Statement (P-Q5, tree).** -/
def QuotientTreeSemiclassicalKickCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams), ScopesOK σ p → familiesOnly σ →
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

/-- The four profiles' scopes kick only the families. -/
theorem profileScopes_familiesOnly : ∀ d ∈ kickProfiles, familiesOnly (profileScopes d) := by
  intro d hd s h1 h2
  simp only [kickProfiles, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> cases s <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

end Quotient
end AF
end Shor
