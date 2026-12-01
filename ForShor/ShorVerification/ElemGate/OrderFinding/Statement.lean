import ForShor.ShorVerification.ElemGate.Compiler.Statement
import ForShor.ShorVerification.Implementation.Shor.Statement
import ForShor.ShorVerification.Submission.Correct

/-!
# Order finding as a program

`elemOrderFindingProgram D s inst pool` is the order-finding circuit of a policy submission `s` as a program: the
reference circuit at the submission precision, compiled under the design `D` with scratch from `pool`.
`programSuccessProbability` is the probability that measuring the output register after a program finds the order,
summed over the program's branches. `ElemOrderFindingCorrect D s qs` is the program's correctness: run on the
all-zeros state from any store, it finds the order with at least the success probability every submission declares.
`ElemShorGateCountBound qs ε P D` is its asymptotic gate count: under an admissible policy `P` of exponent at most
`1 + ε` and a design `D` of linear cost, the compiled program has `O(n ^ (2 + ε))` gates, `n` the data width.
-/

namespace Shor

open Reference

/-- The lowered order-finding circuit of a policy submission, at the submission precision. -/
noncomputable def lowOrderFindingCircuit (s : ShorPolicySubmission) (inst : ShorOrderFindingInstance) : LowGate :=
  (referenceProgramAt s.policy s.policy_admissible submissionPrecision inst).circuit

/-- The register order finding measures. -/
noncomputable def orderFindingOutput (s : ShorPolicySubmission) (inst : ShorOrderFindingInstance) : Reg :=
  (referenceProgramAt s.policy s.policy_admissible submissionPrecision inst).output

/-- The order-finding circuit of a policy submission as a program, under the design `D`. -/
noncomputable def elemOrderFindingProgram (D : DesignParam) (s : ShorPolicySubmission)
    (inst : ShorOrderFindingInstance) (pool : Reg) : Prog :=
  (lowOrderFindingCircuit s inst).compile D pool false

/-- The probability that measuring `x` on the state `φ` finds the order. -/
noncomputable def findsOrderProbability {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] (T : ℕ → ℕ)
    (verify : ℕ → Bool) (x : Reg) (r Q : ℕ) (φ : qs.State) : ℝ :=
  probability_of_success (evalC := fun (_ : Unit) (φ : qs.State) => φ) T verify x r Q () φ

/-- The probability that measuring `x` after the program `P`, run from the store `σ` on the state `ψ`, finds the
order: over the branches, the same measurement on each branch's output, whose squared norm is the branch's weight. -/
noncomputable def programSuccessProbability {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs]
    [MeasureClass qs] (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Reg) (r Q : ℕ) (P : Prog) (σ : Store) (ψ : qs.State) :
    ℝ :=
  ((P.branches qs σ).map fun b => findsOrderProbability T verify x r Q (b.op ψ)).sum

/-- Correctness of order finding as a program, for a design `D` and a policy submission `s`: if `D` is correct, then
for every instance, every scratch pool that is apart from the circuit and large enough for it, and every store, the
program run on the all-zeros state returns the order with probability at least the declared bound. -/
def ElemOrderFindingCorrect (D : DesignParam) (s : ShorPolicySubmission) (qs : QSemantics)
    [RegEncoding qs.Basis] [MeasureClass qs] [ElemGateClass qs] : Prop :=
  D.Correct qs → ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ (inst : ShorOrderFindingInstance) (pool : Reg),
      (∀ q ∈ pool.qubits, q ∉ (lowOrderFindingCircuit s inst).support) →
      (lowOrderFindingCircuit s inst).scratch D ≤ regSize pool → ∀ σ : Store,
      referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        programSuccessProbability (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (orderFindingOutput s inst) (ord inst.a inst.N inst.coprime) (ASize (orderFindingOutput s inst))
          (elemOrderFindingProgram D s inst pool) σ (qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- The `LowGate` cost model that bounds what `compile` emits under a design whose programs have at most
`c * (width + 1)` gates: a shift by `n` costs `min n width`, an addition `(c + 2) * (width + 1)` (the adder and the two
sign fan-outs), a negation `c * (width + 1)`, a sign extension by `n` costs `n`, and wiring nothing. -/
def designCostModel (c : ℕ) : LowGateCostModel where
  shiftL r n := min n r.width
  shiftR r n := min n r.width
  negate r := c * (r.width + 1)
  addScaled dst _ _ _ := (c + 2) * (dst.width + 1)
  zeroExtend _ _ := 0
  signExtend _ n := n
  zeroDealloc _ _ := 0
  signDealloc _ n := n
  radixReverse _ _ := 0

section
open Operations

/-- The asymptotic gate count of order finding as a program. If the policy `P` is admissible with exponent at most
`1 + ε` and the design `D` has linear cost, the lowered order-finding circuit under `P`, compiled under `D` with any
scratch pool, has `O(n ^ (2 + ε))` gates, `n` the data width, for every precision `η`
whose extra work bits fit a budget `cWork`: one constant `C` per budget. The circuit and its hypotheses are those
of `Policy.ShorGateCountBound`. -/
def ElemShorGateCountBound (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (P : ShorLoweringPolicy)
    (D : DesignParam) : Prop :=
  P.Admissible → P.gateExponent ≤ 1 + ε → D.LinearCost →
  ∀ cWork : ℕ, 1 ≤ cWork → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
      (hready : LoweredShorReady qs P η inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK P hready.circuit) (pool : Reg),
      let n := y.width
      n₀ ≤ n → algorithm1ExtraBits η ≤ (cWork - 1) * regSize y.active →
      (((Policy.lowerGate P hready.circuit hws).compile D pool false).resources.gates : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

end

end Shor
