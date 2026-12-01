import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.Correctness
import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.GateCount

/-!
# Order finding as a program: correctness and gate count

`elemOrderFinding_correct` is `ElemOrderFindingCorrect D s qs` for every design and every policy submission;
`cuccaro_orderFinding_correct` and `gidney_orderFinding_correct` are the same at the two designs, with no hypothesis on
the design left.

`elemShorGateCountBound` is `ElemShorGateCountBound qs ε P D` for every policy and every design: the compiled
order-finding program has `O(n ^ (2 + ε))` gates.
-/

namespace Shor

open Reference

variable {qs : QSemantics} [RegEncoding qs.Basis]

section Correctness

variable [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] [ElemGateClass qs]

/-- Order finding compiled to a program meets the declared success bound. -/
theorem elemOrderFinding_correct (D : DesignParam) (s : ShorPolicySubmission) :
    ElemOrderFindingCorrect D s qs := by
  intro hD T hT inst pool hdisj hsize σ
  have hR := (compile_correct D hD (lowOrderFindingCircuit s inst) pool hdisj hsize).1
  have h := policy_submission_correct (qs := qs) s T hT inst
  unfold programSuccessProbability elemOrderFindingProgram
  rw [hR.sum_map_branches σ (cleanOn_zero pool) _ (findsOrderProbability_smul _ _ _ _ _)]
  unfold probability_of_success at h
  exact h

/-- Order finding under the reference design meets the declared success bound. -/
theorem cuccaro_orderFinding_correct (s : ShorPolicySubmission) (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance) (pool : Reg)
    (hdisj : ∀ q ∈ pool.qubits, q ∉ (lowOrderFindingCircuit s inst).support)
    (hsize : (lowOrderFindingCircuit s inst).scratch cuccaroDesign ≤ regSize pool) (σ : Store) :
    referenceSuccessProbabilityAt submissionPrecision inst.N ≤
      programSuccessProbability (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (orderFindingOutput s inst) (ord inst.a inst.N inst.coprime) (ASize (orderFindingOutput s inst))
        (elemOrderFindingProgram cuccaroDesign s inst pool) σ (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  elemOrderFinding_correct cuccaroDesign s cuccaroDesign_correct T hT inst pool hdisj hsize σ

/-- Order finding under Gidney's design, whose adder measures, meets the declared success bound. -/
theorem gidney_orderFinding_correct (s : ShorPolicySubmission) (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance) (pool : Reg)
    (hdisj : ∀ q ∈ pool.qubits, q ∉ (lowOrderFindingCircuit s inst).support)
    (hsize : (lowOrderFindingCircuit s inst).scratch gidneyDesign ≤ regSize pool) (σ : Store) :
    referenceSuccessProbabilityAt submissionPrecision inst.N ≤
      programSuccessProbability (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (orderFindingOutput s inst) (ord inst.a inst.N inst.coprime) (ASize (orderFindingOutput s inst))
        (elemOrderFindingProgram gidneyDesign s inst pool) σ (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  elemOrderFinding_correct gidneyDesign s gidneyDesign_correct T hT inst pool hdisj hsize σ

end Correctness

/-- **The gate count of order finding as a program.** Under an admissible policy of exponent at most `1 + ε` and a
design of linear cost, the compiled order-finding program has `O(n ^ (2 + ε))` gates. -/
theorem elemShorGateCountBound (ε : ℝ) (P : ShorLoweringPolicy) (D : DesignParam) :
    ElemShorGateCountBound qs ε P D := by
  intro hP hε hD cWork hcWork
  obtain ⟨c, hadd, hneg⟩ := hD
  obtain ⟨C, hC, n₀, hn₀, hbound⟩ :=
    BoundModel.Policy.shorGateCountBoundFor_of_admissible .oneQubit qs ε P hP hε cWork hcWork
  refine ⟨(c + 2) * C, by positivity, n₀, hn₀, fun inst x y work scratch flag b0 hm hn η hready hws pool => ?_⟩
  intro n hn₀' hbits
  have hcount := (gates_compile_le D hadd hneg pool false (Policy.lowerGate P hready.circuit hws)).trans
    (gateCount_designCostModel_le c _)
  have hlow := hbound inst x y work scratch flag b0 hm hn η hready hws hn₀' hbits
  calc (((Policy.lowerGate P hready.circuit hws).compile D pool false).resources.gates : ℝ)
      ≤ (((c + 2) * LowGate.gateCount (BoundModel.shorGateCostModelFor .oneQubit)
          (Policy.lowerGate P hready.circuit hws) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = ((c : ℝ) + 2) * (LowGate.gateCount (BoundModel.shorGateCostModelFor .oneQubit)
          (Policy.lowerGate P hready.circuit hws) : ℝ) := by push_cast; ring
    _ ≤ ((c : ℝ) + 2) * (C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = ((c : ℝ) + 2) * C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε) := by ring

end Shor
