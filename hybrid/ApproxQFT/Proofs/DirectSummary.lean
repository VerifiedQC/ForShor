import ApproxQFT.Proofs.FourierSummary
import ApproxQFT.Proofs.CTCounts

namespace ArithmeticAQFT

open Shor Finset SignedPhaseSummary PhaseFrequency

/-- Exact CNOT charge for all pinned recursive RadixReverse macros at width n. -/
def directRadixCost (n : ℕ) : ℕ :=
  if _h : 2 ≤ n then
    let a := n/2
    let b := n-a
    let left := directRadixCost a
    (if b = a then left else directRadixCost b) + left + 3*(a/2)
  else 0
termination_by n
decreasing_by all_goals omega

private theorem directRadixCost_split (n : ℕ) (h : 2 ≤ n) :
    directRadixCost n = directRadixCost (n-n/2) + directRadixCost (n/2) + 3*(n/2/2) := by
  rw [directRadixCost]
  simp only [h, ↓reduceDIte]
  split <;> simp_all

def directVector (n radix pairs : ℕ) : GateResources :=
  { h := n, cnot := 2*pairs + radix, rz := 3*pairs }

private theorem phaseProgram_resources (P : ShorLoweringPolicy) {r : Reg} (ps : List (CrossPair r)) :
    LowGate.resources P.resourceModel (phaseProgram ps) = directVector 0 0 ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (LowGate.resources _ p.gate).seq (LowGate.resources _ (phaseProgram ps)) = _
    rw [CrossPair.gate, cphase_resources _ _ _ p.distinct, ih]
    simp [directVector, GateResources.seq, Nat.mul_add, Nat.add_comm]

theorem directPlan_resources (P : ShorLoweringPolicy) {r : Reg} (p : QFTPlan r) :
    LowGate.resources P.resourceModel (lowerPlan p) =
      directVector (regSize r) (directRadixCost (regSize r)) (logicalCPHistogram p).card := by
  induction p with
  | empty r h => simp [h, directRadixCost, directVector, lowerPlan, QFTPlan.lowerWith, logicalCPHistogram, LowGate.resources]
  | singleton r h => simp [h, directRadixCost, directVector, lowerPlan, QFTPlan.lowerWith, logicalCPHistogram, LowGate.resources]
  | split r h right ps left ihr ihl =>
    change (LowGate.resources _ (lowerPlan right)).seq ((LowGate.resources _ (phaseProgram ps)).seq
      ((LowGate.resources _ (lowerPlan left)).seq { cnot := 3*(regSize r/2/2) })) = _
    rw [ihr, ihl, phaseProgram_resources, directRadixCost_split _ h, logicalCPHistogram,
      Multiset.card_add, Multiset.card_add]
    simp only [directVector, GateResources.seq, Multiset.coe_card, List.length_map,
      regSize_leftReg, regSize_rightReg, Nat.zero_add, Nat.add_zero, max_self, GateResources.mk.injEq]
    exact ⟨by omega, trivial, by omega, trivial, by omega, trivial⟩

/-- Each index supplies one weighted controlled-phase pattern, independent of its multiplicity. -/
private def orderFrequency (length : ℕ) (order weight : ℕ → ℕ) : PhaseFrequency :=
  collect ((List.range length).flatMap fun i => signedPairBins false (2/2^(order i)) (weight i))

private theorem orderFrequency_histogram (n : ℕ) (order weight : ℕ → ℕ) :
    (orderFrequency n order weight).histogram =
      ∑ i ∈ range n, weight i • cpPhaseAngles (2/2^(order i)) := by
  have one (θ : Angle) : binHistogram (signedPairBins false θ 1) = cpPhaseAngles θ := by
    simp [signedPairBins, cpPhaseAngles, two_nsmul, Multiset.cons_add]
  simp only [orderFrequency, histogram_collect, histogram_empty, zero_add]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, binHistogram_append, Finset.sum_range_succ, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, signedPairBins_scale, one]

private def cpExpand : Multiset Angle →+ Multiset Angle where
  toFun s := s.bind cpPhaseAngles
  map_zero' := rfl
  map_add' := fun s t => Multiset.add_bind s t _

private theorem classicPairs_eq (n m : ℕ) :
    truncCPCount n m = (min n m-1)*(2*n-min n m)/2 := by
  by_cases hn : 1 ≤ n
  · by_cases hm : 1 ≤ m
    · exact truncCPCount_closed n m hn hm
    · have : m = 0 := by omega
      simp [this, truncCPCount, orderSum]
  · have : n = 0 := by omega
    simp [this, truncCPCount, orderSum]

/-- Classic triangular truncation. Retained order k contributes n-k+1 controlled phases. -/
def classicQFTSummary (m n : ℕ) : SignedPhaseSummary :=
  ⟨directVector n (directRadixCost n) ((min n m-1)*(2*n-min n m)/2),
    orderFrequency (min n m-1) (·+2) (fun i => n-1-i)⟩

theorem classicQFT_models (P : ShorLoweringPolicy) (m : ℕ) (r : Reg) :
    Models (classicQFTSummary m (regSize r)) P (lowerPlan (truncPlan r m)) := by
  constructor
  · rw [directPlan_resources, trunc_logicalCPCount, classicPairs_eq]
    rfl
  · let n := regSize r
    rw [trunc_phaseHistogram]
    change (orderFrequency (min n m-1) (·+2) (fun i => n-1-i)).histogram =
      cpExpand (orderSum n (fun k => if k ≤ m then ({2/2^k} : Multiset Angle) else 0))
    rw [orderFrequency_histogram, orderSum, map_sum]
    let f (i : ℕ) := (n-1-i) • cpExpand (if i+2 ≤ m then ({2/2^(i+2)} : Multiset Angle) else 0)
    simp only [map_nsmul]
    calc
      _ = ∑ i ∈ range (min n m-1), f i := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        simp only [f, show i+2 ≤ m by omega, ite_true]
        change _ = (n-1-i) • (({2/2^(i+2)} : Multiset Angle).bind cpPhaseAngles)
        rw [Multiset.singleton_bind]
      _ = ∑ i ∈ range (n-1), f i := by
        apply sum_subset (range_mono (by omega))
        intro i hi h
        simp only [mem_range] at hi h
        simp [f, show ¬ i+2 ≤ m by omega]
      _ = _ := rfl

/-- Fully retained classic order bins model the separate direct-exact construction. -/
def directExactSummary (n : ℕ) := classicQFTSummary n n

theorem directExact_models (P : ShorLoweringPolicy) (r : Reg) :
    Models (directExactSummary (regSize r)) P (lowerPlan (directPlan r)) := by
  simpa only [directExactSummary, trunc_exact_limit r _ le_rfl] using classicQFT_models P (regSize r) r

/-- Retained rectangle reindexed by i+j. The double sum occurs only in the proof. -/
private theorem leadingOrderSum {A : Type*} [AddCommMonoid A] (r : Reg) (t : ℕ) (f : ℕ → A) :
    ((leadingPairs r t).map (fun p => f p.order)).sum =
      let u := min (leftReg r).width t
      let v := min (rightReg r).width t
      ∑ s ∈ range (u+v), diagonalPairs u v s • f (u+v-s) := by
  let a := (leftReg r).width
  let b := (rightReg r).width
  let u := min a t
  let v := min b t
  have ha : a = regSize r/2 := regSize_leftReg r
  have hb : b = regSize r-regSize r/2 := regSize_rightReg r
  have hua : u ≤ a := min_le_left ..
  have hvb : v ≤ b := min_le_left ..
  change _ = ∑ s ∈ range (u+v), diagonalPairs u v s • f (u+v-s)
  rw [← sum_rectangle_diagonals u v (fun s => f (u+v-s))]
  rw [leadingPairs, List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [leadingIndices, List.map_map, Function.comp_def, CrossPair.order, leadingIndex]
  simp_rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  change f (regSize r - ((a-u+i)+(b-v+j))) = f (u+v-(i+j))
  congr 1
  omega

private def directRectangle (u v : ℕ) : SignedPhaseSummary :=
  ⟨directVector 0 0 (u*v), orderFrequency (u+v) (fun s => u+v-s) (diagonalPairs u v)⟩

private theorem phaseProgram_literal {r : Reg} (ps : List (CrossPair r)) :
    phaseHistogram (phaseProgram ps) = (ps.map (fun p => cpPhaseAngles (2/2^p.order))).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change phaseHistogram p.gate + phaseHistogram (phaseProgram ps) = _ + _
    rw [ih, CrossPair.gate, cphase_histogram _ _ p.distinct, p.angle_order]
    rfl

private theorem directRectangle_models (P : ShorLoweringPolicy) (r : Reg) (t : ℕ) :
    Models (directRectangle (min (leftReg r).width t) (min (rightReg r).width t)) P
      (phaseProgram (leadingPairs r t)) := by
  constructor
  · rw [phaseProgram_resources, leadingPairs_length]
    rfl
  · rw [phaseProgram_literal, leadingOrderSum r t (fun k => cpPhaseAngles (2/2^k))]
    exact orderFrequency_histogram ..

/-- Leading-bit direct CT prices both recursive occurrences at each split. -/
def directCTSummary (t : ℕ) :=
  fourierWidthFold (fun a b => directRectangle (min a t) (min b t))

theorem directCT_models (P : ShorLoweringPolicy) (t : ℕ) (r : Reg) :
    Models (directCTSummary t (regSize r)) P (lowerPlan (leadingPlan r t)) := by
  by_cases h0 : regSize r = 0
  · simpa [directCTSummary, fourierWidthFold, leadingPlan, lowerPlan, QFTPlan.lowerWith, h0] using Models.id P
  by_cases h1 : regSize r = 1
  · simpa [directCTSummary, fourierWidthFold, leadingPlan, lowerPlan, QFTPlan.lowerWith, h0, h1] using
      Models.hadamard P (r.lowQubit (by omega))
  have hn : 2 ≤ regSize r := by omega
  have H := (directCT_models P t (rightReg r)).seq ((directRectangle_models P r t).seq
    ((directCT_models P t (leftReg r)).seq (Models.radix P r (regSize r/2))))
  rw [leadingPlan]
  simp only [h0, h1, dite_false, directCTSummary, fourierWidthFold_split _ _ hn]
  simpa only [lowerPlan, QFTPlan.lowerWith, directMiddle, directCTSummary, ← show ∀ s : Reg, regSize s = s.width from fun _ => rfl,
    regSize_leftReg, regSize_rightReg] using H
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r hn).1 | exact (child_widths_lt r hn).2

theorem classicQFT_full_models (P : ShorLoweringPolicy) (r : Reg) (m : ℕ) (hm : regSize r ≤ m) :
    Models (classicQFTSummary m (regSize r)) P (lowerPlan (directPlan r)) := by
  simpa only [trunc_exact_limit r m hm] using classicQFT_models P m r

theorem directCT_full_models (P : ShorLoweringPolicy) (r : Reg) (t : ℕ)
    (ht : regSize r-regSize r/2 ≤ t) :
    Models (directCTSummary t (regSize r)) P (lowerPlan (directPlan r)) := by
  simpa only [leadingPlan_full r t ht] using directCT_models P t r

end ArithmeticAQFT
