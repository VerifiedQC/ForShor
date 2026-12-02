import Hybrid.CTProvider
import ApproxQFT.Construction.TablePhase
import ApproxQFT.Model.Certificates

namespace Hybrid
open Shor ArithmeticAQFT

/-- The retained middle acts on actual high-bit views, via the caller's
certified PhaseProduct resolver. Coefficients are pi units. -/
def leadingProviderMiddle (R : CTResolver) (t : Nat) (r : Reg) : LowGate :=
  let x := highReg (leftReg r) t
  let z := highReg (rightReg r) t
  R.middle x z (2 / (ASize x * ASize z))

/-- Approximation is confined to the leading-bit QFT; consumers which require
exact extraction continue to use scaledCT. -/
def approxCT (R : CTResolver) (t : Nat) (r : Reg) : LowGate :=
  (leadingPlan r t).lowerWith (fun r _ => leadingProviderMiddle R t r) .RadixReverse

private theorem high_split_disjoint (r : Reg) (t : Nat) :
    Shor.Disjoint (highReg (leftReg r) t) (highReg (rightReg r) t) := by
  apply List.disjoint_of_subset_left (fun _ h => List.mem_of_mem_drop h)
  apply List.disjoint_of_subset_right (fun _ h => List.mem_of_mem_drop h)
  exact List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)

theorem leadingProviderMiddle_ket (R : CTResolver) (r : Reg) (t : Nat) (b : Model.ModelBasis) :
    evalLowCLM (leadingProviderMiddle R t r) (Model.ket b) =
      evalLowCLM (phaseProgram (leadingPairs r t)) (Model.ket b) := by
  rw [eval_leadingMiddle_ket, retainedTurns_highReg]
  rw [evalLowCLM_apply]
  have h := R.middle_exact (highReg (leftReg r) t) (highReg (rightReg r) t)
    (high_split_disjoint r t)
    (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t))) b trivial
  change LowerGateClass.evalL (qs := Model.qs)
    (R.middle (highReg (leftReg r) t) (highReg (rightReg r) t)
      (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t))))
    (Model.qs.ket b) = _
  rw [h]
  congr 2
  simp only [productTurns, ASize, regSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

theorem leadingProviderMiddle_agrees (R : CTResolver) (r : Reg) (t : Nat) (ψ : Model.State) :
    evalLowCLM (leadingProviderMiddle R t r) ψ = evalLowCLM (phaseProgram (leadingPairs r t)) ψ := by
  have h : (evalLowCLM (leadingProviderMiddle R t r)).toLinearMap =
      (evalLowCLM (phaseProgram (leadingPairs r t))).toLinearMap := by
    apply Model.lift_ext
    intro b
    exact leadingProviderMiddle_ket R r t b
  exact DFunLike.congr_fun h ψ

set_option maxHeartbeats 1500000 in
theorem approxCT_agrees (R : CTResolver) (t : Nat) (r : Reg) (ψ : Model.State) :
    evalLowCLM (approxCT R t r) ψ = evalLowCLM (lowerPlan (leadingPlan r t)) ψ := by
  unfold approxCT
  rw [leadingPlan]
  split
  · rfl
  split
  · rfl
  next hn0 hn1 =>
    change evalLowCLM (.RadixReverse r (regSize r / 2))
      (evalLowCLM (approxCT R t (leftReg r))
        (evalLowCLM (leadingProviderMiddle R t r)
          (evalLowCLM (approxCT R t (rightReg r)) ψ))) =
      evalLowCLM (.RadixReverse r (regSize r / 2))
      (evalLowCLM (lowerPlan (leadingPlan (leftReg r) t))
        (evalLowCLM (phaseProgram (leadingPairs r t))
          (evalLowCLM (lowerPlan (leadingPlan (rightReg r) t)) ψ)))
    rw [approxCT_agrees R t (rightReg r), leadingProviderMiddle_agrees,
      approxCT_agrees R t (leftReg r)]

termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem approxCT_error (R : CTResolver) (t : Nat) (r : Reg) (ψ : Model.State) :
    ‖evalLowCLM (approxCT R t r) ψ - evalHighCLM (.QFT (.ofReg r)) ψ‖ ≤
      (ctBound (regSize r) t : ℝ) * ‖ψ‖ := by
  rw [approxCT_agrees]
  exact ct_error r t ψ

theorem approxCT_adj_agrees (R : CTResolver) (t : Nat) (r : Reg) (ψ : Model.State) :
    evalLowCLM (approxCT R t r).adj ψ = evalLowCLM (lowerPlan (leadingPlan r t)).adj ψ := by
  let d := lowerPlan (leadingPlan r t)
  have he := (approxCT_agrees R t r (evalLowCLM d.adj ψ)).trans (evalLow_adj_right d ψ)
  exact (congrArg (evalLowCLM (approxCT R t r).adj) he).symm.trans (evalLow_adj_left _ _)

theorem approxCT_support (R : CTResolver) (t : Nat) (r : Reg) :
    (approxCT R t r).usedQubits ⊆ r.qubits.toFinset := by
  unfold approxCT
  rw [leadingPlan]
  split
  · simp [QFTPlan.lowerWith, LowGate.usedQubits]
  split
  · simp [QFTPlan.lowerWith, LowGate.usedQubits, Reg.lowQubit]
  next hn0 hn1 =>
    simp only [QFTPlan.lowerWith, LowGate.usedQubits, Finset.union_subset_iff]
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    have hmid : (leadingProviderMiddle R t r).usedQubits ⊆ r.qubits.toFinset := by
      apply (R.middle_footprint _ _ _).trans
      apply Finset.union_subset
      · intro q hq
        apply hl
        exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
      · intro q hq
        apply hr
        exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    exact ⟨(approxCT_support R t (rightReg r)).trans hr, hmid,
      (approxCT_support R t (leftReg r)).trans hl, Finset.Subset.rfl⟩
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem approxCT_adj_support (R : CTResolver) (t : Nat) (r : Reg) :
    (approxCT R t r).adj.usedQubits ⊆ r.qubits.toFinset := approxCT_support R t r

theorem nonzero_omission_witness :
    ∃ p : CrossPair (Reg.interval 0 4), p ∈ CrossPair.all (Reg.interval 0 4) ∧
      p ∉ leadingPairs (Reg.interval 0 4) 0 ∧ 0 < p.angle := by
  let p : CrossPair (Reg.interval 0 4) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  refine ⟨p, CrossPair.mem_all p, ?_, CrossPair.angle_pos p⟩
  simp [leadingPairs, leadingIndices]

#print axioms leadingProviderMiddle_agrees
#print axioms approxCT_agrees
#print axioms approxCT_error
#print axioms approxCT_adj_agrees
#print axioms approxCT_support
#print axioms nonzero_omission_witness
end Hybrid
