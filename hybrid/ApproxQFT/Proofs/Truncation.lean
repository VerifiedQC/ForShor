import ApproxQFT.Proofs.Diagonal
import ApproxQFT.Proofs.TruncatedCounts
import ApproxQFT.Construction.DirectExact

namespace ArithmeticAQFT
open Shor

/-- Homogeneous error compared on the entire standard global state space. -/
def GateError (u v : LowGate) (ε : ℚ) : Prop :=
  ∀ ψ : Model.State, ‖evalLowCLM u ψ - evalLowCLM v ψ‖ ≤ (ε : ℝ) * ‖ψ‖

theorem GateError.refl (g : LowGate) : GateError g g 0 := fun ψ => by simp

theorem GateError.seq {u u' v v' : LowGate} {a b : ℚ}
    (hu : GateError u u' a) (hv : GateError v v' b) :
    GateError (.seq u v) (.seq u' v') (a+b) := by
  intro ψ
  change ‖evalLowCLM v (evalLowCLM u ψ) - evalLowCLM v' (evalLowCLM u' ψ)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evalLowCLM v (evalLowCLM u' ψ)) _).trans ?_
  rw [← map_sub, evalLow_norm, Rat.cast_add, add_mul]
  have h := hv (evalLowCLM u' ψ)
  rw [evalLow_norm] at h
  exact add_le_add (hu ψ) h

def omittedTurns (m k : ℕ) : ℚ := if m < k then 1 / 2^k else 0

private theorem delete_order {r : Reg} (p : CrossPair r) :
    GateError .id p.gate (44/7 * (1 / 2^p.order)) := by
  intro ψ
  rw [norm_sub_rev]
  change ‖evalLowCLM (.CPhase p.control p.target p.angle) ψ - ψ‖ ≤ _
  refine (deleted_cphase_error _ _ _ p.angle_pos.le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hpi : Real.pi ≤ 22/7 := by linarith [Real.pi_lt_d4]
  rw [p.angle_order]
  push_cast
  calc
    _ ≤ (2 / (2:ℝ)^p.order) * (22/7) := mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = _ := by ring

/-- Error of deleting all unretained pairs in a particular cross-phase list. -/
theorem mask_phase_error {r : Reg} (ps : List (CrossPair r)) (m : ℕ) :
    GateError (phaseProgram (ps.filter (fun p => p.order ≤ m))) (phaseProgram ps)
      (44/7 * (ps.map (fun p => omittedTurns m p.order)).sum) := by
  induction ps with
  | nil => simpa only [List.filter_nil, List.map_nil, List.sum_nil, mul_zero] using GateError.refl (phaseProgram ([] : List (CrossPair r)))
  | cons p ps ih =>
    by_cases h : p.order ≤ m
    · simpa [phaseProgram, List.filter_cons, h, omittedTurns, Nat.not_lt_of_ge h, LowGate.sequence] using
        (GateError.refl p.gate).seq ih
    · have hd := (delete_order p).seq ih
      intro ψ
      have ht := hd ψ
      change ‖evalLowCLM (phaseProgram _) ψ - evalLowCLM (.seq p.gate (phaseProgram ps)) ψ‖ ≤ _ at ht
      simpa [phaseProgram, List.filter_cons, h, omittedTurns, Nat.lt_of_not_ge h, LowGate.sequence, mul_add] using ht

private theorem trunc_direct_error (r : Reg) (m : ℕ) :
    GateError (lowerPlan (truncPlan r m)) (lowerPlan (directPlan r)) (44/7 * truncTail (regSize r) m) := by
  rw [truncPlan, directPlan]
  split
  · rename_i h
    simpa [h, truncTail, orderSum] using GateError.refl (lowerPlan (QFTPlan.empty r h))
  · split
    · rename_i h
      simpa [h, truncTail, orderSum] using GateError.refl (lowerPlan (QFTPlan.singleton r h))
    · have hr := trunc_direct_error (rightReg r) m
      have hl := trunc_direct_error (leftReg r) m
      have hm := mask_phase_error (CrossPair.all r) m
      have perm := GateError.refl (.RadixReverse r (regSize r / 2))
      have combine := hr.seq (hm.seq (hl.seq perm))
      change GateError _ _ (44 / 7 * orderSum (regSize r) (omittedTurns m))
      rw [orderSum_reg_split, mul_add, mul_add, add_assoc]
      have om : omittedTurns m = fun k => if m < k then (1:ℚ)/2^k else 0 := rfl
      simpa only [add_zero, truncPairs, truncTail, om, lowerPlan, QFTPlan.lowerWith,
        directMiddle] using combine
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem trunc_error (r : Reg) (m : ℕ) (ψ : Model.State) :
    ‖evalLowCLM (lowerPlan (truncPlan r m)) ψ - evalHighCLM (.QFT (.ofReg r)) ψ‖ ≤
      (truncBound (regSize r) m : ℝ) * ‖ψ‖ := by
  have h := trunc_direct_error r m ψ
  rw [evalLowCLM_apply (lowerPlan (directPlan r)), eval_directPlan] at h
  have cap := norm_sub_le (evalLowCLM (lowerPlan (truncPlan r m)) ψ) (evalHighCLM (.QFT (.ofReg r)) ψ)
  rw [evalLow_norm, evalHigh_norm, ← two_mul] at cap
  rw [truncBound, Rat.cast_min, min_mul_of_nonneg _ _ (norm_nonneg _)]
  exact le_min (by simpa using cap) (by exact h)

noncomputable def truncProvider (r : ExtReg) (m : ℕ) : DeclaredQFT Model.qs r ⊤ := by
  let U := lowerPlan (truncPlan r.active m)
  let cert := certifiedOnCode r U ⊤ (truncBound (regSize r.active) m) (truncBound_nonneg _ _)
    (fun ψ _ => by
      have h := trunc_error r.active m ψ
      rw [evalHighCLM_apply, eval_QFT_eq_of_active_eq Model.qs (.ofReg r.active) r rfl ψ] at h
      exact h)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
  exact cert.forDirect rfl (RegEncoding.zero (Basis := Model.qs.Basis))

@[simp] theorem truncProvider_circuit (r : ExtReg) (m : ℕ) :
    (truncProvider r m).provider.circuit = lowerPlan (truncPlan r.active m) := rfl

@[simp] theorem truncProvider_bound (r : ExtReg) (m : ℕ) :
    (truncProvider r m).provider.bound = truncBound (regSize r.active) m := rfl

end ArithmeticAQFT
