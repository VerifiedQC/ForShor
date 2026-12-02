import ApproxQFT.Proofs.TruncatedKernelDefs
import ApproxQFT.Proofs.TruncatedCounts
import ApproxQFT.Construction.DirectExact

namespace ArithmeticAQFT
open Shor Finset

def crossTurns (a b m x y : ℕ) : ℚ :=
  ∑ i ∈ range a, ∑ j ∈ range b, truncTerm (a+b) m x y i j

/-- Partition the kernel at any contiguous cut. The high/high quadrant has no retained order. -/
theorem truncKernel_split (a b m xL xH yL yR : ℕ) (hx : xL < 2^a) (hy : yR < 2^b) :
    truncKernelTurns (a+b) m (2^a*xH+xL) (2^b*yL+yR) =
      truncKernelTurns b m xH yR + crossTurns a b m xL yR + truncKernelTurns a m xL yL := by
  let term := truncTerm (a+b) m (2^a*xH+xL) (2^b*yL+yR)
  have lo (i : ℕ) (hi : i < a) : (∑ j ∈ range (a+b), term i j) =
      (∑ j ∈ range b, truncTerm (a+b) m xL yR i j) +
      ∑ j ∈ range a, truncTerm a m xL yL i j := by
    rw [Nat.add_comm a b, sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro j hj
      simp [term, truncTerm, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
        hi, mem_range.mp hj, Nat.add_comm b a]
    · apply sum_congr rfl
      intro j _
      have hk : a+b-(i+(b+j)) = a-(i+j) := by omega
      simp [term, truncTerm, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
        hi, hk]
  have high (s : ℕ) (_hs : s < b) : (∑ j ∈ range (a+b), term (a+s) j) =
      ∑ j ∈ range b, truncTerm b m xH yR s j := by
    rw [Nat.add_comm a b, sum_range_add]
    have hzero : (∑ j ∈ range a, term (a+s) (b+j)) = 0 := by
      apply sum_eq_zero
      intro j _
      simp [term, truncTerm, show a+b-(a+s+(b+j)) = 0 by omega]
    rw [hzero, add_zero]
    apply sum_congr rfl
    intro j hj
    have hk : a+b-(a+s+j) = b-(s+j) := by omega
    simp [term, truncTerm, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
      mem_range.mp hj, hk]
  change (∑ i ∈ range (a+b), ∑ j ∈ range (a+b), term i j) = _
  rw [sum_range_add, sum_congr rfl (fun i hi => lo i (mem_range.mp hi)),
    sum_congr rfl (fun s hs => high s (mem_range.mp hs)), sum_add_distrib]
  unfold truncKernelTurns crossTurns
  ac_rfl

private theorem pair_term {r : Reg} (p : CrossPair r) (m : ℕ) (b : Model.qs.Basis) (keep : p.order ≤ m) :
    evalLowCLM p.gate (Model.ket b) =
      turnPhase (truncTerm (regSize r) m (RegEncoding.toNat (leftReg r) b)
        (RegEncoding.toNat (rightReg r) b) p.1.val p.2.val) • Model.ket b := by
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) = _
  rw [CrossPair.gate, LowerGateClass.evalL_CPhase_ket (qs := Model.qs)]
  congr 1
  have hi := RegEncoding.bit_eq_testBit_toNat (leftReg r) b p.1
  have hj := RegEncoding.bit_eq_testBit_toNat (rightReg r) b p.2
  have hp : 0 < p.order := lt_of_lt_of_le (by decide : 0 < 2) p.order_bounds.1
  simp only [turnPhase, truncTerm, show regSize r - (p.1.val + p.2.val) = p.order from rfl, hp, keep, true_and,
    ← hi, ← hj, LowerGateClass.basisBitInt, CrossPair.control, CrossPair.target,
    Angle.toReal, p.angle_order]
  by_cases h₁ : RegEncoding.bit ((leftReg r).get p.1) b = true <;>
    by_cases h₂ : RegEncoding.bit ((rightReg r).get p.2) b = true <;>
    simp only [h₁, h₂, and_self, true_and, and_true, ↓reduceIte] <;>
    push_cast <;> congr 1 <;> ring

theorem eval_truncMiddle_ket (r : Reg) (m : ℕ) (b : Model.qs.Basis) :
    evalLowCLM (phaseProgram (truncPairs r m)) (Model.ket b) =
      turnPhase (crossTurns (regSize (leftReg r)) (regSize (rightReg r)) m
        (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)) • Model.ket b := by
  let f := truncTerm (regSize r) m (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)
  have general (ps : List (CrossPair r)) :
      evalLowCLM (phaseProgram (ps.filter (fun p => p.order ≤ m))) (Model.ket b) =
        turnPhase ((ps.map (fun p => f p.1 p.2)).sum) • Model.ket b := by
    induction ps with
    | nil => simp [phaseProgram, LowGate.sequence, evalLowCLM_apply, turnPhase, LowerGateClass.evalL_id]
    | cons p ps ih =>
      by_cases h : p.order ≤ m
      · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons, turnPhase_add]
        change evalLowCLM (phaseProgram _) (evalLowCLM p.gate (Model.ket b)) = _
        rw [pair_term p m b h, map_smul, ih, smul_smul]
      · have z : f p.1 p.2 = 0 := by
          unfold f truncTerm
          exact ite_eq_right (fun hc => h hc.2.1)
        simpa [h, z] using ih
  rw [truncPairs, general, crossTurns]
  have hab : regSize (leftReg r) + regSize (rightReg r) = regSize r := by simp [regSize_leftReg, regSize_rightReg]; omega
  rw [hab]
  congr 2
  rw [CrossPair.all, List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  simp_rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rfl

private noncomputable abbrev normalization (N : ℕ) : ℂ := 1 / Real.sqrt (N : ℝ)

private theorem kernel_split_eval (r : Reg) (m : ℕ) (b : Model.qs.Basis)
    (R L : LowGate)
    (hR : ∀ c, evalLowCLM R (Model.qs.ket c) = truncKernelState (rightReg r) m c)
    (hL : ∀ c, evalLowCLM L (Model.qs.ket c) = truncKernelState (leftReg r) m c) :
    evalLowCLM (.RadixReverse r (regSize r/2))
      (evalLowCLM L (evalLowCLM (phaseProgram (truncPairs r m)) (evalLowCLM R (Model.qs.ket b)))) =
      truncKernelState r m b := by
  let l := leftReg r
  let t := rightReg r
  let a := regSize l
  let d := regSize t
  let A := ASize l
  let B := ASize t
  let x := RegEncoding.toNat r b
  let xL := RegEncoding.toNat l b
  let xH := RegEncoding.toNat t b
  let U := evalLowCLM (phaseProgram (truncPairs r m))
  let P := evalLowCLM (.RadixReverse r (regSize r/2))
  have ha : a = regSize r / 2 := regSize_leftReg r
  have hd : d = regSize r - regSize r / 2 := regSize_rightReg r
  have hnd : a+d = regSize r := by omega
  have hAB : A*B = ASize r := Asize_eq_lr r _ (Nat.div_le_self _ 2)
  have readX : x = 2^a*xH+xL := by
    have h := RegEncoding.toNat_split (r := r) (b := b) (m := ⟨regSize r/2, Nat.div_le_self _ _⟩)
    change x = xL + 2^a*xH at h
    rw [h, Nat.add_comm]
  have leftRead (j : Fin B) : RegEncoding.toNat l (RegEncoding.writeNat t j.val b) = xL :=
    toNat_left_after_write_right Model.qs r b j.val
  have middle (j : Fin B) : U (Model.qs.ket (RegEncoding.writeNat t j.val b)) =
      turnPhase (crossTurns a d m xL j.val) • Model.qs.ket (RegEncoding.writeNat t j.val b) := by
    have h := eval_truncMiddle_ket r m (RegEncoding.writeNat t j.val b)
    change U _ = turnPhase (crossTurns a d m (RegEncoding.toNat l _) (RegEncoding.toNat t _)) • _ at h
    rw [leftRead, RegEncoding.toNat_writeNat_of_lt t j.val b j.isLt] at h
    exact h
  have perm (j : Fin B) (i : Fin A) :
      P (Model.qs.ket (RegEncoding.writeNat l i.val (RegEncoding.writeNat t j.val b))) =
        Model.qs.ket (RegEncoding.writeNat r (B*i.val+j.val) b) := by
    have h := RadixReverseSemantics.eval_RadixReverse_ket (qs := Model.qs) (r := r)
      (m := regSize r/2) (b := b) (kL := i.val) (kH := j.val) (Nat.div_le_self _ _) i.isLt j.isLt
    change Model.qs.eval (.RadixReverse r (regSize r/2)) _ = _
    exact h
  have normEq : normalization (ASize r) = normalization B * normalization A := by
    change normalization (2^regSize r) = normalization (2^d) * normalization (2^a)
    rw [ha, hd, mul_comm]
    exact qft_norm_split _ _ (Nat.div_le_self _ _)
  let f := fun y => turnPhase (truncKernelTurns (regSize r) m x y) • Model.qs.ket (RegEncoding.writeNat r y b)
  have reindex := radix_reverse_reindex_sum A B (by simp [B, ASize]) f
  rw [hAB] at reindex
  change P (evalLowCLM L (U (evalLowCLM R _))) = normalization (ASize r) • ∑ y : Fin (ASize r), f y.val
  rw [normEq, ← reindex, hR]
  unfold truncKernelState
  simp only [map_smul, map_sum]
  simp only [Finset.smul_sum, smul_smul, f]
  apply sum_congr rfl
  intro j _
  rw [middle j, map_smul, hL]
  simp only [truncKernelState, map_smul, map_sum, Finset.smul_sum, smul_smul]
  apply sum_congr rfl
  intro i _
  rw [perm j i, leftRead j]
  congr 1
  have phases := truncKernel_split a d m xL xH i.val j.val (RegEncoding.toNat_lt_ASize l b) j.isLt
  rw [hnd, ← readX] at phases
  change _ = (normalization B * normalization A) * turnPhase (truncKernelTurns (regSize r) m x (B*i.val+j.val))
  rw [show (2:ℕ)^d = B from rfl] at phases
  rw [phases, turnPhase_add, turnPhase_add]
  dsimp only [normalization, A, B, l, t, xH, a, d]
  ring

private theorem kernel_small (r : Reg) (m : ℕ) (hm : 1 ≤ m) (hr : regSize r ≤ 1) (b : Model.qs.Basis) :
    evalHighCLM (.QFT (.ofReg r)) (Model.qs.ket b) = truncKernelState r m b := by
  rw [evalHighCLM_apply, QFTSemantics.eval_QFT_ket]
  unfold truncKernelState
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  let x := RegEncoding.toNat r b
  have hx : x < 2^regSize r := RegEncoding.toNat_lt_ASize r b
  have hy : y.val < 2^regSize r := y.isLt
  change qftPhase (2^regSize r) x y.val = turnPhase (truncKernelTurns (regSize r) m x y.val)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hn | hn
  · rw [hn]
    have hz : x = 0 := by simpa [hn] using hx
    simp [hz, qftPhase, ωPow, turnPhase, truncKernelTurns]
  · rw [hn]
    have hx : x < 2 := by simpa [hn] using hx
    have hy : y.val < 2 := by simpa [hn] using hy
    have hx' : x = 0 ∨ x = 1 := by omega
    have hy' : y.val = 0 ∨ y.val = 1 := by omega
    rcases hx' with he | he <;> rcases hy' with hf | hf <;>
      norm_num [he, hf, qftPhase, ωPow, turnPhase, truncKernelTurns, truncTerm, hm, omega_two,
        Complex.exp_pi_mul_I]
    rw [show (2:ℂ) * (Real.pi:ℂ) * (1/2) * Complex.I = (Real.pi:ℂ)*Complex.I by ring,
      Complex.exp_pi_mul_I]

/-- Balanced triangular CT evaluates to the normalized common Fourier kernel on each global ket. -/
theorem eval_truncPlan_kernel (r : Reg) (m : ℕ) (hm : 1 ≤ m) (b : Model.qs.Basis) :
    evalLowCLM (lowerPlan (truncPlan r m)) (Model.qs.ket b) = truncKernelState r m b := by
  by_cases hr : regSize r ≤ 1
  · rw [trunc_exact_limit r m (by omega), evalLowCLM_apply, eval_directPlan]
    exact kernel_small r m hm hr b
  · rw [truncPlan]
    simp only [show ¬regSize r = 0 by omega, show ¬regSize r = 1 by omega, ↓reduceDIte]
    exact kernel_split_eval r m b (lowerPlan (truncPlan (rightReg r) m)) (lowerPlan (truncPlan (leftReg r) m))
      (eval_truncPlan_kernel (rightReg r) m hm) (eval_truncPlan_kernel (leftReg r) m hm)
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

end ArithmeticAQFT
