import ApproxQFT.Construction.CooleyTukey
import ApproxQFT.Proofs.Diagonal
import ApproxQFT.Proofs.TruncatedKernelDefs

namespace ArithmeticAQFT
open Shor Shor.LowerGateClass

theorem highPart_add_rem (w u x : ℕ) : highPart w u x + x % 2^(w-u) = x := by
  unfold highPart
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem highPart_le (w u x : ℕ) : highPart w u x ≤ x := by
  have := highPart_add_rem w u x
  omega

theorem residual_expansion (a b u v x y : ℕ) :
    x*y - highPart a u x * highPart b v y =
      highPart a u x * (y % 2^(b-v)) + (x % 2^(a-u)) * y := by
  apply Nat.sub_eq_of_eq_add
  calc
    x*y = (highPart a u x + x % 2^(a-u))*y := by rw [highPart_add_rem]
    _ = highPart a u x * y + (x % 2^(a-u))*y := Nat.add_mul ..
    _ = _ := by
      conv_lhs => lhs; rw [← highPart_add_rem b v y, Nat.mul_add]
      omega

/-- Monotonicity in the high and low parts independently, valid across every basis input. -/
theorem residual_mono {a b u v x y x' y' : ℕ}
    (hx : highPart a u x ≤ highPart a u x') (hy : highPart b v y ≤ highPart b v y')
    (hrx : x % 2^(a-u) ≤ x' % 2^(a-u)) (hry : y % 2^(b-v) ≤ y' % 2^(b-v)) :
    x*y - highPart a u x * highPart b v y ≤ x'*y' - highPart a u x' * highPart b v y' := by
  have hword : y ≤ y' := by
    simpa only [highPart_add_rem] using Nat.add_le_add hy hry
  rw [residual_expansion, residual_expansion]
  exact Nat.add_le_add (Nat.mul_le_mul hx hry) (Nat.mul_le_mul hrx hword)

private theorem ones_rem (w u : ℕ) : (2^w-1) % 2^(w-u) = 2^(w-u)-1 := by
  have hpow : 2^w = 2^(w-u)*2^(min w u) := by rw [← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_sub_mod (x := 0) (by positivity), Nat.zero_mod]

theorem phaseResidual_max {a b u v x y : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    ((x*y - highPart a u x * highPart b v y : ℕ) : ℚ) / 2^(a+b) ≤ phaseResidual a b u v := by
  unfold phaseResidual
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have hx' : x ≤ 2^a-1 := by omega
  have hy' : y ≤ 2^b-1 := by omega
  have hl : highPart a u x ≤ highPart a u (2^a-1) :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right hx')
  have rx := Nat.mod_lt x (show 0 < 2^(a-u) by positivity)
  have ry := Nat.mod_lt y (show 0 < 2^(b-v) by positivity)
  apply residual_mono hl (Nat.mul_le_mul_right _ (Nat.div_le_div_right hy'))
  · rw [ones_rem]; omega
  · rw [ones_rem]; omega

/-- Unsigned high-word product divided by the full radix, in turns. -/
def retainedTurns (a b u v x y : ℕ) : ℚ :=
  ((highPart a u x * highPart b v y : ℕ) : ℚ) / 2^(a+b)

def productTurns (a b x y : ℕ) : ℚ := ((x*y : ℕ) : ℚ) / 2^(a+b)

theorem leadingTerm_sum {Basis : Type*} [RegEncoding Basis] (r : Reg) (t : ℕ) (b : Basis) :
    (((leadingIndices r.width t).map (unsignedTerm r)).map (signedTermValue b)).sum =
      (highPart r.width t (RegEncoding.toNat r b) : ℤ) := by
  let x := RegEncoding.toNat r b
  let s := r.width - t
  let u := min r.width t
  have hs : r.width - min r.width t = s := by dsimp [s]; omega
  have total : 2^r.width = 2^u * 2^s := by rw [← pow_add]; congr 1; dsimp [u,s]; omega
  have hx : x / 2^s < 2^u := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← total]
    exact RegEncoding.toNat_lt_ASize r b
  have h := sum_two_pow_toNat_testBit u (x / 2^s) hx
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [leadingIndices, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  have hn : (∑ i : Fin u, 2^s * (2^i.val * ((x / 2^s).testBit i.val).toNat)) = highPart r.width t x := by
    rw [← Finset.mul_sum, h, Nat.mul_comm]
    rfl
  calc
    _ = ∑ i : Fin u, ((2^s * (2^i.val * ((x / 2^s).testBit i.val).toNat) : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hb := RegEncoding.bit_eq_testBit_toNat r b (leadingIndex r.width t i)
      have hb' : (x / 2^s).testBit i.val = x.testBit (s+i.val) := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      simp only [Function.comp_apply, signedTermValue, unsignedTerm, basisBitInt]
      simp only [hb]
      simp only [leadingIndex, hs, show RegEncoding.toNat r b = x from rfl, hb', pow_add]
      cases x.testBit (s+i.val) <;> simp
    _ = _ := by exact_mod_cast hn

theorem eval_leadingMiddle_ket (r : Reg) (t : ℕ) (b : Model.qs.Basis) :
    evalLowCLM (phaseProgram (leadingPairs r t)) (Model.ket b) =
      turnPhase (retainedTurns (leftReg r).width (rightReg r).width t t
        (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)) • Model.ket b := by
  change evalL (qs := Model.qs) _ (Model.qs.ket b) = _
  rw [eval_phaseProgram_ket]
  congr 2
  have h := sum_signedPairExponent (qftPhi (regSize r)) b
    ((leadingIndices (leftReg r).width t).map (unsignedTerm (leftReg r)))
    ((leadingIndices (rightReg r).width t).map (unsignedTerm (rightReg r)))
  rw [leadingTerm_sum, leadingTerm_sum] at h
  simp only [leadingPairs, List.map_flatMap, List.map_map, CrossPair.exponent,
    List.flatMap_map, Function.comp_def] at h ⊢
  rw [h]
  have hab : (leftReg r).width + (rightReg r).width = regSize r := by
    change regSize (leftReg r) + regSize (rightReg r) = _
    simp only [regSize_leftReg, regSize_rightReg]
    omega
  simp only [retainedTurns, hab, qftPhi, Angle.toReal]
  push_cast
  ring

theorem eval_productMiddle_ket (r : Reg) (b : Model.qs.Basis) :
    evalLowCLM (phaseProgram (CrossPair.all r)) (Model.ket b) =
      turnPhase (productTurns (leftReg r).width (rightReg r).width
        (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)) • Model.ket b := by
  let t := max (leftReg r).width (rightReg r).width
  have hl : (leftReg r).width ≤ t := le_max_left ..
  have hr : (rightReg r).width ≤ t := le_max_right ..
  simpa only [leadingPairs, leadingIndices_full _ _ hl, leadingIndices_full _ _ hr, CrossPair.all,
    retainedTurns, productTurns, highPart, Nat.sub_eq_zero_of_le hl, Nat.sub_eq_zero_of_le hr,
    pow_zero, Nat.div_one, Nat.mul_one] using eval_leadingMiddle_ket r t b

theorem retained_chord {a b u v x y : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    ‖turnPhase (retainedTurns a b u v x y) - turnPhase (productTurns a b x y)‖ ≤
      ((44/7 * phaseResidual a b u v : ℚ) : ℝ) := by
  let s := retainedTurns a b u v x y
  let d : ℚ := ((x*y - highPart a u x * highPart b v y : ℕ) : ℚ) / 2^(a+b)
  have dh : 0 ≤ d := by dsimp [d]; positivity
  have split : productTurns a b x y = d+s := by
    unfold d s productTurns retainedTurns
    rw [Nat.cast_sub (Nat.mul_le_mul (highPart_le ..) (highPart_le ..))]
    ring
  rw [split, turnPhase_add, norm_sub_rev, ← sub_one_mul]
  rw [norm_mul, show ‖turnPhase s‖ = 1 from Model.norm_exp_real_mul_I _, mul_one]
  have hp : 0 ≤ 2 * Real.pi * (d : ℝ) := by positivity
  have chord := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (d : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg hp] at chord
  refine (by simpa only [turnPhase, mul_comm Complex.I] using chord :
      ‖turnPhase d - 1‖ ≤ 2 * Real.pi * (d : ℝ)).trans ?_
  have hd : (d : ℝ) ≤ (phaseResidual a b u v : ℝ) := by
    exact_mod_cast (show d ≤ phaseResidual a b u v from phaseResidual_max hx hy)
  have hπ : 2*Real.pi ≤ (44/7 : ℝ) := by linarith [Real.pi_lt_d4]
  push_cast
  exact mul_le_mul hπ hd (by exact_mod_cast dh) (by norm_num)

/-- Uniform on the full ambient state, including entangled spectators. -/
theorem leadingMiddle_error (r : Reg) (t : ℕ) (ψ : Model.State) :
    ‖evalLowCLM (phaseProgram (leadingPairs r t)) ψ -
      evalLowCLM (phaseProgram (CrossPair.all r)) ψ‖ ≤
      ((44/7 * phaseResidual (leftReg r).width (rightReg r).width t t : ℚ) : ℝ) * ‖ψ‖ := by
  apply diagonal_error _ _ _ _ (eval_leadingMiddle_ket r t) (eval_productMiddle_ket r) _
    (by exact_mod_cast mul_nonneg (show (0:ℚ) ≤ 44/7 by norm_num) (phaseResidual_nonneg ..))
  intro b
  exact retained_chord (RegEncoding.toNat_lt_ASize (leftReg r) b) (RegEncoding.toNat_lt_ASize (rightReg r) b)

end ArithmeticAQFT
