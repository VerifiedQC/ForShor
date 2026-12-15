/-
Provenance (VE-P8 promotion). `sf_runs/VE-P8/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2a`
at 5be614020; check-final PASS, every target kernel-checked, axioms [propext, Classical.choice, Quot.sound]; sf-judge
and the sonnet/opus reference judges faithful; transcript clean). Claims: GradPrep, GradKick, GradRows. Verbatim except: reference-name
aliases in `Shor.VE2.Reference` (`packages/VE-P8/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks
appended. The import `ForShor.ShorVerification.Model.Standard.Arith` is kept: it supplies the pure
`tcModWidth` arithmetic lemmas `Shor.Model.tcModWidth_{congr,cast,lt,of_lt}`; no model instance is used.
-/
import ForShor.Extensions.VE2.Gradient
import ForShor.ShorVerification.Model.Standard.Arith

open Shor

namespace Shor.VE2.Grad

/-- one preparation step on bit `i` of `B` (same body as the fold step of `prepGrad`). -/
def sf_step (B : Reg) (i : ℕ) : LowGate :=
  LowGate.H (W1.Lookup.qAt B i) ;;
    LowGate.Phase (W1.Lookup.qAt B i) (-(2 ^ (i + 1) : ℚ) / 2 ^ B.width)

/-- the first `j` steps of `prepGrad`. -/

def sf_pre (B : Reg) (j : ℕ) : LowGate :=
  (List.range j).foldl (fun acc i => acc ;; sf_step B i) LowGate.id

/-- coefficient `c_j(k) = (1/√2)^j * exp(-(2π k/N) I)`. -/

noncomputable def sf_c (w j k : ℕ) : ℂ :=
  (((1 / Real.sqrt 2) ^ j : ℝ) : ℂ) *
    Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ w : ℝ) * Complex.I)

/-- N1a: finite-sum linearity of `evalL`. -/

theorem sf_evalL_sum {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] {ι : Type*} (L : LowGate)
    (s : Finset ι) (f : ι → qs.State) :
    LowerGateClass.evalL L (∑ k ∈ s, f k) = ∑ k ∈ s, LowerGateClass.evalL L (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LowerGateClass.evalL_add, ih]

/-- N1b: finite-sum linearity of `eval`. -/

theorem sf_eval_sum {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] {ι : Type*} (U : Gate)
    (s : Finset ι) (f : ι → qs.State) :
    qs.eval U (∑ k ∈ s, f k) = ∑ k ∈ s, qs.eval U (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact GateSemanticsCore.eval_add (qs := qs) U _ _

/-- N2: bit read after a register write. -/

theorem sf_bit_qAt_writeNat {qs : QSemantics} [RegEncoding qs.Basis] (B : Reg) (i v : ℕ)
    (b : qs.Basis) (hi : i < B.width) (hv : v < 2 ^ B.width) :
    RegEncoding.bit (W1.Lookup.qAt B i) (RegEncoding.writeNat B v b) = v.testBit i := by
  rw [W1.Lookup.bit_qAt B (RegEncoding.writeNat B v b) hi,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (by simpa [ASize, regSize] using hv)]

/-- N3: insert one bit into a register write. -/

theorem sf_insert_bit {qs : QSemantics} [RegEncoding qs.Basis] (B : Reg) (j k c : ℕ)
    (b : qs.Basis) (hj : j < B.width) (hk : k < 2 ^ j) (hc : c < 2) :
    RegEncoding.writeNat (qubitReg (W1.Lookup.qAt B j)) c (RegEncoding.writeNat B k b) =
      RegEncoding.writeNat B (k + c * 2 ^ j) b := by
  have tb : ∀ i, Nat.testBit (k + c * 2^j) i = if i = j then decide (c = 1) else Nat.testBit k i := by
    intro i
    interval_cases c
    · by_cases h : i = j
      · subst h; simp [Nat.testBit_lt_two_pow hk]
      · simp [h]
    · have hor : k + 1 * 2^j = 2^j ||| k := by
        have := Nat.two_pow_add_eq_or_of_lt hk 1
        simpa [add_comm] using this
      rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst h; simp [Nat.testBit_lt_two_pow hk]
      · simp [h, Ne.symm h]
  have hlt : k + c * 2 ^ j < 2 ^ B.width := by
    have : 2 ^ (j+1) ≤ 2 ^ B.width := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : c * 2 ^ j ≤ 2 ^ j := by
      interval_cases c <;> simp
    have : 2 ^ (j+1) = 2 ^ j + 2 ^ j := by ring
    omega
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = W1.Lookup.qAt B j
  · subst hp
    rw [Shor.bit_writeNat_qubitReg _ _ _ hc,
      sf_bit_qAt_writeNat B j _ b hj hlt, tb j]
    interval_cases c <;> simp
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)]
    by_cases hpB : p ∈ B.qubits
    · obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt B).1 hpB
      have hij : i ≠ j := fun h => hp (by rw [h])
      rw [sf_bit_qAt_writeNat B i _ b hi (lt_trans hk (by
            exact Nat.pow_lt_pow_right (by norm_num) hj)),
        sf_bit_qAt_writeNat B i _ b hi hlt, tb i]
      simp [hij]
    · rw [RegEncoding.bit_writeNat_out _ _ _ _ hpB, RegEncoding.bit_writeNat_out _ _ _ _ hpB]

/-- N4: prefix decomposition of `prepGrad`. -/

theorem sf_prepGrad_eq_pre (B : Reg) : prepGrad B = sf_pre B B.width := by
  rfl

theorem sf_pre_succ (B : Reg) (j : ℕ) : sf_pre B (j + 1) = sf_pre B j ;; sf_step B j := by
  simp [sf_pre, List.range_succ, List.foldl_append]

/-- N5: one-step invariant. -/

theorem sf_tb_ins (k j c i : ℕ) (hk : k < 2^j) (hc : c < 2) :
    Nat.testBit (k + c * 2^j) i = if i = j then decide (c = 1) else Nat.testBit k i := by
  interval_cases c
  · by_cases h : i = j
    · subst h; simp [Nat.testBit_lt_two_pow hk]
    · simp [h]
  · have hor : k + 1 * 2^j = 2^j ||| k := by
      have := Nat.two_pow_add_eq_or_of_lt hk 1
      simpa [add_comm] using this
    rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp [Nat.testBit_lt_two_pow hk]
    · simp [h, Ne.symm h]

/-- the per-basis-vector action of one step. -/

theorem sf_step_ket {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (B : Reg) (j : ℕ) (b : qs.Basis) (hj : j < B.width) (k : ℕ) (hk : k < 2 ^ j) :
    LowerGateClass.evalL (sf_step B j) (qs.ket (RegEncoding.writeNat B k b)) =
      ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
        (qs.ket (RegEncoding.writeNat B k b) +
          Complex.exp (-(2 * Real.pi * (2 ^ j : ℝ) / 2 ^ B.width : ℝ) * Complex.I) •
            qs.ket (RegEncoding.writeNat B (k + 2 ^ j) b)) := by
  have hkw : k < 2 ^ B.width :=
    lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hj.le)
  have hk2 : k + 2 ^ j < 2 ^ B.width := by
    have : 2 ^ (j + 1) ≤ 2 ^ B.width := Nat.pow_le_pow_right (by norm_num) hj
    rw [pow_succ] at this; omega
  have hb0 : RegEncoding.bit (W1.Lookup.qAt B j) (RegEncoding.writeNat B k b) = false := by
    rw [sf_bit_qAt_writeNat B j k b hj hkw]; exact Nat.testBit_lt_two_pow hk
  have hb1 : RegEncoding.bit (W1.Lookup.qAt B j) (RegEncoding.writeNat B (k + 2 ^ j) b) = true := by
    rw [sf_bit_qAt_writeNat B j (k + 2 ^ j) b hj hk2]
    have := sf_tb_ins k j 1 j hk (by norm_num)
    simpa using this
  have e0 := sf_insert_bit B j k 0 b hj hk (by norm_num)
  have e1 := sf_insert_bit B j k 1 b hj hk (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at e0 e1
  unfold sf_step
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_H_ket, hb0, e0, e1]
  simp only [Bool.false_eq_true, ite_false, one_smul]
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
    LowerGateClass.evalL_Phase_ket, LowerGateClass.evalL_Phase_ket, hb0, hb1]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  congr 3
  unfold Angle.toReal
  push_cast
  ring_nf

/-- N5: one-step invariant. -/

theorem sf_step_invariant {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (B : Reg) (j : ℕ) (b : qs.Basis) (hj : j < B.width) :
    LowerGateClass.evalL (sf_step B j)
        (∑ k ∈ Finset.range (2 ^ j), sf_c B.width j k • qs.ket (RegEncoding.writeNat B k b)) =
      ∑ k ∈ Finset.range (2 ^ (j + 1)),
        sf_c B.width (j + 1) k • qs.ket (RegEncoding.writeNat B k b) := by

  rw [sf_evalL_sum]
  have h1 : ∀ k ∈ Finset.range (2 ^ j),
      LowerGateClass.evalL (sf_step B j) (sf_c B.width j k • qs.ket (RegEncoding.writeNat B k b)) =
        sf_c B.width (j + 1) k • qs.ket (RegEncoding.writeNat B k b) +
        sf_c B.width (j + 1) (2 ^ j + k) • qs.ket (RegEncoding.writeNat B (2 ^ j + k) b) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [LowerGateClass.evalL_smul, sf_step_ket B j b hj k hk]
    simp only [smul_add, smul_smul]
    rw [add_comm (2 ^ j) k]
    congr 1
    · congr 1
      unfold sf_c
      push_cast
      rw [pow_succ]
      field_simp
    · congr 1
      unfold sf_c
      push_cast
      rw [pow_succ]
      have : Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) + 2 ^ j) / 2 ^ B.width) * Complex.I) =
          Complex.exp (-(2 * (Real.pi : ℂ) * k / 2 ^ B.width) * Complex.I) *
          Complex.exp (-(2 * (Real.pi : ℂ) * 2 ^ j / 2 ^ B.width) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  rw [h2, Finset.sum_range_add]

/-- N6 (i): base case. -/

theorem sf_base {qs : QSemantics} [RegEncoding qs.Basis] (B : Reg) (b : qs.Basis)
    (h : RegEncoding.toNat B b = 0) :
    ∑ k ∈ Finset.range (2 ^ 0), sf_c B.width 0 k • qs.ket (RegEncoding.writeNat B k b) =
      qs.ket b := by
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
  have : sf_c B.width 0 0 = 1 := by simp [sf_c]
  rw [this, one_smul, ← h, RegEncoding.writeNat_toNat]

/-- N6 (ii): square-root normalisation. -/

theorem sf_sqrt_norm (w : ℕ) : (1 / Real.sqrt 2) ^ w = 1 / Real.sqrt (2 ^ w) := by
  rw [one_div, one_div, inv_pow]
  congr 1
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]

/-- N7 (C1): the preparation. -/

theorem sf_gradPrep (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    GradPrep qs := by
  intro B b hb
  have hinv : ∀ j, j ≤ B.width → LowerGateClass.evalL (sf_pre B j) (qs.ket b) =
      ∑ k ∈ Finset.range (2 ^ j), sf_c B.width j k • qs.ket (RegEncoding.writeNat B k b) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : sf_pre B 0 = LowGate.id := by simp [sf_pre]
      rw [this, LowerGateClass.evalL_id, sf_base B b hb]
    | succ j ih =>
      intro hj
      rw [sf_pre_succ, LowerGateClass.evalL_seq, ih (by omega), sf_step_invariant B j b (by omega)]
  rw [sf_prepGrad_eq_pre, hinv B.width le_rfl]
  unfold gradState
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  unfold sf_c
  rw [sf_sqrt_norm]

/-- N8: `AddScaled` acts as a shift on basis states. -/

theorem sf_addScaled_shift {qs : QSemantics} [RegEncoding qs.Basis] (B src : ExtReg)
    (ng : Bool) (sh k : ℕ) (b : qs.Basis) (hd : ExtReg.ActiveDisjoint B src)
    (hk : k < 2 ^ B.active.width) :
    addScaledBasis B src ng sh (RegEncoding.writeNat B.active k b) =
      RegEncoding.writeNat B.active
        (tcModWidth B.active.width
          ((k : ℤ) + (if ng then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b)) b := by
  have hd' : src.active.qubits.Disjoint B.active.qubits := hd.symm
  have hk' : k < ASize B.active := hk
  unfold addScaledBasis
  rw [dite_eq_left hd]
  have h1 : extToInt B (RegEncoding.writeNat B.active k b) = tcDecodeWidth B.active.width k := by
    simp only [extToInt, ExtReg.toNat, RegEncoding.toNat_writeNat_of_lt _ _ _ hk']
    rfl
  have h2 : extToInt src (RegEncoding.writeNat B.active k b) = extToInt src b := by
    simp only [extToInt, ExtReg.toNat, W1.Lookup.toNat_writeNat_disjoint hd']
  rw [h1, h2, writeNat_writeNat_same]
  congr 1
  apply Shor.Model.tcModWidth_congr
  have h3 : tcDecodeWidth B.active.width k % 2 ^ B.width = (k : ℤ) % 2 ^ B.width :=
    Shor.Model.tcDecodeWidth_emod B.active.width k
  rw [Int.add_emod, h3, ← Int.add_emod]

/-- N9 (a): periodic phase. -/

theorem sf_phase_shift (w k : ℕ) (a : ℤ) (hk : k < 2 ^ w) :
    Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ w : ℝ) * Complex.I) =
      kick w a * Complex.exp (-(2 * Real.pi *
        ((tcModWidth w ((k : ℤ) + a) : ℕ) : ℝ) / 2 ^ w : ℝ) * Complex.I) := by
  have _ := hk
  have hN : (0 : ℤ) < 2 ^ w := by positivity
  set σ := tcModWidth w ((k : ℤ) + a) with hσ
  have hc : (σ : ℤ) = ((k : ℤ) + a) % 2 ^ w := Shor.Model.tcModWidth_cast w _
  have hdiv := Int.emod_add_mul_ediv ((k : ℤ) + a) (2 ^ w)
  set t : ℤ := ((k : ℤ) + a) / 2 ^ w with ht
  have key : (a : ℂ) = σ + 2 ^ w * t - k := by
    have : (a : ℤ) = σ + 2 ^ w * t - k := by rw [hc]; linarith
    exact_mod_cast this
  unfold kick
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-t, ?_⟩
  have hN' : (2 : ℝ) ^ w ≠ 0 := by positivity
  push_cast
  rw [key]
  have hN'' : (2 : ℂ) ^ w ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

/-- N9 (b): the reindexing is a bijection of `range (2^w)`. -/

theorem sf_shift_bij (w : ℕ) (a : ℤ) :
    Set.BijOn (fun k : ℕ => tcModWidth w ((k : ℤ) + a))
      (↑(Finset.range (2 ^ w)) : Set ℕ) (↑(Finset.range (2 ^ w)) : Set ℕ) := by
  have hN : (0 : ℤ) < 2 ^ w := by positivity
  have hmaps : ∀ c : ℤ, tcModWidth w c ∈ Finset.range (2 ^ w) := fun c =>
    Finset.mem_range.2 (Shor.Model.tcModWidth_lt w c)
  refine Set.InvOn.bijOn (f' := fun m : ℕ => tcModWidth w ((m : ℤ) - a)) ?_ ?_ ?_
  · constructor
    · intro k hk
      have hk' : k < 2 ^ w := Finset.mem_range.1 hk
      show tcModWidth w (((tcModWidth w ((k : ℤ) + a) : ℕ) : ℤ) - a) = k
      rw [← Shor.Model.tcModWidth_of_lt hk']
      apply Shor.Model.tcModWidth_congr
      rw [Shor.Model.tcModWidth_cast]
      simp
    · intro m hm
      have hm' : m < 2 ^ w := Finset.mem_range.1 hm
      show tcModWidth w (((tcModWidth w ((m : ℤ) - a) : ℕ) : ℤ) + a) = m
      rw [← Shor.Model.tcModWidth_of_lt hm']
      apply Shor.Model.tcModWidth_congr
      rw [Shor.Model.tcModWidth_cast]
      simp
  · intro k _
    exact hmaps _
  · intro m _
    exact hmaps _

/-- N10 (C2): one row kicks back. -/

theorem sf_gradKick (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    GradKick qs := by
  intro B src ng sh b hd
  set w := B.active.width with hw
  set a : ℤ := (if ng then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b with ha
  have hrw : ∀ k ∈ Finset.range (2 ^ w),
      qs.eval (Gate.AddScaled B src ng sh)
        ((((1 / Real.sqrt (2 ^ w) : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ w : ℝ) * Complex.I)) •
          qs.ket (RegEncoding.writeNat B.active k b)) =
      (kick w a * (((1 / Real.sqrt (2 ^ w) : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi *
            ((tcModWidth w ((k : ℤ) + a) : ℕ) : ℝ) / 2 ^ w : ℝ) * Complex.I))) •
          qs.ket (RegEncoding.writeNat B.active (tcModWidth w ((k : ℤ) + a)) b) := by
    intro k hk
    have hk' : k < 2 ^ w := Finset.mem_range.1 hk
    rw [qs.eval_smul, ArithmeticSemantics.eval_AddScaled_ket_total,
      sf_addScaled_shift B src ng sh k b hd hk', sf_phase_shift w k a hk']
    congr 1
    ring
  unfold gradState
  rw [sf_eval_sum, Finset.sum_congr rfl hrw, Finset.smul_sum]
  simp_rw [smul_smul]
  have hb := sf_shift_bij w a
  exact Finset.sum_nbij (fun k => tcModWidth w ((k : ℤ) + a)) hb.mapsTo hb.injOn hb.surjOn
    (fun k _ => rfl)

/-- N11 (C3): a row list kicks back its total weight. -/

theorem sf_gradRows (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    GradRows qs := by
  intro B src rows b hd
  induction rows with
  | nil =>
    simp only [rowsGate, rowsWeight, zero_mul, kick, Int.cast_zero, mul_zero, zero_div,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    exact qs.eval_id _
  | cons r l ih =>
    obtain ⟨sh, ng⟩ := r
    have hK := sf_gradKick qs B src ng sh b hd
    simp only [rowsGate]
    rw [qs.eval_seq, hK, qs.eval_smul, ih, smul_smul]
    congr 1
    simp only [rowsWeight, kick, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end Shor.VE2.Grad


namespace Shor.VE2.Reference
open Shor Shor.VE2.Grad

/-- Reference-name alias (`packages/VE-P8/_judge/Reference.lean`). -/
theorem ve_p8_prep (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : GradPrep qs :=
  Shor.VE2.Grad.sf_gradPrep qs

/-- Reference-name alias (`packages/VE-P8/_judge/Reference.lean`). -/
theorem ve_p8_kick (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : GradKick qs :=
  Shor.VE2.Grad.sf_gradKick qs

/-- Reference-name alias (`packages/VE-P8/_judge/Reference.lean`). -/
theorem ve_p8_rows (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : GradRows qs :=
  Shor.VE2.Grad.sf_gradRows qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p8_prep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p8_prep

/-- info: 'Shor.VE2.Reference.ve_p8_kick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p8_kick

/-- info: 'Shor.VE2.Reference.ve_p8_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p8_rows
