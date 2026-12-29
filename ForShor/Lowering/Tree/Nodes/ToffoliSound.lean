import ForShor.Lowering.Tree.Nodes.ToffoliVariant

/-!
# Soundness of the dirty-target Toffoli variants

Proves the semantic claims stated in `ForShor.Lowering.Tree.Nodes.ToffoliVariant`
and the `WS6-toffoli-sound` claim package:

* `ancillaFree7T_eq_ccx`: for distinct wires `a, b, t`, `toffoliAncillaFree7T a b t`
  evaluates to `qs.ket (toffoliBasis a b t bs)` on every basis ket `bs` in every
  `LowerGateClass` semantics (exact equality, no global phase).
* `andCompute4T_eq_and`: for distinct wires `a, b, h`, `andCompute4T a b h` maps
  every basis ket `bs` with `RegEncoding.bit h bs = false` to
  `qs.ket (RegEncoding.writeNat (qubitReg h) (if bit a bs && bit b bs then 1 else 0) bs)`.
* `cleanHelper4TCompute_eq_ccx_with_and`: for distinct wires `a, b, h, t`,
  `toffoliCleanHelper4TCompute a b h t` maps every clear-helper basis ket `bs`
  to `CCX` on `t` with `h` holding `bit a bs && bit b bs`.
* `and_compute_with_s_not_and`: negative control showing that replacing the final
  `S†` (`Phase h (-(1/2))`) by `S` (`Phase h (1/2)`) maps `|1, 1, 0⟩` to `-|1, 1, 1⟩`
  instead of `|1, 1, 1⟩`.
-/

namespace ForShor.Lowering.Tree

open Shor

section BasisHelpers

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- Write one qubit of a basis state. -/
def wset (q : ℕ) (v : Bool) (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat (qubitReg q) (if v then 1 else 0) b

@[simp] theorem bit_wset_self (q : ℕ) (v : Bool) (b : qs.Basis) :
    RegEncoding.bit q (wset q v b) = v := by
  cases v <;> simp [wset]

theorem bit_wset_ne {p q : ℕ} (h : p ≠ q) (v : Bool) (b : qs.Basis) :
    RegEncoding.bit p (wset q v b) = RegEncoding.bit p b := by
  apply RegEncoding.bit_writeNat_out
  simpa [qubitReg, Reg.singleton] using h

@[simp] theorem wset_wset (q : ℕ) (v u : Bool) (b : qs.Basis) :
    wset q v (wset q u b) = wset q v b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases h : p = q
  · subst h; simp
  · simp [bit_wset_ne h]

theorem wset_self (q : ℕ) (b : qs.Basis) : wset q (RegEncoding.bit q b) b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases h : p = q
  · subst h; simp
  · simp [bit_wset_ne h]

theorem wset_eq_self {q : ℕ} {v : Bool} {b : qs.Basis} (h : RegEncoding.bit q b = v) :
    wset q v b = b := h ▸ wset_self q b

theorem wset_comm {p q : ℕ} (hpq : p ≠ q) (v u : Bool) (b : qs.Basis) :
    wset p v (wset q u b) = wset q u (wset p v b) := by
  apply RegEncoding.basis_ext
  intro x
  by_cases hx : x = p
  · subst hx; rw [bit_wset_self, bit_wset_ne hpq, bit_wset_self]
  · by_cases hy : x = q
    · subst hy; rw [bit_wset_ne (Ne.symm hpq), bit_wset_self, bit_wset_self]
    · rw [bit_wset_ne hx, bit_wset_ne hy, bit_wset_ne hy, bit_wset_ne hx]

theorem cnotBasis_eq_wset {c t : ℕ} (h : c ≠ t) (b : qs.Basis) :
    cnotBasis c t b = wset t (xor (RegEncoding.bit c b) (RegEncoding.bit t b)) b := by
  by_cases hc : RegEncoding.bit c b = true
  · cases ht : RegEncoding.bit t b <;> simp [cnotBasis, h, hc, ht, wset]
  · simp only [Bool.not_eq_true] at hc
    cases ht : RegEncoding.bit t b <;>
      simp [cnotBasis, h, hc, wset_eq_self ht]

theorem toffoliBasis_eq_wset {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (b : qs.Basis) :
    toffoliBasis c₁ c₂ t b
      = wset t (xor (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) (RegEncoding.bit t b)) b := by
  have hbad : ¬ (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) := by
    rintro (h | h | h)
    exacts [h12 h, h1t h, h2t h]
  by_cases hc : RegEncoding.bit c₁ b ∧ RegEncoding.bit c₂ b
  · cases ht : RegEncoding.bit t b <;>
      simp [toffoliBasis, hbad, hc, ht, wset]
  · have hf : (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) = false := by
      by_cases h1 : RegEncoding.bit c₁ b = true <;> by_cases h2 : RegEncoding.bit c₂ b = true <;>
        simp_all
    cases ht : RegEncoding.bit t b <;>
      simp [toffoliBasis, hbad, hc, hf, wset_eq_self ht]

end BasisHelpers

section Helpers

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- The scalar `e^{iπa}` one `LowGate.Phase _ a` applies. -/
noncomputable def om (a : ℚ) : ℂ := Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I)

@[simp] theorem om_zero : om 0 = 1 := by simp [om]

theorem om_add (a c : ℚ) : om a * om c = om (a + c) := by
  rw [om, om, om, ← Complex.exp_add, Angle.toReal_add]
  push_cast
  ring_nf

@[simp] theorem om_mul_om (z : ℂ) (a c : ℚ) : z * om a * om c = z * om (a + c) := by
  rw [mul_assoc, om_add]

@[simp] theorem om_one : om 1 = -1 := by
  have h : ((Angle.toReal (1 : ℚ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    simp [Angle.toReal]
  rw [om, h]
  exact Complex.exp_pi_mul_I

theorem om_half : om (1/2) = Complex.I := by
  have h : ((Angle.toReal (1/2 : ℚ) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
    simp [Angle.toReal]
    ring
  rw [om, h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem om_neg_half : om (-(1/2)) = -Complex.I := by
  have h : ((Angle.toReal (-(1/2) : ℚ) : ℝ) : ℂ) = -((Real.pi : ℂ) / 2) := by
    simp [Angle.toReal]
    ring
  rw [om, h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

theorem evalL_Phase_smul (q : ℕ) (a : ℚ) (z : ℂ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.Phase q a) (z • qs.ket b)
      = (if RegEncoding.bit q b then z * om a else z) • qs.ket b := by
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_Phase_ket]
  by_cases h : RegEncoding.bit q b = true <;> simp [h, om, smul_smul, mul_comm]

theorem evalL_CNOT_smul (c t : ℕ) (z : ℂ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.CNOT c t) (z • qs.ket b)
      = z • qs.ket (cnotBasis c t b) := by
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_CNOT_ket]

theorem evalL_H_wset (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.H q) (qs.ket b)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b)
            + (if RegEncoding.bit q b then (-1 : ℂ) else 1) • qs.ket (wset q true b)) :=
  LowerGateClass.evalL_H_ket q b

theorem invSqrt2_sq : ((1 / Real.sqrt (2 : ℝ) : ℂ)) * ((1 / Real.sqrt (2 : ℝ) : ℂ)) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem evalL_H_two (q : ℕ) (b : qs.Basis) (z₀ z₁ : ℂ) :
    LowerGateClass.evalL (LowGate.H q)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) • (z₀ • qs.ket (wset q false b)
          + z₁ • qs.ket (wset q true b)))
      = ((1 / 2 : ℂ) * (z₀ + z₁)) • qs.ket (wset q false b)
        + ((1 / 2 : ℂ) * (z₀ - z₁)) • qs.ket (wset q true b) := by
  have e0 : LowerGateClass.evalL (LowGate.H q) (qs.ket (wset q false b))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b) + (1 : ℂ) • qs.ket (wset q true b)) := by
    rw [evalL_H_wset, bit_wset_self]
    simp
  have e1 : LowerGateClass.evalL (LowGate.H q) (qs.ket (wset q true b))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (qs.ket (wset q false b) + (-1 : ℂ) • qs.ket (wset q true b)) := by
    rw [evalL_H_wset, bit_wset_self]
    simp
  have hc := invSqrt2_sq
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add, LowerGateClass.evalL_smul,
    LowerGateClass.evalL_smul, e0, e1]
  match_scalars
  · linear_combination (z₀ + z₁) * hc
  · linear_combination (z₀ - z₁) * hc

theorem evalL_H_two' (q : ℕ) (b : qs.Basis) (z₀ z₁ : ℂ) :
    LowerGateClass.evalL (LowGate.H q)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) • (z₁ • qs.ket (wset q true b)
          + z₀ • qs.ket (wset q false b)))
      = ((1 / 2 : ℂ) * (z₀ + z₁)) • qs.ket (wset q false b)
        + ((1 / 2 : ℂ) * (z₀ - z₁)) • qs.ket (wset q true b) := by
  rw [add_comm (z₁ • qs.ket (wset q true b)) (z₀ • qs.ket (wset q false b))]
  exact evalL_H_two q b z₀ z₁

/-- The target ladder inside `toffoliAncillaFree7T a b t`. -/
def af7Mid (a b t : ℕ) : LowGate :=
  LowGate.CNOT b t ;; LowGate.Phase t (-(1 / 4)) ;;
  LowGate.CNOT a t ;; LowGate.Phase t (1 / 4) ;;
  LowGate.CNOT b t ;; LowGate.Phase t (-(1 / 4)) ;;
  LowGate.CNOT a t ;; LowGate.Phase t (1 / 4) ;;
  LowGate.Phase b (1 / 4)

/-- The control block after the second `H t` in `toffoliAncillaFree7T a b t`. -/
def af7Tail (a b : ℕ) : LowGate :=
  LowGate.CNOT a b ;; LowGate.Phase b (-(1 / 4)) ;;
  LowGate.Phase a (1 / 4) ;; LowGate.CNOT a b

theorem evalL_af7Mid {a b t : ℕ} (hat : a ≠ t) (hbt : b ≠ t) {A B : Bool}
    {bs : qs.Basis} (hA : RegEncoding.bit a bs = A) (hB : RegEncoding.bit b bs = B)
    (z : ℂ) (v : Bool) :
    LowerGateClass.evalL (af7Mid a b t) (z • qs.ket (wset t v bs))
      = (z * om ((if A && B then (if v then (1/2 : ℚ) else -(1/2)) else 0)
            + (if B then 1/4 else 0))) • qs.ket (wset t v bs) := by
  have ka : ∀ w : Bool, cnotBasis a t (wset t w bs) = wset t (xor A w) bs := by
    intro w; rw [cnotBasis_eq_wset hat, bit_wset_ne hat, bit_wset_self, wset_wset, hA]
  have kb : ∀ w : Bool, cnotBasis b t (wset t w bs) = wset t (xor B w) bs := by
    intro w; rw [cnotBasis_eq_wset hbt, bit_wset_ne hbt, bit_wset_self, wset_wset, hB]
  have hB' : ∀ w : Bool, RegEncoding.bit b (wset t w bs) = B := by
    intro w; rw [bit_wset_ne hbt, hB]
  cases A <;> cases B <;> cases v <;>
    simp only [af7Mid, LowerGateClass.evalL_seq, evalL_CNOT_smul, evalL_Phase_smul,
      ka, kb, hB', bit_wset_self, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, ite_true, Bool.false_eq_true, ite_false, om_mul_om] <;>
    norm_num

theorem evalL_af7Tail {a b : ℕ} (hab : a ≠ b) {A B : Bool}
    {s : qs.Basis} (hA : RegEncoding.bit a s = A) (hB : RegEncoding.bit b s = B) (z : ℂ) :
    LowerGateClass.evalL (af7Tail a b) (z • qs.ket s)
      = (z * om (if B then (if A then (1/4 : ℚ) else -(1/4)) else 0)) • qs.ket s := by
  have k0 : cnotBasis a b s = wset b (xor A B) s := by
    rw [cnotBasis_eq_wset hab, hA, hB]
  have k1 : ∀ w : Bool, cnotBasis a b (wset b w s) = wset b (xor A w) s := by
    intro w; rw [cnotBasis_eq_wset hab, bit_wset_ne hab, bit_wset_self, wset_wset, hA]
  have hb : wset b B s = s := wset_eq_self hB
  have ha' : ∀ w : Bool, RegEncoding.bit a (wset b w s) = A := by
    intro w; rw [bit_wset_ne hab, hA]
  cases A <;> cases B <;>
    simp only [af7Tail, LowerGateClass.evalL_seq, evalL_CNOT_smul, evalL_Phase_smul,
      k0, k1, ha', hA, hB, hb, bit_wset_self, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, om_mul_om] <;>
    norm_num

/-- **C1 (`ancillaFree7T_eq_ccx`).** For distinct wires `a, b, t`, `toffoliAncillaFree7T a b t`
evaluates to `qs.ket (toffoliBasis a b t bs)` on every basis ket `bs`. -/
theorem ancillaFree7T_eq_ccx {a b t : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ancillaFree7TSoundStmt a b t := by
  intro qs _ _ bs
  generalize hA : RegEncoding.bit a bs = A
  generalize hB : RegEncoding.bit b bs = B
  generalize hx : RegEncoding.bit t bs = x
  have hfact : LowerGateClass.evalL (toffoliAncillaFree7T a b t) (qs.ket bs)
      = LowerGateClass.evalL (af7Tail a b)
          (LowerGateClass.evalL (LowGate.H t)
            (LowerGateClass.evalL (af7Mid a b t)
              (LowerGateClass.evalL (LowGate.H t) (qs.ket bs)))) := by
    simp [toffoliAncillaFree7T, af7Mid, af7Tail, LowerGateClass.evalL_seq]
  have hH1 : LowerGateClass.evalL (LowGate.H t) (qs.ket bs)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          ((1 : ℂ) • qs.ket (wset t false bs)
            + (if x then (-1 : ℂ) else 1) • qs.ket (wset t true bs)) := by
    rw [evalL_H_wset, hx, one_smul]
  have hM : LowerGateClass.evalL (af7Mid a b t)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          ((1 : ℂ) • qs.ket (wset t false bs)
            + (if x then (-1 : ℂ) else 1) • qs.ket (wset t true bs)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (((1 : ℂ) * om ((if A && B then if false then (1/2 : ℚ) else -(1/2) else 0) + (if B then 1/4 else 0)))
              • qs.ket (wset t false bs)
            + ((if x then (-1 : ℂ) else 1)
                * om ((if A && B then if true then (1/2 : ℚ) else -(1/2) else 0) + (if B then 1/4 else 0)))
              • qs.ket (wset t true bs)) := by
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      evalL_af7Mid hat hbt hA hB 1 false, evalL_af7Mid hat hbt hA hB _ true]
  have hAt : ∀ v : Bool, RegEncoding.bit a (wset t v bs) = A := fun v => by
    rw [bit_wset_ne hat, hA]
  have hBt : ∀ v : Bool, RegEncoding.bit b (wset t v bs) = B := fun v => by
    rw [bit_wset_ne hbt, hB]
  have hq1 : (1/2 : ℂ) * (om (1/4) + om (1/4)) * om (-(1/4)) = 1 := by
    rw [mul_assoc, add_mul, om_add]
    norm_num
  have hq2 : (1/2 : ℂ) * (om (-(1/4)) + om (3/4)) * om (1/4) = 0 := by
    rw [mul_assoc, add_mul, om_add, om_add]
    norm_num
  have hq3 : (1/2 : ℂ) * (om (-(1/4)) - om (3/4)) * om (1/4) = 1 := by
    rw [mul_assoc, sub_mul, om_add, om_add]
    norm_num
  have hq4 : (1/2 : ℂ) * (om (-(1/4)) + -om (3/4)) * om (1/4) = 1 := by
    rw [ ← sub_eq_add_neg, hq3]
  rw [toffoliBasis_eq_wset hab hat hbt, hA, hB, hx, hfact, hH1, hM, evalL_H_two,
    LowerGateClass.evalL_add,
    evalL_af7Tail hab (hAt false) (hBt false),
    evalL_af7Tail hab (hAt true) (hBt true)]
  cases A <;> cases B <;> cases x <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      one_mul, neg_one_mul] <;>
    norm_num [hq1, hq2, hq3, hq4]

/-- The middle of `andCompute4T a b h`, between the two `H h` gates. -/
def and4Mid (a b h : ℕ) : LowGate :=
  LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4)) ;;
  LowGate.CNOT a h ;; LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4))

theorem evalL_and4Mid {a b h : ℕ} (hah : a ≠ h) (hbh : b ≠ h) {A B : Bool}
    {bs : qs.Basis} (hA : RegEncoding.bit a bs = A) (hB : RegEncoding.bit b bs = B)
    (z : ℂ) (v : Bool) :
    LowerGateClass.evalL (and4Mid a b h) (z • qs.ket (wset h v bs))
      = (z * om (if A && B then (if v then (1/2 : ℚ) else -(1/2)) else 0))
          • qs.ket (wset h (xor A v) bs) := by
  have ka : ∀ w : Bool, cnotBasis a h (wset h w bs) = wset h (xor A w) bs := by
    intro w; rw [cnotBasis_eq_wset hah, bit_wset_ne hah, bit_wset_self, wset_wset, hA]
  have kb : ∀ w : Bool, cnotBasis b h (wset h w bs) = wset h (xor B w) bs := by
    intro w; rw [cnotBasis_eq_wset hbh, bit_wset_ne hbh, bit_wset_self, wset_wset, hB]
  cases A <;> cases B <;> cases v <;>
    simp only [and4Mid, LowerGateClass.evalL_seq, evalL_CNOT_smul, evalL_Phase_smul,
      ka, kb, bit_wset_self, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, om_mul_om] <;>
    norm_num

theorem half_two_I_neg : (1 / 2 : ℂ) * (Complex.I - -Complex.I) * (-Complex.I) = 1 := by
  rw [show (1 / 2 : ℂ) * (Complex.I - -Complex.I) * (-Complex.I)
      = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
  norm_num

theorem half_two_I_pos : (1 / 2 : ℂ) * (Complex.I - -Complex.I) * Complex.I = -1 := by
  rw [show (1 / 2 : ℂ) * (Complex.I - -Complex.I) * Complex.I
      = Complex.I * Complex.I by ring, Complex.I_mul_I]

/-- General evaluation of `andCompute4T` with final phase `s` (`-(1/2)` for `S†`, `1/2` for `S`). -/
theorem evalL_andCompute4T_gen {a b h : ℕ} (hah : a ≠ h) (hbh : b ≠ h) (s : ℚ)
    {A B : Bool} {bs : qs.Basis} (hA : RegEncoding.bit a bs = A) (hB : RegEncoding.bit b bs = B)
    (hh : RegEncoding.bit h bs = false) :
    LowerGateClass.evalL (LowGate.Phase h s)
        (LowerGateClass.evalL (LowGate.H h)
          (LowerGateClass.evalL (and4Mid a b h)
            (LowerGateClass.evalL (LowGate.H h) (qs.ket bs))))
      = (if A && B then (1 / 2 : ℂ) * (Complex.I - -Complex.I) * om s else 1)
          • qs.ket (wset h (A && B) bs) := by
  have hH1 : LowerGateClass.evalL (LowGate.H h) (qs.ket bs)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          ((1 : ℂ) • qs.ket (wset h false bs) + (1 : ℂ) • qs.ket (wset h true bs)) := by
    rw [evalL_H_wset, hh, one_smul]
    simp
  have hM : LowerGateClass.evalL (and4Mid a b h)
        (((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          ((1 : ℂ) • qs.ket (wset h false bs) + (1 : ℂ) • qs.ket (wset h true bs)))
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
          (((1 : ℂ) * om (if A && B then if false then (1/2 : ℚ) else -(1/2) else 0)) • qs.ket (wset h (xor A false) bs)
            + ((1 : ℂ) * om (if A && B then if true then (1/2 : ℚ) else -(1/2) else 0)) • qs.ket (wset h (xor A true) bs)) := by
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      evalL_and4Mid hah hbh hA hB 1 false, evalL_and4Mid hah hbh hA hB 1 true]
  rw [hH1, hM]
  cases A <;> cases B <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      one_mul, om_zero, om_half, om_neg_half] <;>
    first
      | (rw [evalL_H_two, LowerGateClass.evalL_add, evalL_Phase_smul, evalL_Phase_smul,
           bit_wset_self, bit_wset_self]; norm_num)
      | (rw [evalL_H_two', LowerGateClass.evalL_add, evalL_Phase_smul, evalL_Phase_smul,
           bit_wset_self, bit_wset_self]; norm_num)

/-- **C2 (`andCompute4T_eq_and`).** Entered with `bit h bs = false`, `andCompute4T a b h`
writes `bit a bs && bit b bs` into `h`. -/
theorem andCompute4T_eq_and (a b h : ℕ) : andCompute4TSoundStmt a b h := by
  intro qs _ _ bs _ hah hbh hh
  have hseq : LowerGateClass.evalL (andCompute4T a b h) (qs.ket bs)
      = LowerGateClass.evalL (LowGate.Phase h (-(1 / 2)))
          (LowerGateClass.evalL (LowGate.H h)
            (LowerGateClass.evalL (and4Mid a b h)
              (LowerGateClass.evalL (LowGate.H h) (qs.ket bs)))) := by
    simp [andCompute4T, and4Mid, LowerGateClass.evalL_seq]
  rw [hseq, evalL_andCompute4T_gen hah hbh (-(1/2)) rfl rfl hh, om_neg_half, half_two_I_neg]
  cases RegEncoding.bit a bs && RegEncoding.bit b bs <;> simp [wset]

/-- **C3 (`cleanHelper4TCompute_eq_ccx_with_and`).** `andCompute4T a b h` followed by
`CNOT h t` applies `CCX` on `t` and leaves `h` holding `bit a bs && bit b bs`. -/
theorem cleanHelper4TCompute_eq_ccx_with_and (a b h t : ℕ) :
    cleanHelper4TComputeSoundStmt a b h t := by
  intro qs _ _ bs hab hah hbh hat hbt hht hh
  rw [toffoliCleanHelper4TCompute, LowerGateClass.evalL_seq,
    andCompute4T_eq_and a b h qs bs hab hah hbh hh, LowerGateClass.evalL_CNOT_ket]
  show qs.ket (cnotBasis h t (wset h (RegEncoding.bit a bs && RegEncoding.bit b bs) bs))
    = qs.ket (wset h (RegEncoding.bit a bs && RegEncoding.bit b bs) (toffoliBasis a b t bs))
  rw [cnotBasis_eq_wset hht, bit_wset_self, bit_wset_ne (Ne.symm hht),
    toffoliBasis_eq_wset hab hat hbt, wset_comm (Ne.symm hht)]

end Helpers

namespace ToffoliClaims

open Shor

/-- The ancilla-free seven-T dirty-target Toffoli on controls `a`, `b`, target `t`. -/
abbrev toffoliAncillaFree7T := ForShor.Lowering.Tree.toffoliAncillaFree7T

/-- Gidney's four-T AND compute of `a`, `b` into the clean helper `h`. -/
abbrev andCompute4T := ForShor.Lowering.Tree.andCompute4T

/-- The same circuit with `S` where the AND needs `S†`: the negative control. -/
def andCompute4TWrongS (a b h : ℕ) : LowGate :=
  LowGate.H h ;; LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4)) ;;
  LowGate.CNOT a h ;; LowGate.Phase h (1 / 4) ;;
  LowGate.CNOT b h ;; LowGate.Phase h (-(1 / 4)) ;;
  LowGate.H h ;; LowGate.Phase h (1 / 2)

/-- The clean-helper four-T dirty-target Toffoli, up to the uncompute. -/
abbrev toffoliCleanHelper4TCompute := ForShor.Lowering.Tree.toffoliCleanHelper4TCompute

/-- **C1.** The ancilla-free circuit is exactly `CCX`, with no global phase. -/
def AncillaFree7TSound (a b t : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    LowerGateClass.evalL (toffoliAncillaFree7T a b t) (qs.ket bs)
      = qs.ket (toffoliBasis a b t bs)

/-- **C2.** The AND compute writes `bit a ∧ bit b` into a clear helper. -/
def AndCompute4TSound (a b h : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    RegEncoding.bit h bs = false →
      LowerGateClass.evalL (andCompute4T a b h) (qs.ket bs)
        = qs.ket (RegEncoding.writeNat (qubitReg h)
            (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0) bs)

/-- **C3.** The clean-helper compute is `CCX` on the target, helper still set. -/
def CleanHelper4TComputeSound (a b h t : ℕ) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (bs : qs.Basis),
    RegEncoding.bit h bs = false →
      LowerGateClass.evalL (toffoliCleanHelper4TCompute a b h t) (qs.ket bs)
        = qs.ket (RegEncoding.writeNat (qubitReg h)
            (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0)
            (toffoliBasis a b t bs))

/-- Wire distinctness, the hypothesis of all three claims. -/
def WiresDistinct3 (a b t : ℕ) : Prop := a ≠ b ∧ a ≠ t ∧ b ≠ t

/-- Wire distinctness with the helper. -/
def WiresDistinct4 (a b h t : ℕ) : Prop :=
  a ≠ b ∧ a ≠ h ∧ a ≠ t ∧ b ≠ h ∧ b ≠ t ∧ h ≠ t

theorem ancillaFree7T_eq_ccx {a b t : ℕ} (hw : WiresDistinct3 a b t) :
    AncillaFree7TSound a b t :=
  ForShor.Lowering.Tree.ancillaFree7T_eq_ccx hw.1 hw.2.1 hw.2.2

theorem andCompute4T_eq_and {a b h : ℕ} (hw : WiresDistinct3 a b h) :
    AndCompute4TSound a b h := by
  intro qs _ _ bs hh
  exact ForShor.Lowering.Tree.andCompute4T_eq_and a b h qs bs hw.1 hw.2.1 hw.2.2 hh

theorem cleanHelper4TCompute_eq_ccx_with_and {a b h t : ℕ} (hw : WiresDistinct4 a b h t) :
    CleanHelper4TComputeSound a b h t := by
  intro qs _ _ bs hh
  exact ForShor.Lowering.Tree.cleanHelper4TCompute_eq_ccx_with_and a b h t qs bs
    hw.1 hw.2.1 hw.2.2.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 hh

/-- **Negative control (`and_compute_with_s_not_and`).** With `S` (`1/2`) in place of `S†` (`-(1/2)`),
the circuit maps a basis state with both controls set and helper clear to `-|1, 1, 1⟩`,
which is not `+|1, 1, 1⟩`. -/
theorem and_compute_with_s_not_and {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {a b h : ℕ} (hw : WiresDistinct3 a b h) (bs : qs.Basis)
    (ha : RegEncoding.bit a bs = true) (hb : RegEncoding.bit b bs = true)
    (hh : RegEncoding.bit h bs = false) :
    LowerGateClass.evalL (andCompute4TWrongS a b h) (qs.ket bs)
      = (-1 : ℂ) • qs.ket (RegEncoding.writeNat (qubitReg h) 1 bs) ∧
    LowerGateClass.evalL (andCompute4TWrongS a b h) (qs.ket bs)
      ≠ qs.ket (RegEncoding.writeNat (qubitReg h)
          (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0) bs) := by
  have hseq : LowerGateClass.evalL (andCompute4TWrongS a b h) (qs.ket bs)
      = LowerGateClass.evalL (LowGate.Phase h (1 / 2))
          (LowerGateClass.evalL (LowGate.H h)
            (LowerGateClass.evalL (and4Mid a b h)
              (LowerGateClass.evalL (LowGate.H h) (qs.ket bs)))) := by
    simp [andCompute4TWrongS, and4Mid, LowerGateClass.evalL_seq]
  have hev := evalL_andCompute4T_gen (qs := qs) hw.2.1 hw.2.2 (1/2) ha hb hh
  rw [← hseq, om_half, half_two_I_pos] at hev
  simp only [Bool.and_self, ↓reduceIte, wset] at hev
  refine ⟨hev, ?_⟩
  rw [hev, ha, hb]
  simp only [Bool.and_self, ↓reduceIte]
  intro hcontra
  have hk := Shor.QSemantics.ket_ne_zero qs (RegEncoding.writeNat (qubitReg h) 1 bs)
  have h2 : ((2 : ℂ)) • qs.ket (RegEncoding.writeNat (qubitReg h) 1 bs) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero, ← neg_one_smul ℂ]
    exact hcontra
  rcases smul_eq_zero.mp h2 with h0 | h0
  · norm_num at h0
  · exact hk h0

end ToffoliClaims

end ForShor.Lowering.Tree
