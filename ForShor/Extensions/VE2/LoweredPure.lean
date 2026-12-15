/-
Provenance (VE-2 Q1, lane VE-Q1, D8; by hand). The measured AND-adjoint identity is Qualtran's `And(uncompute=True)`
(Gidney, arXiv:1709.06648 Fig. 3): `H` the target, measure, and on outcome 1 a `CZ` on the controls.
-/
import ForShor.Extensions.VE2.LoweredLang

/-!
# Ket laws of the native primitives, and the generic AND-adjoint claim

* Basis-level actions: `flipB`, `evalL_xIf_ket`, `evalL_toffoli_flip`, `evalL_andL_ket`, `evalL_czL_ket`,
  `evalL_andFixL_ket`.
* `andAdj_branch`: on the span of the kets whose target holds the AND, each outcome branch of the measured
  AND-adjoint is `1/√2` times the coherent uncompute.
* **`pureAnd`**: `PureAndClaim` holds.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section Kets

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Flip qubit `q` of a basis state. -/
def flipB (q : ℕ) (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

omit [LowerGateClass qs] in
theorem bit_writeNat_qubitReg_self [LowerGateClass qs] (q v : ℕ) (hv : v < 2) (b : qs.Basis) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) v b) = v.testBit 0 := by
  have h := RegEncoding.bit_eq_testBit_toNat (qubitReg q) (RegEncoding.writeNat (qubitReg q) v b)
    ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
  change RegEncoding.bit q _ = _ at h
  rw [h, RegEncoding.toNat_writeNat_of_lt _ _ _ (by change v < 2 ^ 1; simpa using hv)]

omit [LowerGateClass qs] in
theorem bit_writeNat_qubitReg_ne [LowerGateClass qs] {p q : ℕ} (h : p ≠ q) (v : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (RegEncoding.writeNat (qubitReg q) v b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (by simp [qubitReg, Reg.singleton, h])

@[simp] theorem bit_flipB_self (q : ℕ) (b : qs.Basis) : RegEncoding.bit q (flipB q b) = !RegEncoding.bit q b := by
  unfold flipB
  cases hb : RegEncoding.bit q b
  · rw [ite_eq_right (by simp), bit_writeNat_qubitReg_self q 1 (by norm_num)]; rfl
  · rw [ite_eq_left rfl, bit_writeNat_qubitReg_self q 0 (by norm_num)]; rfl

theorem bit_flipB_ne {p q : ℕ} (h : p ≠ q) (b : qs.Basis) : RegEncoding.bit p (flipB q b) = RegEncoding.bit p b :=
  bit_writeNat_qubitReg_ne h _ b

theorem bit_flipB (p q : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (flipB q b) = if p = q then !RegEncoding.bit q b else RegEncoding.bit p b := by
  split_ifs with h
  · subst h; exact bit_flipB_self p b
  · exact bit_flipB_ne h b

theorem flipB_flipB (q : ℕ) (b : qs.Basis) : flipB q (flipB q b) = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp; rw [bit_flipB_self, bit_flipB_self, Bool.not_not]
  · rw [bit_flipB_ne hp, bit_flipB_ne hp]

theorem evalL_X_flip (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.X q) (qs.ket b) = qs.ket (flipB q b) := LowerGateClass.evalL_X_ket q b

theorem evalL_CNOT_flip {c t : ℕ} (h : c ≠ t) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.CNOT c t) (qs.ket b) =
      qs.ket (if RegEncoding.bit c b then flipB t b else b) := by
  rw [LowerGateClass.evalL_CNOT_ket]
  unfold cnotBasis flipB
  rw [ite_eq_right h]

theorem evalL_toffoli_flip {c₁ c₂ t : ℕ} (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.Toffoli c₁ c₂ t) (qs.ket b) =
      qs.ket (if RegEncoding.bit c₁ b ∧ RegEncoding.bit c₂ b then flipB t b else b) := by
  rw [LowerGateClass.evalL_Toffoli_ket]
  unfold toffoliBasis flipB
  rw [ite_eq_right (by tauto)]

/-- `xIf v q` on a basis state. -/
def xIfB (v : Bool) (q : ℕ) (b : qs.Basis) : qs.Basis := if v then b else flipB q b

theorem evalL_xIf_ket (v : Bool) (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (xIf v q) (qs.ket b) = qs.ket (xIfB v q b) := by
  cases v
  · exact evalL_X_flip q b
  · exact LowerGateClass.evalL_id _

theorem bit_xIfB (v : Bool) (p q : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (xIfB v q b) =
      if p = q then (RegEncoding.bit q b == v) else RegEncoding.bit p b := by
  cases v
  · show RegEncoding.bit p (flipB q b) = _
    by_cases hp : p = q
    · subst hp; rw [bit_flipB_self, ite_eq_left rfl]; cases RegEncoding.bit p b <;> rfl
    · rw [bit_flipB_ne hp, ite_eq_right hp]
  · show RegEncoding.bit p b = _
    by_cases hp : p = q
    · subst hp; rw [ite_eq_left rfl]; cases RegEncoding.bit p b <;> rfl
    · rw [ite_eq_right hp]

theorem xIfB_invol (v : Bool) (q : ℕ) (b : qs.Basis) : xIfB v q (xIfB v q b) = b := by
  cases v
  · exact flipB_flipB q b
  · rfl

theorem xIfB_comm {q q' : ℕ} (h : q ≠ q') (v v' : Bool) (b : qs.Basis) :
    xIfB v q (xIfB v' q' b) = xIfB v' q' (xIfB v q b) := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp
    have hp' : p ≠ q' := h
    simp [bit_xIfB, hp']
  · by_cases hp' : p = q'
    · subst hp'
      simp [bit_xIfB, hp]
    · simp [bit_xIfB, hp, hp']

theorem flipB_xIfB {t q : ℕ} (h : t ≠ q) (v : Bool) (b : qs.Basis) :
    flipB t (xIfB v q b) = xIfB v q (flipB t b) := by
  cases v
  · show flipB t (flipB q b) = flipB q (flipB t b)
    apply RegEncoding.basis_ext
    intro p
    by_cases hp : p = t
    · subst hp; rw [bit_flipB_self, bit_flipB_ne h, bit_flipB_ne h, bit_flipB_self]
    · by_cases hq : p = q
      · subst hq; rw [bit_flipB_ne hp, bit_flipB_self, bit_flipB_self, bit_flipB_ne hp]
      · rw [bit_flipB_ne hp, bit_flipB_ne hq, bit_flipB_ne hq, bit_flipB_ne hp]
  · rfl

/-- The AND's basis action: flip `t` iff both controls hold their values. -/
def andB (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (b : qs.Basis) : qs.Basis :=
  if (RegEncoding.bit c₁ b == v₁) && (RegEncoding.bit c₂ b == v₂) then flipB t b else b

theorem evalL_andL_ket {c₁ c₂ t : ℕ} (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (v₁ v₂ : Bool) (b : qs.Basis) :
    LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b) = qs.ket (andB c₁ c₂ t v₁ v₂ b) := by
  unfold andL
  simp only [LowerGateClass.evalL_seq, evalL_xIf_ket, evalL_toffoli_flip h₁₂ h₁ h₂]
  congr 1
  have e1 : RegEncoding.bit c₁ (xIfB v₂ c₂ (xIfB v₁ c₁ b)) = (RegEncoding.bit c₁ b == v₁) := by
    rw [bit_xIfB, ite_eq_right h₁₂, bit_xIfB, ite_eq_left rfl]
  have e2 : RegEncoding.bit c₂ (xIfB v₂ c₂ (xIfB v₁ c₁ b)) = (RegEncoding.bit c₂ b == v₂) := by
    rw [bit_xIfB, ite_eq_left rfl, bit_xIfB, ite_eq_right (Ne.symm h₁₂)]
  rw [e1, e2]
  unfold andB
  by_cases hc : ((RegEncoding.bit c₁ b == v₁) = true ∧ (RegEncoding.bit c₂ b == v₂) = true)
  · rw [ite_eq_left hc, ite_eq_left (by rw [hc.1, hc.2]; rfl), flipB_xIfB (Ne.symm h₂), flipB_xIfB (Ne.symm h₁),
      xIfB_invol, xIfB_invol]
  · rw [ite_eq_right hc, ite_eq_right (by
      intro h'
      exact hc (by simpa using h')), xIfB_invol, xIfB_invol]

theorem evalL_Phase_ket' (q : ℕ) (θ : Angle) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.Phase q θ) (qs.ket b) =
      (if RegEncoding.bit q b then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) else 1) • qs.ket b := by
  rw [LowerGateClass.evalL_Phase_ket]
  split_ifs <;> simp

theorem exp_half_mul_self :
    Complex.exp (((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I)
      = -1 := by
  rw [← Complex.exp_add]
  have : ((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I + ((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I := by
    simp only [Angle.toReal]; push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem exp_half_mul_neg :
    Complex.exp (((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((Angle.toReal (-1 / 2) : ℝ) : ℂ) * Complex.I)
      = 1 := by
  rw [← Complex.exp_add]
  have : ((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I + ((Angle.toReal (-1 / 2) : ℝ) : ℂ) * Complex.I = 0 := by
    simp only [Angle.toReal]; push_cast; ring
  rw [this, Complex.exp_zero]

/-- The CZ sign. -/
def czSign (x y : Bool) : ℂ := if x && y then -1 else 1

theorem evalL_czL_ket {a b : ℕ} (hab : a ≠ b) (x : qs.Basis) :
    LowerGateClass.evalL (czL a b) (qs.ket x) =
      czSign (RegEncoding.bit a x) (RegEncoding.bit b x) • qs.ket x := by
  unfold czL
  simp only [LowerGateClass.evalL_seq]
  have he11 := exp_half_mul_self
  have he12 := exp_half_mul_neg
  set y : qs.Basis := if RegEncoding.bit a x then flipB b x else x with hy
  have hya : RegEncoding.bit a y = RegEncoding.bit a x := by
    rw [hy]; split_ifs
    · exact bit_flipB_ne hab x
    · rfl
  have hyb : RegEncoding.bit b y = (RegEncoding.bit b x ^^ RegEncoding.bit a x) := by
    rw [hy]; split_ifs with h
    · rw [bit_flipB_self, h]; cases RegEncoding.bit b x <;> rfl
    · rw [Bool.not_eq_true] at h; rw [h]; cases RegEncoding.bit b x <;> rfl
  have hyy : (if RegEncoding.bit a y then flipB b y else y) = x := by
    rw [hya, hy]; split_ifs
    · exact flipB_flipB b x
    · rfl
  rw [evalL_Phase_ket', LowerGateClass.evalL_smul, evalL_Phase_ket', smul_smul, LowerGateClass.evalL_smul,
    evalL_CNOT_flip hab, ← hy, LowerGateClass.evalL_smul, evalL_Phase_ket', smul_smul, LowerGateClass.evalL_smul,
    evalL_CNOT_flip hab, hyy, hyb]
  congr 1
  generalize Complex.exp (((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I) = e1 at he11 he12 ⊢
  generalize Complex.exp (((Angle.toReal (-1 / 2) : ℝ) : ℂ) * Complex.I) = e2 at he11 he12 ⊢
  cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;> simp [czSign, he11, he12]

/-- The AND-adjoint correction's sign. -/
theorem evalL_andFixL_ket {c₁ c₂ : ℕ} (h₁₂ : c₁ ≠ c₂) (v₁ v₂ : Bool) (x : qs.Basis) :
    LowerGateClass.evalL (andFixL c₁ c₂ v₁ v₂) (qs.ket x) =
      czSign (RegEncoding.bit c₁ x == v₁) (RegEncoding.bit c₂ x == v₂) • qs.ket x := by
  unfold andFixL
  simp only [LowerGateClass.evalL_seq, evalL_xIf_ket, evalL_czL_ket h₁₂, LowerGateClass.evalL_smul]
  have e1 : RegEncoding.bit c₁ (xIfB v₂ c₂ (xIfB v₁ c₁ x)) = (RegEncoding.bit c₁ x == v₁) := by
    rw [bit_xIfB, ite_eq_right h₁₂, bit_xIfB, ite_eq_left rfl]
  have e2 : RegEncoding.bit c₂ (xIfB v₂ c₂ (xIfB v₁ c₁ x)) = (RegEncoding.bit c₂ x == v₂) := by
    rw [bit_xIfB, ite_eq_left rfl, bit_xIfB, ite_eq_right (Ne.symm h₁₂)]
  rw [e1, e2, xIfB_invol, xIfB_invol]

end Kets

/-! ## The measured AND-adjoint -/

section AndAdj

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem toNat_qubitReg_writeNat [LowerGateClass qs] [MeasureClass qs] (t v : ℕ) (hv : v < 2) (b : qs.Basis) :
    RegEncoding.toNat (qubitReg t) (RegEncoding.writeNat (qubitReg t) v b) = v :=
  RegEncoding.toNat_writeNat_of_lt _ _ _ (by change v < 2 ^ 1; simpa using hv)

variable [LowerGateClass qs]

theorem writeNat_qubitReg_zero_eq [MeasureClass qs] (t : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat (qubitReg t) 0 b = if RegEncoding.bit t b then flipB t b else b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = t
  · subst hp
    rw [bit_writeNat_qubitReg_self p 0 (by norm_num)]
    split_ifs with h <;> simp [h]
  · rw [bit_writeNat_qubitReg_ne hp]
    split_ifs <;> simp [bit_flipB_ne hp]

theorem writeNat_qubitReg_zero_one [MeasureClass qs] (t : ℕ) (b : qs.Basis) :
    flipB t (RegEncoding.writeNat (qubitReg t) 1 b) = RegEncoding.writeNat (qubitReg t) 0 b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = t
  · subst hp
    rw [bit_flipB_self, bit_writeNat_qubitReg_self p 1 (by norm_num), bit_writeNat_qubitReg_self p 0 (by norm_num)]
    rfl
  · rw [bit_flipB_ne hp, bit_writeNat_qubitReg_ne hp, bit_writeNat_qubitReg_ne hp]

variable [MeasureClass qs]

/-- The selected correction of the AND-adjoint on outcome `o`. -/
def fixIf (c₁ c₂ : ℕ) (v₁ v₂ o : Bool) : LowGate := if o then andFixL c₁ c₂ v₁ v₂ else LowGate.id

theorem measureResetBranchL_add (t : ℕ) (o : Bool) (φ χ : qs.State) :
    measureResetBranchL t o (φ + χ) = measureResetBranchL t o φ + measureResetBranchL t o χ := by
  unfold measureResetBranchL
  split_ifs
  · rw [map_add, LowerGateClass.evalL_add]
  · rw [map_add]

theorem measureResetBranchL_smul (t : ℕ) (o : Bool) (a : ℂ) (φ : qs.State) :
    measureResetBranchL t o (a • φ) = a • measureResetBranchL t o φ := by
  unfold measureResetBranchL
  split_ifs
  · rw [map_smul, LowerGateClass.evalL_smul]
  · rw [map_smul]

theorem measureResetBranchL_zero (t : ℕ) (o : Bool) : measureResetBranchL (qs := qs) t o 0 = 0 := by
  have := measureResetBranchL_smul (qs := qs) t o 0 0
  rwa [zero_smul, zero_smul] at this

/-- **One outcome branch of the measured AND-adjoint** is `1/√2` times the coherent uncompute, on the span of the
kets whose target holds the AND. -/
theorem andAdj_branch {c₁ c₂ t : ℕ} (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (v₁ v₂ o : Bool) {φ : qs.State}
    (hφ : CleanClosure (AndHolds (qs := qs) c₁ c₂ t v₁ v₂) φ) :
    LowerGateClass.evalL (fixIf c₁ c₂ v₁ v₂ o) (measureResetBranchL t o (LowerGateClass.evalL (LowGate.H t) φ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) φ := by
  induction hφ with
  | zero =>
    rw [MGate.lowGate_evalL_zero_state, measureResetBranchL_zero, MGate.lowGate_evalL_zero_state,
      MGate.lowGate_evalL_zero_state, smul_zero]
  | add _ _ ih₁ ih₂ =>
    rw [LowerGateClass.evalL_add, measureResetBranchL_add, LowerGateClass.evalL_add, ih₁, ih₂,
      LowerGateClass.evalL_add, smul_add]
  | smul a _ ih =>
    rw [LowerGateClass.evalL_smul, measureResetBranchL_smul, LowerGateClass.evalL_smul, ih,
      LowerGateClass.evalL_smul, smul_comm]
  | ket b hb =>
    unfold AndHolds at hb
    set a := (decide (RegEncoding.bit c₁ b = v₁) && decide (RegEncoding.bit c₂ b = v₂)) with ha
    have ha' : ((RegEncoding.bit c₁ b == v₁) && (RegEncoding.bit c₂ b == v₂)) = a := by
      rw [ha]; cases RegEncoding.bit c₁ b <;> cases RegEncoding.bit c₂ b <;> cases v₁ <;> cases v₂ <;> rfl
    have hw0 : RegEncoding.toNat (qubitReg t) (RegEncoding.writeNat (qubitReg t) 0 b) = 0 :=
      toNat_qubitReg_writeNat t 0 (by norm_num) b
    have hw1 : RegEncoding.toNat (qubitReg t) (RegEncoding.writeNat (qubitReg t) 1 b) = 1 :=
      toNat_qubitReg_writeNat t 1 (by norm_num) b
    have hc1 : RegEncoding.bit c₁ (RegEncoding.writeNat (qubitReg t) 0 b) = RegEncoding.bit c₁ b :=
      bit_writeNat_qubitReg_ne h₁ _ _
    have hc2 : RegEncoding.bit c₂ (RegEncoding.writeNat (qubitReg t) 0 b) = RegEncoding.bit c₂ b :=
      bit_writeNat_qubitReg_ne h₂ _ _
    have hrhs : LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b) =
        qs.ket (RegEncoding.writeNat (qubitReg t) 0 b) := by
      rw [evalL_andL_ket h₁₂ h₁ h₂, writeNat_qubitReg_zero_eq, hb]
      unfold andB
      rw [ha']
    rw [hrhs, LowerGateClass.evalL_H_ket]
    cases o
    · show LowerGateClass.evalL LowGate.id (MeasureClass.measProj (qubitReg t) 0 _) = _
      rw [LowerGateClass.evalL_id, map_smul, map_add, map_smul, MeasureClass.measProj_ket, MeasureClass.measProj_ket,
        hw0, hw1, ite_eq_left rfl, ite_eq_right one_ne_zero, smul_zero, add_zero]
      push_cast; rfl
    · show LowerGateClass.evalL (andFixL c₁ c₂ v₁ v₂)
          (LowerGateClass.evalL (LowGate.X t) (MeasureClass.measProj (qubitReg t) 1 _)) = _
      rw [map_smul, map_add, map_smul, MeasureClass.measProj_ket, MeasureClass.measProj_ket, hw0, hw1,
        ite_eq_right zero_ne_one, ite_eq_left rfl, zero_add]
      simp only [LowerGateClass.evalL_smul]
      rw [evalL_X_flip, writeNat_qubitReg_zero_one, evalL_andFixL_ket h₁₂, hc1, hc2, smul_smul, smul_smul]
      congr 1
      simp only [czSign]
      rw [ha', hb]
      push_cast
      cases a <;> simp

end AndAdj

/-! ## The generic claim -/

section Pure

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem andOK_smul [MeasureClass qs] : ∀ (p : NProg) (a : ℂ) {φ : qs.State}, AndOK p φ → AndOK p (a • φ)
  | [], _, _, _ => trivial
  | o :: p, a, φ, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      case andAdj c₁ c₂ t v₁ v₂ =>
        exact ⟨h1.1, h1.2.1, h1.2.2.1, CleanClosure.smul a h1.2.2.2⟩
    · rw [LowerGateClass.evalL_smul]
      exact andOK_smul p a h2

variable [MeasureClass qs]

theorem numMeas_cons (o : NOp) (p : NProg) : NProg.numMeas (o :: p) = o.numMeas + p.numMeas := by
  simp [NProg.numMeas]

/-- One pure primitive: its measured run is `(1/√2)^{numMeas}` times its coherent one, supported on the extended
length. -/
theorem pure_step (o : NOp) (ho : o.Pure) (k : ℕ) (ψ : MState qs) (hsupp : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hAnd : ∀ r, AndOK [o] (ψ r)) :
    (∀ r z : Record, r.length = k → z.length = o.numMeas →
      o.toX.eval ψ (r ++ z) = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ o.numMeas • LowerGateClass.evalL o.coh (ψ r)) ∧
    (∀ x : Record, x.length ≠ k + o.numMeas → o.toX.eval ψ x = 0) := by
  have unit : ∀ g : LowGate, o.toX = .unitary g → o.coh = g → o.numMeas = 0 →
      (∀ r z : Record, r.length = k → z.length = o.numMeas →
        o.toX.eval ψ (r ++ z) = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ o.numMeas • LowerGateClass.evalL o.coh (ψ r)) ∧
      (∀ x : Record, x.length ≠ k + o.numMeas → o.toX.eval ψ x = 0) := by
    intro g hx hc hn
    rw [hx, hc, hn]
    refine ⟨fun r z _ hz => ?_, fun x hx' => ?_⟩
    · rw [List.length_eq_zero_iff.1 hz, List.append_nil, pow_zero, one_smul]; rfl
    · show LowerGateClass.evalL g (ψ x) = 0
      rw [hsupp x (by omega), MGate.lowGate_evalL_zero_state]
  cases o with
  | x q => exact unit _ rfl rfl rfl
  | cx c t => exact unit _ rfl rfl rfl
  | cz a b => exact unit _ rfl rfl rfl
  | h q => exact unit _ rfl rfl rfl
  | rot q j ng => exact unit _ rfl rfl rfl
  | and c₁ c₂ t v₁ v₂ => exact unit _ rfl rfl rfl
  | meas q => exact absurd ho id
  | ffz f a b => exact absurd ho id
  | ffrot f q j ng => exact absurd ho id
  | When f o => exact absurd ho id
  | andAdj c₁ c₂ t v₁ v₂ =>
    have e : ∀ x : Record, (NOp.andAdj c₁ c₂ t v₁ v₂).toX.eval ψ x =
        LowerGateClass.evalL (if x.getLastD false then andFixL c₁ c₂ v₁ v₂ else LowGate.id)
          (if h : x = [] then 0 else
            measureResetBranchL t (x.getLast h) (LowerGateClass.evalL (LowGate.H t) (ψ x.dropLast))) :=
      fun _ => rfl
    refine ⟨fun r z hr hz => ?_, fun x hx => ?_⟩
    · obtain ⟨o', rfl⟩ := List.length_eq_one_iff.1 hz
      obtain ⟨h12, h1t, h2t, hcc⟩ := (hAnd r).1
      have key : ∀ h : r ++ [o'] ≠ [], (r ++ [o']).getLast h = o' := fun h => by simp
      rw [e, dite_eq_right (by simp), key, show (r ++ [o']).dropLast = r by simp,
        show (r ++ [o']).getLastD false = o' by simp]
      rw [show (NOp.andAdj c₁ c₂ t v₁ v₂).numMeas = 1 from rfl, pow_one]
      exact andAdj_branch h12 h1t h2t v₁ v₂ o' hcc
    · rw [e]
      by_cases h0 : x = []
      · rw [dite_eq_left h0]; exact MGate.lowGate_evalL_zero_state _
      · rw [dite_eq_right h0]
        have hl : x.dropLast.length ≠ k := by
          rw [List.length_dropLast]
          have : x.length ≠ 0 := fun h' => h0 (List.eq_nil_of_length_eq_zero h')
          change x.length ≠ k + 1 at hx
          omega
        rw [hsupp _ hl, MGate.lowGate_evalL_zero_state, measureResetBranchL_zero, MGate.lowGate_evalL_zero_state]

/-- **The generic AND-adjoint claim.** -/
theorem pureAnd : PureAndClaim qs := by
  intro p
  induction p with
  | nil =>
    intro _ k ψ hsupp _
    refine ⟨fun r z _ hz => ?_, fun x hx => ?_⟩
    · have hz' : z = [] := List.length_eq_zero_iff.1 hz
      subst hz'
      show LowerGateClass.evalL LowGate.id (ψ (r ++ [])) = _
      simp [NProg.numMeas, NProg.coh, LowerGateClass.evalL_id]
    · show LowerGateClass.evalL LowGate.id (ψ x) = 0
      rw [LowerGateClass.evalL_id]
      exact hsupp x (by simpa [NProg.numMeas] using hx)
  | cons o p ih =>
    intro hpure k ψ hsupp hAnd
    have ho : o.Pure := hpure o (by simp)
    have hp : NProg.Pure p := fun o' h' => hpure o' (by simp [h'])
    obtain ⟨hA, hB⟩ := pure_step o ho k ψ hsupp (fun r => ⟨(hAnd r).1, trivial⟩)
    set ψ1 := o.toX.eval ψ with hψ1
    have hAnd1 : ∀ r', AndOK p (ψ1 r') := by
      intro r'
      by_cases hl : r'.length = k + o.numMeas
      · have hsplit : r' = r'.take k ++ r'.drop k := (List.take_append_drop k r').symm
        rw [hsplit, hA _ _ (by simp; omega) (by simp; omega)]
        exact andOK_smul p _ (hAnd _).2
      · rw [hB r' hl, show (0 : qs.State) = (0 : ℂ) • LowerGateClass.evalL o.coh (ψ []) by rw [zero_smul]]
        exact andOK_smul p 0 (hAnd []).2
    obtain ⟨iA, iB⟩ := ih hp (k + o.numMeas) ψ1 hB hAnd1
    have eval_cons : ∀ x, (NProg.toX (o :: p)).eval ψ x = (NProg.toX p).eval ψ1 x := fun _ => rfl
    refine ⟨fun r z hr hz => ?_, fun x hx => ?_⟩
    · rw [numMeas_cons] at hz ⊢
      have hsplit : z = z.take o.numMeas ++ z.drop o.numMeas := (List.take_append_drop _ z).symm
      rw [eval_cons, hsplit, ← List.append_assoc,
        iA (r ++ z.take o.numMeas) (z.drop o.numMeas) (by simp; omega) (by simp; omega),
        hA r _ hr (by simp; omega), LowerGateClass.evalL_smul, smul_smul, ← pow_add, Nat.add_comm (NProg.numMeas p)]
      rw [show NProg.coh (o :: p) = (o.coh ;; NProg.coh p) from rfl, LowerGateClass.evalL_seq]
    · rw [eval_cons]
      exact iB x (by rw [numMeas_cons] at hx; omega)

end Pure

end Shor.VE2.Native

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.Native.pureAnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.pureAnd
