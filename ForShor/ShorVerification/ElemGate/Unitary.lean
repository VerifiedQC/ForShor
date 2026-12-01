import ForShor.ShorVerification.ElemGate.Basic
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf

/-!
# Elementary circuits are unitary

Every elementary circuit is onto and preserves inner products, so it preserves norms (`ElemGate.norm_evalE`). This
follows from the laws of `ElemGateClass`: each gate is checked on pairs of basis kets, and the adjoint of a circuit
is unitary because it inverts an onto map.

`Op` is a linear operator on states and `ElemGate.toOp` an elementary circuit as one.
-/

namespace Shor

open RegEncoding

section Bits

variable {Basis : Type*} [RegEncoding Basis]

/-- Writing one qubit to the value it holds changes nothing. -/
theorem writeNat_qubitReg_self (q : ℕ) (b : Basis) : writeNat (qubitReg q) (if bit q b then 1 else 0) b = b := by
  apply basis_ext
  intro p
  by_cases hp : p = q
  · subst hp
    cases bit p b <;> simp
  · exact bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)

theorem bit_writeNat_qubitReg_ite (q : ℕ) (x : Bool) (b : Basis) (p : ℕ) :
    bit p (writeNat (qubitReg q) (if x then 1 else 0) b) = if p = q then x else bit p b := by
  by_cases hp : p = q
  · subst hp; cases x <;> simp
  · rw [ite_eq_right hp]; exact bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)

theorem bit_swapBasis (p q : ℕ) (b : Basis) (r : ℕ) :
    bit r (swapBasis p q b) = if r = q then bit p b else if r = p then bit q b else bit r b := by
  unfold swapBasis
  rw [bit_writeNat_qubitReg_ite]
  split
  · rfl
  · rw [bit_writeNat_qubitReg_ite]

theorem swapBasis_involutive (p q : ℕ) (b : Basis) : swapBasis p q (swapBasis p q b) = b := by
  apply basis_ext
  intro r
  simp only [bit_swapBasis]
  split_ifs <;> simp_all

/-- The basis map of `X q`: flip qubit `q`. -/
def flipBasis (q : ℕ) (b : Basis) : Basis := writeNat (qubitReg q) (if bit q b then 0 else 1) b

theorem flipBasis_involutive (q : ℕ) (b : Basis) : flipBasis q (flipBasis q b) = b := by
  apply basis_ext
  intro p
  by_cases hp : p = q
  · subst hp
    cases h : bit p b <;> simp [flipBasis, h]
  · have hout : p ∉ (qubitReg q).qubits := by simpa [qubitReg, Reg.singleton] using hp
    simp only [flipBasis]
    rw [bit_writeNat_out _ _ _ _ hout, bit_writeNat_out _ _ _ _ hout]

end Bits

section Ops

variable (qs : QSemantics)

/-- A linear operator on states. -/
abbrev Op := qs.State →ₗ[ℂ] qs.State

variable {qs}

/-- Two operators that agree on every basis ket are equal. -/
theorem Op.ext_ket {A B : Op qs} (h : ∀ b, A (qs.ket b) = B (qs.ket b)) : A = B :=
  LinearMap.ext fun ψ => qs.state_induction (fun ψ => A ψ = B ψ) (by simp)
    (fun _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ h₁ => by simp [h₁]) h ψ

/-- An operator whose range contains every basis ket is onto. -/
theorem Op.surjective_of_ket (A : Op qs) (h : ∀ b, ∃ ψ, A ψ = qs.ket b) : Function.Surjective A := by
  intro φ
  refine qs.state_induction (fun φ => ∃ ψ, A ψ = φ) ⟨0, map_zero A⟩ ?_ ?_ h φ
  · rintro _ _ ⟨ψ, rfl⟩ ⟨φ, rfl⟩
    exact ⟨ψ + φ, map_add A ψ φ⟩
  · rintro a _ ⟨ψ, rfl⟩
    exact ⟨a • ψ, map_smul A a ψ⟩

/-- An operator that preserves the inner product of every pair of basis kets preserves every inner product. -/
theorem Op.inner_map_of_ket (A : Op qs)
    (h : ∀ b b', inner ℂ (A (qs.ket b)) (A (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b')) :
    ∀ ψ φ, inner ℂ (A ψ) (A φ) = inner ℂ ψ φ := by
  have h₁ : ∀ b φ, inner ℂ (A (qs.ket b)) (A φ) = inner ℂ (qs.ket b) φ := by
    intro b φ
    refine qs.state_induction (fun φ => inner ℂ (A (qs.ket b)) (A φ) = inner ℂ (qs.ket b) φ) (by simp) ?_ ?_
      (h b) φ
    · intro ψ φ hψ hφ
      simp only [map_add, inner_add_right, hψ, hφ]
    · intro a ψ hψ
      simp only [map_smul, inner_smul_right, hψ]
  intro ψ φ
  refine qs.state_induction (fun ψ => inner ℂ (A ψ) (A φ) = inner ℂ ψ φ) (by simp) ?_ ?_ (fun b => h₁ b φ) ψ
  · intro ψ ψ' hψ hψ'
    simp only [map_add, inner_add_left, hψ, hψ']
  · intro a ψ hψ
    simp only [map_smul, inner_smul_left, hψ]

/-- Kets of an injective basis map have the inner products of the kets they come from. -/
theorem inner_ket_of_injective {f : qs.Basis → qs.Basis} (hf : Function.Injective f) (b b' : qs.Basis) :
    inner ℂ (qs.ket (f b)) (qs.ket (f b')) = inner ℂ (qs.ket b) (qs.ket b') := by
  by_cases h : b = b'
  · subst h; rw [qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
  · rw [qs.ket_inner_eq_zero_of_ne (hf.ne h), qs.ket_inner_eq_zero_of_ne h]

end Ops

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs]

variable (qs) in
/-- An elementary circuit as a linear operator. -/
def ElemGate.toOp (E : ElemGate) : Op qs where
  toFun := ElemGateClass.evalE (qs := qs) E
  map_add' := ElemGateClass.evalE_add E
  map_smul' := ElemGateClass.evalE_smul E

variable (qs) in
/-- `E` is unitary: onto, and preserving inner products. -/
def ElemGate.Unitary (E : ElemGate) : Prop :=
  Function.Surjective (ElemGateClass.evalE (qs := qs) E) ∧
    ∀ ψ φ : qs.State, inner ℂ (ElemGateClass.evalE E ψ) (ElemGateClass.evalE E φ) = inner ℂ ψ φ

namespace ElemGate

/-- A gate that permutes the basis by an involution is unitary. -/
theorem unitary_of_involution {G : ElemGate} (f : qs.Basis → qs.Basis)
    (hG : ∀ b, ⟦G⟧ₑ (qs.ket b) = qs.ket (f b)) (hf : Function.Involutive f) : G.Unitary qs :=
  ⟨Op.surjective_of_ket (G.toOp qs) fun b => ⟨qs.ket (f b), (hG (f b)).trans (by rw [hf b])⟩,
    Op.inner_map_of_ket (G.toOp qs) fun b b' => by
      show inner ℂ (⟦G⟧ₑ (qs.ket b)) (⟦G⟧ₑ (qs.ket b')) = _
      rw [hG, hG, inner_ket_of_injective hf.injective]⟩

theorem unitary_Phase (q : ℕ) (θ : Angle) : (Phase q θ).Unitary qs := by
  let c : qs.Basis → ℂ := fun b => if bit q b then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) else 1
  have hc : ∀ b, ⟦Phase q θ⟧ₑ (qs.ket b) = c b • qs.ket b := by
    intro b
    rw [ElemGateClass.evalE_Phase_ket]
    split <;> simp [c, *]
  have hc0 : ∀ b, c b ≠ 0 := fun b => by
    simp only [c]
    split
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  have hc1 : ∀ b, (starRingEnd ℂ) (c b) * c b = 1 := by
    intro b
    rw [Complex.conj_mul']
    simp only [c]
    split
    · rw [Complex.norm_exp_ofReal_mul_I]; simp
    · simp
  refine ⟨Op.surjective_of_ket ((Phase q θ).toOp qs) fun b => ⟨(c b)⁻¹ • qs.ket b, ?_⟩,
    Op.inner_map_of_ket ((Phase q θ).toOp qs) fun b b' => ?_⟩
  · show ⟦Phase q θ⟧ₑ ((c b)⁻¹ • qs.ket b) = _
    rw [ElemGateClass.evalE_smul, hc, smul_smul, inv_mul_cancel₀ (hc0 b), one_smul]
  · show inner ℂ (⟦Phase q θ⟧ₑ (qs.ket b)) (⟦Phase q θ⟧ₑ (qs.ket b')) = _
    rw [hc, hc, inner_smul_left, inner_smul_right, ← mul_assoc]
    by_cases h : b = b'
    · subst h
      rw [hc1, one_mul]
    · rw [qs.ket_inner_eq_zero_of_ne h, mul_zero]

/-- `(1/√2)² · 2 = 1`. -/
theorem invSqrtTwo_sq_mul_two : ((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2 = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0] at h2; norm_num at h2
  field_simp
  linear_combination -h2

theorem H_H_ket (q : ℕ) (b : qs.Basis) : ⟦H q⟧ₑ (⟦H q⟧ₑ (qs.ket b)) = qs.ket b := by
  have h00 := writeNat_overwrite_same_reg (qubitReg q) 0 0 b
  have h10 := writeNat_overwrite_same_reg (qubitReg q) 1 0 b
  have h01 := writeNat_overwrite_same_reg (qubitReg q) 0 1 b
  have h11 := writeNat_overwrite_same_reg (qubitReg q) 1 1 b
  have hself := writeNat_qubitReg_self q b
  rw [ElemGateClass.evalE_H_ket, ElemGateClass.evalE_smul, ElemGateClass.evalE_add, ElemGateClass.evalE_smul,
    ElemGateClass.evalE_H_ket, ElemGateClass.evalE_H_ket, h00, h10, h01, h11]
  simp only [LowerGateClass.bit_writeNat_qubitReg_zero, LowerGateClass.bit_writeNat_qubitReg_one]
  cases h : bit q b
  · rw [h] at hself
    simp only [Bool.false_eq_true, ite_false] at hself ⊢
    rw [show qs.ket b = qs.ket (writeNat (qubitReg q) 0 b) from by rw [hself]]
    simp only [↓reduceIte]
    trans (((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2) • qs.ket (writeNat (qubitReg q) 0 b)
    · module
    · rw [invSqrtTwo_sq_mul_two, one_smul]
  · rw [h] at hself
    simp only [ite_true] at hself ⊢
    rw [show qs.ket b = qs.ket (writeNat (qubitReg q) 1 b) from by rw [hself]]
    simp only [↓reduceIte, Bool.false_eq_true]
    trans (((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2) • qs.ket (writeNat (qubitReg q) 1 b)
    · module
    · rw [invSqrtTwo_sq_mul_two, one_smul]

theorem inner_H_ket (q : ℕ) (b b' : qs.Basis) :
    inner ℂ (⟦H q⟧ₑ (qs.ket b)) (⟦H q⟧ₑ (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b') := by
  have hne : ∀ x y : qs.Basis, writeNat (qubitReg q) 0 x ≠ writeNat (qubitReg q) 1 y := fun x y h => by
    have := congrArg (bit q) h
    simp at this
  have h01 : ∀ x y : qs.Basis, writeNat (qubitReg q) 0 x = writeNat (qubitReg q) 0 y →
      writeNat (qubitReg q) 1 x = writeNat (qubitReg q) 1 y := fun x y h => by
    rw [← writeNat_overwrite_same_reg (qubitReg q) 1 0 x, h, writeNat_overwrite_same_reg]
  have hrebuild : ∀ x : qs.Basis, writeNat (qubitReg q) (if bit q x then 1 else 0) (writeNat (qubitReg q) 0 x) = x :=
    fun x => by rw [writeNat_overwrite_same_reg, writeNat_qubitReg_self]
  have hs : (starRingEnd ℂ) (1 / Real.sqrt (2 : ℝ) : ℂ) = (1 / Real.sqrt (2 : ℝ) : ℂ) := by simp
  rw [ElemGateClass.evalE_H_ket, ElemGateClass.evalE_H_ket]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hs,
    qs.ket_inner_eq_zero_of_ne (hne _ _), qs.ket_inner_eq_zero_of_ne (hne _ _).symm, mul_zero, zero_add, add_zero]
  by_cases h0 : writeNat (qubitReg q) 0 b = writeNat (qubitReg q) 0 b'
  · rw [h0, h01 b b' h0, qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
    by_cases hb : bit q b = bit q b'
    · have : b = b' := by rw [← hrebuild b, ← hrebuild b', h0, hb]
      subst this
      rw [qs.ket_inner_eq_of_eq rfl]
      cases bit q b <;> simp <;> linear_combination invSqrtTwo_sq_mul_two
    · have : b ≠ b' := fun h => hb (h ▸ rfl)
      rw [qs.ket_inner_eq_zero_of_ne this]
      cases h₁ : bit q b <;> cases h₂ : bit q b' <;> simp_all
  · have h1 : writeNat (qubitReg q) 1 b ≠ writeNat (qubitReg q) 1 b' := fun h => h0 (by
      rw [← writeNat_overwrite_same_reg (qubitReg q) 0 1 b, h, writeNat_overwrite_same_reg])
    have : b ≠ b' := fun h => h0 (h ▸ rfl)
    rw [qs.ket_inner_eq_zero_of_ne h0, qs.ket_inner_eq_zero_of_ne h1, qs.ket_inner_eq_zero_of_ne this]
    simp

theorem unitary_H (q : ℕ) : (H q).Unitary qs :=
  ⟨Op.surjective_of_ket ((H q).toOp qs) fun b => ⟨⟦H q⟧ₑ (qs.ket b), H_H_ket q b⟩,
    Op.inner_map_of_ket ((H q).toOp qs) (inner_H_ket q)⟩

/-- Every elementary circuit is unitary. -/
theorem unitary : ∀ E : ElemGate, E.Unitary qs
  | .id => ⟨fun ψ => ⟨ψ, ElemGateClass.evalE_id ψ⟩, fun ψ φ => by
      rw [ElemGateClass.evalE_id, ElemGateClass.evalE_id]⟩
  | .seq U V => by
    obtain ⟨hUs, hUi⟩ := unitary U
    obtain ⟨hVs, hVi⟩ := unitary V
    refine ⟨fun φ => ?_, fun ψ φ => ?_⟩
    · obtain ⟨χ, rfl⟩ := hVs φ
      obtain ⟨ψ, rfl⟩ := hUs χ
      exact ⟨ψ, ElemGateClass.evalE_seq U V ψ⟩
    · rw [ElemGateClass.evalE_seq, ElemGateClass.evalE_seq, hVi, hUi]
  | .adj U => by
    obtain ⟨hUs, hUi⟩ := unitary U
    refine ⟨fun ψ => ⟨⟦U⟧ₑ ψ, ElemGateClass.evalE_adj_apply U ψ⟩, fun ψ φ => ?_⟩
    obtain ⟨ψ, rfl⟩ := hUs ψ
    obtain ⟨φ, rfl⟩ := hUs φ
    rw [ElemGateClass.evalE_adj_apply, ElemGateClass.evalE_adj_apply, hUi]
  | .H q => unitary_H q
  | .X q => unitary_of_involution (flipBasis q) (ElemGateClass.evalE_X_ket q) (flipBasis_involutive q)
  | .Phase q θ => unitary_Phase q θ
  | .CNOT c t => unitary_of_involution (cnotBasis c t) (ElemGateClass.evalE_CNOT_ket c t)
      (LowerGateClass.cnotBasis_involutive c t)
  | .Toffoli c₁ c₂ t => unitary_of_involution (toffoliBasis c₁ c₂ t) (ElemGateClass.evalE_Toffoli_ket c₁ c₂ t)
      (LowerGateClass.toffoliBasis_involutive c₁ c₂ t)
  | .SWAP p q => unitary_of_involution (swapBasis p q) (ElemGateClass.evalE_SWAP_ket p q) (swapBasis_involutive p q)

/-- Every elementary circuit preserves norms. -/
theorem norm_evalE (E : ElemGate) (ψ : qs.State) : ‖ElemGateClass.evalE E ψ‖ = ‖ψ‖ := by
  have h := (unitary (qs := qs) E).2 ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖ElemGateClass.evalE E ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

end ElemGate

end Shor
